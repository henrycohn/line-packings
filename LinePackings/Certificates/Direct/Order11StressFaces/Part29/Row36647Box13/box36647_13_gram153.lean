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
private def box36647_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram152_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_13_gram153_run0 : Option (Grid 11) := box36647_13_gram153_run0Rows.map Grid.ofRows
private theorem box36647_13_gram153_run0_eq : (box36647_13_gram152_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a2659564)) = box36647_13_gram153_run0 := by decide +kernel

private def box36647_13_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram153_run0.bind (run row36647Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box36647_13_gram153_run8 : Option (Grid 11) := box36647_13_gram153_run8Rows.map Grid.ofRows
private theorem box36647_13_gram153_run8_eq : (box36647_13_gram153_run0.bind (run row36647Orientation.signs 3 0xa26565a2a265)) = box36647_13_gram153_run8 := by decide +kernel

private theorem box36647_13_gram153_run : box36647_13_gram152_left.bind (run row36647Orientation.signs 11 0xa26565a2a26565a2a26565a2a26565a261a5a2659564) = box36647_13_gram153_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa26565a2a26565a2a26565a2a26565a261a5a2659564 box36647_13_gram153_run0_eq (box36647_13_gram153_run8_eq)

private def box36647_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram153_run8 0 0 4 5 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram153_left : Option (Grid 11) := box36647_13_gram153_leftRows.map Grid.ofRows
private theorem box36647_13_gram153_left_eq : splitChild? row36647Orientation.signs box36647_13_gram153_run8 0 0 4 5 (76457783358413) false = box36647_13_gram153_left := by decide +kernel

private def box36647_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram153_run8 0 0 4 5 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram153_right : Option (Grid 11) := box36647_13_gram153_rightRows.map Grid.ofRows
private theorem box36647_13_gram153_right_eq : splitChild? row36647Orientation.signs box36647_13_gram153_run8 0 0 4 5 (76457783358413) true = box36647_13_gram153_right := by decide +kernel

private def box36647_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram153_left.bind (run row36647Orientation.signs 8 0xa4524251216521a66154a2656194915465a2))).map Grid.toRows)
private def box36647_13_gram154_run0 : Option (Grid 11) := box36647_13_gram154_run0Rows.map Grid.ofRows
private theorem box36647_13_gram154_run0_eq : (box36647_13_gram153_left.bind (run row36647Orientation.signs 8 0xa4524251216521a66154a2656194915465a2)) = box36647_13_gram154_run0 := by decide +kernel

private def box36647_13_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram154_run0.bind (run row36647Orientation.signs 1 0xa452))).map Grid.toRows)
private def box36647_13_gram154_run8 : Option (Grid 11) := box36647_13_gram154_run8Rows.map Grid.ofRows
private theorem box36647_13_gram154_run8_eq : (box36647_13_gram154_run0.bind (run row36647Orientation.signs 1 0xa452)) = box36647_13_gram154_run8 := by decide +kernel

private theorem box36647_13_gram154_run : box36647_13_gram153_left.bind (run row36647Orientation.signs 9 0xa4524251216521a66154a2656194915465a2) = box36647_13_gram154_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa4524251216521a66154a2656194915465a2 box36647_13_gram154_run0_eq (box36647_13_gram154_run8_eq)

private def box36647_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram154_run8 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram154_left : Option (Grid 11) := box36647_13_gram154_leftRows.map Grid.ofRows
private theorem box36647_13_gram154_left_eq : splitChild? row36647Orientation.signs box36647_13_gram154_run8 0 0 4 6 (-175480232555113) false = box36647_13_gram154_left := by decide +kernel

private def box36647_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram154_run8 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram154_right : Option (Grid 11) := box36647_13_gram154_rightRows.map Grid.ofRows
private theorem box36647_13_gram154_right_eq : splitChild? row36647Orientation.signs box36647_13_gram154_run8 0 0 4 6 (-175480232555113) true = box36647_13_gram154_right := by decide +kernel

private def box36647_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram154_left.bind (run row36647Orientation.signs 3 0x502186949564))).map Grid.toRows)
private def box36647_13_gram155_run0 : Option (Grid 11) := box36647_13_gram155_run0Rows.map Grid.ofRows
private theorem box36647_13_gram155_run0_eq : (box36647_13_gram154_left.bind (run row36647Orientation.signs 3 0x502186949564)) = box36647_13_gram155_run0 := by decide +kernel

private theorem box36647_13_gram155_run : box36647_13_gram154_left.bind (run row36647Orientation.signs 3 0x502186949564) = box36647_13_gram155_run0 :=
  box36647_13_gram155_run0_eq

private def box36647_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram155_run0 0 0 4 5 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram155_left : Option (Grid 11) := box36647_13_gram155_leftRows.map Grid.ofRows
private theorem box36647_13_gram155_left_eq : splitChild? row36647Orientation.signs box36647_13_gram155_run0 0 0 4 5 (64079977208826) false = box36647_13_gram155_left := by decide +kernel

private def box36647_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram155_run0 0 0 4 5 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram155_right : Option (Grid 11) := box36647_13_gram155_rightRows.map Grid.ofRows
private theorem box36647_13_gram155_right_eq : splitChild? row36647Orientation.signs box36647_13_gram155_run0 0 0 4 5 (64079977208826) true = box36647_13_gram155_right := by decide +kernel

private def box36647_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram155_left.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749272547492925490417495a4654265956442514051))).map Grid.toRows)
private def box36647_13_gram156_run0 : Option (Grid 11) := box36647_13_gram156_run0Rows.map Grid.ofRows
private theorem box36647_13_gram156_run0_eq : (box36647_13_gram155_left.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749272547492925490417495a4654265956442514051)) = box36647_13_gram156_run0 := by decide +kernel

private def box36647_13_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram156_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749272547492))).map Grid.toRows)
private def box36647_13_gram156_run8 : Option (Grid 11) := box36647_13_gram156_run8Rows.map Grid.ofRows
private theorem box36647_13_gram156_run8_eq : (box36647_13_gram156_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749272547492)) = box36647_13_gram156_run8 := by decide +kernel

private def box36647_13_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram156_run8.bind (run row36647Orientation.signs 2 0x72547492))).map Grid.toRows)
private def box36647_13_gram156_run16 : Option (Grid 11) := box36647_13_gram156_run16Rows.map Grid.ofRows
private theorem box36647_13_gram156_run16_eq : (box36647_13_gram156_run8.bind (run row36647Orientation.signs 2 0x72547492)) = box36647_13_gram156_run16 := by decide +kernel

private theorem box36647_13_gram156_run : box36647_13_gram155_left.bind (run row36647Orientation.signs 18 0x7254749272547492725474927254749272547492925490417495a4654265956442514051) = box36647_13_gram156_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x7254749272547492725474927254749272547492925490417495a4654265956442514051 box36647_13_gram156_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x7254749272547492725474927254749272547492 box36647_13_gram156_run8_eq (box36647_13_gram156_run16_eq))

private def box36647_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram156_run16 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram156_left : Option (Grid 11) := box36647_13_gram156_leftRows.map Grid.ofRows
private theorem box36647_13_gram156_left_eq : splitChild? row36647Orientation.signs box36647_13_gram156_run16 0 0 4 6 (-187858038704700) false = box36647_13_gram156_left := by decide +kernel

private def box36647_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram156_run16 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram156_right : Option (Grid 11) := box36647_13_gram156_rightRows.map Grid.ofRows
private theorem box36647_13_gram156_right_eq : splitChild? row36647Orientation.signs box36647_13_gram156_run16 0 0 4 6 (-187858038704700) true = box36647_13_gram156_right := by decide +kernel

private def box36647_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram156_left.bind (run row36647Orientation.signs 8 0x217071207210725471547083749280929842874290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a486949564725461547492))).map Grid.toRows)
private def box36647_13_gram157_run0 : Option (Grid 11) := box36647_13_gram157_run0Rows.map Grid.ofRows
private theorem box36647_13_gram157_run0_eq : (box36647_13_gram156_left.bind (run row36647Orientation.signs 8 0x217071207210725471547083749280929842874290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a486949564725461547492)) = box36647_13_gram157_run0 := by decide +kernel

private def box36647_13_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram157_run0.bind (run row36647Orientation.signs 8 0x217071207210725471547083749280929842874290a182a9a96498649254725491547492a062605260515021a46592654265))).map Grid.toRows)
private def box36647_13_gram157_run8 : Option (Grid 11) := box36647_13_gram157_run8Rows.map Grid.ofRows
private theorem box36647_13_gram157_run8_eq : (box36647_13_gram157_run0.bind (run row36647Orientation.signs 8 0x217071207210725471547083749280929842874290a182a9a96498649254725491547492a062605260515021a46592654265)) = box36647_13_gram157_run8 := by decide +kernel

private def box36647_13_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram157_run8.bind (run row36647Orientation.signs 8 0x217071207210725471547083749280929842874290a182a9a9649864925472549154))).map Grid.toRows)
private def box36647_13_gram157_run16 : Option (Grid 11) := box36647_13_gram157_run16Rows.map Grid.ofRows
private theorem box36647_13_gram157_run16_eq : (box36647_13_gram157_run8.bind (run row36647Orientation.signs 8 0x217071207210725471547083749280929842874290a182a9a9649864925472549154)) = box36647_13_gram157_run16 := by decide +kernel

private def box36647_13_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram157_run16.bind (run row36647Orientation.signs 8 0x217071207210725471547083749280929842))).map Grid.toRows)
private def box36647_13_gram157_run24 : Option (Grid 11) := box36647_13_gram157_run24Rows.map Grid.ofRows
private theorem box36647_13_gram157_run24_eq : (box36647_13_gram157_run16.bind (run row36647Orientation.signs 8 0x217071207210725471547083749280929842)) = box36647_13_gram157_run24 := by decide +kernel

private def box36647_13_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram157_run24.bind (run row36647Orientation.signs 1 0x2170))).map Grid.toRows)
private def box36647_13_gram157_run32 : Option (Grid 11) := box36647_13_gram157_run32Rows.map Grid.ofRows
private theorem box36647_13_gram157_run32_eq : (box36647_13_gram157_run24.bind (run row36647Orientation.signs 1 0x2170)) = box36647_13_gram157_run32 := by decide +kernel

private theorem box36647_13_gram157_run : box36647_13_gram156_left.bind (run row36647Orientation.signs 33 0x217071207210725471547083749280929842874290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a486949564725461547492) = box36647_13_gram157_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x217071207210725471547083749280929842874290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a486949564725461547492 box36647_13_gram157_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x217071207210725471547083749280929842874290a182a9a96498649254725491547492a062605260515021a46592654265 box36647_13_gram157_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x217071207210725471547083749280929842874290a182a9a9649864925472549154 box36647_13_gram157_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x217071207210725471547083749280929842 box36647_13_gram157_run24_eq (box36647_13_gram157_run32_eq))))

def box36647_13_gram157 : Tree 11 := .close 33 0x217071207210725471547083749280929842874290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a486949564725461547492
private theorem box36647_13_gram157_checked : box36647_13_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram156_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram157_run (by decide +kernel)

private def box36647_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram156_right.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a9a96498649254725491547492a0626052a4659265426586a49564))).map Grid.toRows)
private def box36647_13_gram158_run0 : Option (Grid 11) := box36647_13_gram158_run0Rows.map Grid.ofRows
private theorem box36647_13_gram158_run0_eq : (box36647_13_gram156_right.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a9a96498649254725491547492a0626052a4659265426586a49564)) = box36647_13_gram158_run0 := by decide +kernel

private def box36647_13_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram158_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a9a9649864925472549154))).map Grid.toRows)
private def box36647_13_gram158_run8 : Option (Grid 11) := box36647_13_gram158_run8Rows.map Grid.ofRows
private theorem box36647_13_gram158_run8_eq : (box36647_13_gram158_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929842874290a1904182a9a9649864925472549154)) = box36647_13_gram158_run8 := by decide +kernel

private def box36647_13_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram158_run8.bind (run row36647Orientation.signs 7 0x7210715470837492809298428742))).map Grid.toRows)
private def box36647_13_gram158_run16 : Option (Grid 11) := box36647_13_gram158_run16Rows.map Grid.ofRows
private theorem box36647_13_gram158_run16_eq : (box36647_13_gram158_run8.bind (run row36647Orientation.signs 7 0x7210715470837492809298428742)) = box36647_13_gram158_run16 := by decide +kernel

private theorem box36647_13_gram158_run : box36647_13_gram156_right.bind (run row36647Orientation.signs 23 0x721071547083749280929842874290a1904182a9a96498649254725491547492a0626052a4659265426586a49564) = box36647_13_gram158_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x721071547083749280929842874290a1904182a9a96498649254725491547492a0626052a4659265426586a49564 box36647_13_gram158_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x721071547083749280929842874290a1904182a9a9649864925472549154 box36647_13_gram158_run8_eq (box36647_13_gram158_run16_eq))

def box36647_13_gram158 : Tree 11 := .close 23 0x721071547083749280929842874290a1904182a9a96498649254725491547492a0626052a4659265426586a49564
private theorem box36647_13_gram158_checked : box36647_13_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram158_run (by decide +kernel)

def box36647_13_gram156 : Tree 11 := .split 18 0x7254749272547492725474927254749272547492925490417495a4654265956442514051 4 6 (-187858038704700) box36647_13_gram157 box36647_13_gram158
private theorem box36647_13_gram156_checked : box36647_13_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram155_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram156_run box36647_13_gram156_left_eq box36647_13_gram156_right_eq box36647_13_gram157_checked box36647_13_gram158_checked

private def box36647_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram155_right.bind (run row36647Orientation.signs 8 0xa06260a186a4a9649154a0626052605190415021a465a165216595649154615442514051))).map Grid.toRows)
private def box36647_13_gram159_run0 : Option (Grid 11) := box36647_13_gram159_run0Rows.map Grid.ofRows
private theorem box36647_13_gram159_run0_eq : (box36647_13_gram155_right.bind (run row36647Orientation.signs 8 0xa06260a186a4a9649154a0626052605190415021a465a165216595649154615442514051)) = box36647_13_gram159_run0 := by decide +kernel

private def box36647_13_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram159_run0.bind (run row36647Orientation.signs 8 0xa06260a186a4a9649154a0626052605190415021))).map Grid.toRows)
private def box36647_13_gram159_run8 : Option (Grid 11) := box36647_13_gram159_run8Rows.map Grid.ofRows
private theorem box36647_13_gram159_run8_eq : (box36647_13_gram159_run0.bind (run row36647Orientation.signs 8 0xa06260a186a4a9649154a0626052605190415021)) = box36647_13_gram159_run8 := by decide +kernel

private def box36647_13_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram159_run8.bind (run row36647Orientation.signs 2 0xa06260a1))).map Grid.toRows)
private def box36647_13_gram159_run16 : Option (Grid 11) := box36647_13_gram159_run16Rows.map Grid.ofRows
private theorem box36647_13_gram159_run16_eq : (box36647_13_gram159_run8.bind (run row36647Orientation.signs 2 0xa06260a1)) = box36647_13_gram159_run16 := by decide +kernel

private theorem box36647_13_gram159_run : box36647_13_gram155_right.bind (run row36647Orientation.signs 18 0xa06260a186a4a9649154a0626052605190415021a465a165216595649154615442514051) = box36647_13_gram159_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa06260a186a4a9649154a0626052605190415021a465a165216595649154615442514051 box36647_13_gram159_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa06260a186a4a9649154a0626052605190415021 box36647_13_gram159_run8_eq (box36647_13_gram159_run16_eq))

private def box36647_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram159_run16 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram159_left : Option (Grid 11) := box36647_13_gram159_leftRows.map Grid.ofRows
private theorem box36647_13_gram159_left_eq : splitChild? row36647Orientation.signs box36647_13_gram159_run16 0 0 4 6 (-187858038704700) false = box36647_13_gram159_left := by decide +kernel

private def box36647_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram159_run16 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram159_right : Option (Grid 11) := box36647_13_gram159_rightRows.map Grid.ofRows
private theorem box36647_13_gram159_right_eq : splitChild? row36647Orientation.signs box36647_13_gram159_run16 0 0 4 6 (-187858038704700) true = box36647_13_gram159_right := by decide +kernel

private def box36647_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram159_left.bind (run row36647Orientation.signs 8 0x95747492745171207083874282a980a9a964986492547254749290a142a6a46592654265a1658694a96495646154))).map Grid.toRows)
private def box36647_13_gram160_run0 : Option (Grid 11) := box36647_13_gram160_run0Rows.map Grid.ofRows
private theorem box36647_13_gram160_run0_eq : (box36647_13_gram159_left.bind (run row36647Orientation.signs 8 0x95747492745171207083874282a980a9a964986492547254749290a142a6a46592654265a1658694a96495646154)) = box36647_13_gram160_run0 := by decide +kernel

private def box36647_13_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram160_run0.bind (run row36647Orientation.signs 8 0x95747492745171207083874282a980a9a964986492547254749290a142a6))).map Grid.toRows)
private def box36647_13_gram160_run8 : Option (Grid 11) := box36647_13_gram160_run8Rows.map Grid.ofRows
private theorem box36647_13_gram160_run8_eq : (box36647_13_gram160_run0.bind (run row36647Orientation.signs 8 0x95747492745171207083874282a980a9a964986492547254749290a142a6)) = box36647_13_gram160_run8 := by decide +kernel

private def box36647_13_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram160_run8.bind (run row36647Orientation.signs 7 0x95747492745171207083874282a9))).map Grid.toRows)
private def box36647_13_gram160_run16 : Option (Grid 11) := box36647_13_gram160_run16Rows.map Grid.ofRows
private theorem box36647_13_gram160_run16_eq : (box36647_13_gram160_run8.bind (run row36647Orientation.signs 7 0x95747492745171207083874282a9)) = box36647_13_gram160_run16 := by decide +kernel

private theorem box36647_13_gram160_run : box36647_13_gram159_left.bind (run row36647Orientation.signs 23 0x95747492745171207083874282a980a9a964986492547254749290a142a6a46592654265a1658694a96495646154) = box36647_13_gram160_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x95747492745171207083874282a980a9a964986492547254749290a142a6a46592654265a1658694a96495646154 box36647_13_gram160_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x95747492745171207083874282a980a9a964986492547254749290a142a6 box36647_13_gram160_run8_eq (box36647_13_gram160_run16_eq))

def box36647_13_gram160 : Tree 11 := .close 23 0x95747492745171207083874282a980a9a964986492547254749290a142a6a46592654265a1658694a96495646154
private theorem box36647_13_gram160_checked : box36647_13_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram159_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram160_run (by decide +kernel)

private def box36647_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram159_right.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a1502182a980a942a67495a4659265a165216586a4a964986495646154a06290a160a1))).map Grid.toRows)
private def box36647_13_gram161_run0 : Option (Grid 11) := box36647_13_gram161_run0Rows.map Grid.ofRows
private theorem box36647_13_gram161_run0_eq : (box36647_13_gram159_right.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a1502182a980a942a67495a4659265a165216586a4a964986495646154a06290a160a1)) = box36647_13_gram161_run0 := by decide +kernel

private def box36647_13_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram161_run0.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a1502182a980a942a67495a4659265a1652165))).map Grid.toRows)
private def box36647_13_gram161_run8 : Option (Grid 11) := box36647_13_gram161_run8Rows.map Grid.ofRows
private theorem box36647_13_gram161_run8_eq : (box36647_13_gram161_run0.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a1502182a980a942a67495a4659265a1652165)) = box36647_13_gram161_run8 := by decide +kernel

private def box36647_13_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram161_run8.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a15021))).map Grid.toRows)
private def box36647_13_gram161_run16 : Option (Grid 11) := box36647_13_gram161_run16Rows.map Grid.ofRows
private theorem box36647_13_gram161_run16_eq : (box36647_13_gram161_run8.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a15021)) = box36647_13_gram161_run16 := by decide +kernel

private def box36647_13_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram161_run16.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842874290a1405182a9a964986492547254))).map Grid.toRows)
private def box36647_13_gram161_run24 : Option (Grid 11) := box36647_13_gram161_run24Rows.map Grid.ofRows
private theorem box36647_13_gram161_run24_eq : (box36647_13_gram161_run16.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842874290a1405182a9a964986492547254)) = box36647_13_gram161_run24 := by decide +kernel

private def box36647_13_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram161_run24.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842))).map Grid.toRows)
private def box36647_13_gram161_run32 : Option (Grid 11) := box36647_13_gram161_run32Rows.map Grid.ofRows
private theorem box36647_13_gram161_run32_eq : (box36647_13_gram161_run24.bind (run row36647Orientation.signs 8 0x409790754075507470837492809290729842)) = box36647_13_gram161_run32 := by decide +kernel

private def box36647_13_gram161_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram161_run32.bind (run row36647Orientation.signs 1 0x4097))).map Grid.toRows)
private def box36647_13_gram161_run40 : Option (Grid 11) := box36647_13_gram161_run40Rows.map Grid.ofRows
private theorem box36647_13_gram161_run40_eq : (box36647_13_gram161_run32.bind (run row36647Orientation.signs 1 0x4097)) = box36647_13_gram161_run40 := by decide +kernel

private theorem box36647_13_gram161_run : box36647_13_gram159_right.bind (run row36647Orientation.signs 41 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a1502182a980a942a67495a4659265a165216586a4a964986495646154a06290a160a1) = box36647_13_gram161_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a1502182a980a942a67495a4659265a165216586a4a964986495646154a06290a160a1 box36647_13_gram161_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a1502182a980a942a67495a4659265a1652165 box36647_13_gram161_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a15021 box36647_13_gram161_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x409790754075507470837492809290729842874290a1405182a9a964986492547254 box36647_13_gram161_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x409790754075507470837492809290729842 box36647_13_gram161_run32_eq (box36647_13_gram161_run40_eq)))))

def box36647_13_gram161 : Tree 11 := .close 41 0x409790754075507470837492809290729842874290a1405182a9a964986492547254915470837492a062874260a150a1502182a980a942a67495a4659265a165216586a4a964986495646154a06290a160a1
private theorem box36647_13_gram161_checked : box36647_13_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram159_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram161_run (by decide +kernel)

def box36647_13_gram159 : Tree 11 := .split 18 0xa06260a186a4a9649154a0626052605190415021a465a165216595649154615442514051 4 6 (-187858038704700) box36647_13_gram160 box36647_13_gram161
private theorem box36647_13_gram159_checked : box36647_13_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram155_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram159_run box36647_13_gram159_left_eq box36647_13_gram159_right_eq box36647_13_gram160_checked box36647_13_gram161_checked

def box36647_13_gram155 : Tree 11 := .split 3 0x502186949564 4 5 (64079977208826) box36647_13_gram156 box36647_13_gram159
private theorem box36647_13_gram155_checked : box36647_13_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram154_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram155_run box36647_13_gram155_left_eq box36647_13_gram155_right_eq box36647_13_gram156_checked box36647_13_gram159_checked

private def box36647_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram154_right.bind (run row36647Orientation.signs 8 0x9154905260525021a465216595646154))).map Grid.toRows)
private def box36647_13_gram162_run0 : Option (Grid 11) := box36647_13_gram162_run0Rows.map Grid.ofRows
private theorem box36647_13_gram162_run0_eq : (box36647_13_gram154_right.bind (run row36647Orientation.signs 8 0x9154905260525021a465216595646154)) = box36647_13_gram162_run0 := by decide +kernel

private theorem box36647_13_gram162_run : box36647_13_gram154_right.bind (run row36647Orientation.signs 8 0x9154905260525021a465216595646154) = box36647_13_gram162_run0 :=
  box36647_13_gram162_run0_eq

private def box36647_13_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram162_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram162_left : Option (Grid 11) := box36647_13_gram162_leftRows.map Grid.ofRows
private theorem box36647_13_gram162_left_eq : splitChild? row36647Orientation.signs box36647_13_gram162_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram162_left := by decide +kernel

private def box36647_13_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram162_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram162_right : Option (Grid 11) := box36647_13_gram162_rightRows.map Grid.ofRows
private theorem box36647_13_gram162_right_eq : splitChild? row36647Orientation.signs box36647_13_gram162_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram162_right := by decide +kernel

private def box36647_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram162_left.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092984290a1405182a9a9649864926492547254749250a142a6a4659265a16586a4869495649164a062a461))).map Grid.toRows)
private def box36647_13_gram163_run0 : Option (Grid 11) := box36647_13_gram163_run0Rows.map Grid.ofRows
private theorem box36647_13_gram163_run0_eq : (box36647_13_gram162_left.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092984290a1405182a9a9649864926492547254749250a142a6a4659265a16586a4869495649164a062a461)) = box36647_13_gram163_run0 := by decide +kernel

private def box36647_13_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram163_run0.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092984290a1405182a9a9649864926492547254749250a142a6a465))).map Grid.toRows)
private def box36647_13_gram163_run8 : Option (Grid 11) := box36647_13_gram163_run8Rows.map Grid.ofRows
private theorem box36647_13_gram163_run8_eq : (box36647_13_gram163_run0.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092984290a1405182a9a9649864926492547254749250a142a6a465)) = box36647_13_gram163_run8 := by decide +kernel

private def box36647_13_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram163_run8.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092984290a1405182a9a964))).map Grid.toRows)
private def box36647_13_gram163_run16 : Option (Grid 11) := box36647_13_gram163_run16Rows.map Grid.ofRows
private theorem box36647_13_gram163_run16_eq : (box36647_13_gram163_run8.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092984290a1405182a9a964)) = box36647_13_gram163_run16 := by decide +kernel

private def box36647_13_gram163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram163_run16.bind (run row36647Orientation.signs 4 0x4075507470838073))).map Grid.toRows)
private def box36647_13_gram163_run24 : Option (Grid 11) := box36647_13_gram163_run24Rows.map Grid.ofRows
private theorem box36647_13_gram163_run24_eq : (box36647_13_gram163_run16.bind (run row36647Orientation.signs 4 0x4075507470838073)) = box36647_13_gram163_run24 := by decide +kernel

private theorem box36647_13_gram163_run : box36647_13_gram162_left.bind (run row36647Orientation.signs 28 0x4075507470838073879274928092984290a1405182a9a9649864926492547254749250a142a6a4659265a16586a4869495649164a062a461) = box36647_13_gram163_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x4075507470838073879274928092984290a1405182a9a9649864926492547254749250a142a6a4659265a16586a4869495649164a062a461 box36647_13_gram163_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x4075507470838073879274928092984290a1405182a9a9649864926492547254749250a142a6a465 box36647_13_gram163_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x4075507470838073879274928092984290a1405182a9a964 box36647_13_gram163_run16_eq (box36647_13_gram163_run24_eq)))

def box36647_13_gram163 : Tree 11 := .close 28 0x4075507470838073879274928092984290a1405182a9a9649864926492547254749250a142a6a4659265a16586a4869495649164a062a461
private theorem box36647_13_gram163_checked : box36647_13_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram162_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram163_run (by decide +kernel)

private def box36647_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram162_right.bind (run row36647Orientation.signs 2 0xa6526541))).map Grid.toRows)
private def box36647_13_gram164_run0 : Option (Grid 11) := box36647_13_gram164_run0Rows.map Grid.ofRows
private theorem box36647_13_gram164_run0_eq : (box36647_13_gram162_right.bind (run row36647Orientation.signs 2 0xa6526541)) = box36647_13_gram164_run0 := by decide +kernel

private theorem box36647_13_gram164_run : box36647_13_gram162_right.bind (run row36647Orientation.signs 2 0xa6526541) = box36647_13_gram164_run0 :=
  box36647_13_gram164_run0_eq

def box36647_13_gram164 : Tree 11 := .close 2 0xa6526541
private theorem box36647_13_gram164_checked : box36647_13_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram162_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram164_run (by decide +kernel)

def box36647_13_gram162 : Tree 11 := .split 8 0x9154905260525021a465216595646154 4 6 (-163102426405526) box36647_13_gram163 box36647_13_gram164
private theorem box36647_13_gram162_checked : box36647_13_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram154_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram162_run box36647_13_gram162_left_eq box36647_13_gram162_right_eq box36647_13_gram163_checked box36647_13_gram164_checked

def box36647_13_gram154 : Tree 11 := .split 9 0xa4524251216521a66154a2656194915465a2 4 6 (-175480232555113) box36647_13_gram155 box36647_13_gram162
private theorem box36647_13_gram154_checked : box36647_13_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram153_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram154_run box36647_13_gram154_left_eq box36647_13_gram154_right_eq box36647_13_gram155_checked box36647_13_gram162_checked

private def box36647_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram153_right.bind (run row36647Orientation.signs 8 0xa452405242515021216521a5a165615421a6619491549564))).map Grid.toRows)
private def box36647_13_gram165_run0 : Option (Grid 11) := box36647_13_gram165_run0Rows.map Grid.ofRows
private theorem box36647_13_gram165_run0_eq : (box36647_13_gram153_right.bind (run row36647Orientation.signs 8 0xa452405242515021216521a5a165615421a6619491549564)) = box36647_13_gram165_run0 := by decide +kernel

private def box36647_13_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram165_run0.bind (run row36647Orientation.signs 4 0xa452405242515021))).map Grid.toRows)
private def box36647_13_gram165_run8 : Option (Grid 11) := box36647_13_gram165_run8Rows.map Grid.ofRows
private theorem box36647_13_gram165_run8_eq : (box36647_13_gram165_run0.bind (run row36647Orientation.signs 4 0xa452405242515021)) = box36647_13_gram165_run8 := by decide +kernel

private theorem box36647_13_gram165_run : box36647_13_gram153_right.bind (run row36647Orientation.signs 12 0xa452405242515021216521a5a165615421a6619491549564) = box36647_13_gram165_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa452405242515021216521a5a165615421a6619491549564 box36647_13_gram165_run0_eq (box36647_13_gram165_run8_eq)

private def box36647_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram165_run8 0 0 4 6 (-178641837361425) false).map Grid.toRows)
private def box36647_13_gram165_left : Option (Grid 11) := box36647_13_gram165_leftRows.map Grid.ofRows
private theorem box36647_13_gram165_left_eq : splitChild? row36647Orientation.signs box36647_13_gram165_run8 0 0 4 6 (-178641837361425) false = box36647_13_gram165_left := by decide +kernel

private def box36647_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram165_run8 0 0 4 6 (-178641837361425) true).map Grid.toRows)
private def box36647_13_gram165_right : Option (Grid 11) := box36647_13_gram165_rightRows.map Grid.ofRows
private theorem box36647_13_gram165_right_eq : splitChild? row36647Orientation.signs box36647_13_gram165_run8 0 0 4 6 (-178641837361425) true = box36647_13_gram165_right := by decide +kernel

private def box36647_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram165_left.bind (run row36647Orientation.signs 5 0x90419154405186949564))).map Grid.toRows)
private def box36647_13_gram166_run0 : Option (Grid 11) := box36647_13_gram166_run0Rows.map Grid.ofRows
private theorem box36647_13_gram166_run0_eq : (box36647_13_gram165_left.bind (run row36647Orientation.signs 5 0x90419154405186949564)) = box36647_13_gram166_run0 := by decide +kernel

private theorem box36647_13_gram166_run : box36647_13_gram165_left.bind (run row36647Orientation.signs 5 0x90419154405186949564) = box36647_13_gram166_run0 :=
  box36647_13_gram166_run0_eq

private def box36647_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram166_run0 0 0 4 5 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram166_left : Option (Grid 11) := box36647_13_gram166_leftRows.map Grid.ofRows
private theorem box36647_13_gram166_left_eq : splitChild? row36647Orientation.signs box36647_13_gram166_run0 0 0 4 5 (88835589508000) false = box36647_13_gram166_left := by decide +kernel

private def box36647_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram166_run0 0 0 4 5 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram166_right : Option (Grid 11) := box36647_13_gram166_rightRows.map Grid.ofRows
private theorem box36647_13_gram166_right_eq : splitChild? row36647Orientation.signs box36647_13_gram166_run0 0 0 4 5 (88835589508000) true = box36647_13_gram166_right := by decide +kernel

private def box36647_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram166_left.bind (run row36647Orientation.signs 8 0x86a4a9649154a0626052504240515021a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_13_gram167_run0 : Option (Grid 11) := box36647_13_gram167_run0Rows.map Grid.ofRows
private theorem box36647_13_gram167_run0_eq : (box36647_13_gram166_left.bind (run row36647Orientation.signs 8 0x86a4a9649154a0626052504240515021a4654265a1652165956461544251)) = box36647_13_gram167_run0 := by decide +kernel

private def box36647_13_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram167_run0.bind (run row36647Orientation.signs 7 0x86a4a9649154a062605250424051))).map Grid.toRows)
private def box36647_13_gram167_run8 : Option (Grid 11) := box36647_13_gram167_run8Rows.map Grid.ofRows
private theorem box36647_13_gram167_run8_eq : (box36647_13_gram167_run0.bind (run row36647Orientation.signs 7 0x86a4a9649154a062605250424051)) = box36647_13_gram167_run8 := by decide +kernel

private theorem box36647_13_gram167_run : box36647_13_gram166_left.bind (run row36647Orientation.signs 15 0x86a4a9649154a0626052504240515021a4654265a1652165956461544251) = box36647_13_gram167_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x86a4a9649154a0626052504240515021a4654265a1652165956461544251 box36647_13_gram167_run0_eq (box36647_13_gram167_run8_eq)

private def box36647_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram167_run8 0 0 4 6 (-189438841107856) false).map Grid.toRows)
private def box36647_13_gram167_left : Option (Grid 11) := box36647_13_gram167_leftRows.map Grid.ofRows
private theorem box36647_13_gram167_left_eq : splitChild? row36647Orientation.signs box36647_13_gram167_run8 0 0 4 6 (-189438841107856) false = box36647_13_gram167_left := by decide +kernel

private def box36647_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram167_run8 0 0 4 6 (-189438841107856) true).map Grid.toRows)
private def box36647_13_gram167_right : Option (Grid 11) := box36647_13_gram167_rightRows.map Grid.ofRows
private theorem box36647_13_gram167_right_eq : splitChild? row36647Orientation.signs box36647_13_gram167_run8 0 0 4 6 (-189438841107856) true = box36647_13_gram167_right := by decide +kernel

private def box36647_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram167_left.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649864925471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1))).map Grid.toRows)
private def box36647_13_gram168_run0 : Option (Grid 11) := box36647_13_gram168_run0Rows.map Grid.ofRows
private theorem box36647_13_gram168_run0_eq : (box36647_13_gram167_left.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649864925471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1)) = box36647_13_gram168_run0 := by decide +kernel

private def box36647_13_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram168_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649864925471547492a062605290a160a1502142a6a4659265a165))).map Grid.toRows)
private def box36647_13_gram168_run8 : Option (Grid 11) := box36647_13_gram168_run8Rows.map Grid.ofRows
private theorem box36647_13_gram168_run8_eq : (box36647_13_gram168_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649864925471547492a062605290a160a1502142a6a4659265a165)) = box36647_13_gram168_run8 := by decide +kernel

private def box36647_13_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram168_run8.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649864925471547492a062))).map Grid.toRows)
private def box36647_13_gram168_run16 : Option (Grid 11) := box36647_13_gram168_run16Rows.map Grid.ofRows
private theorem box36647_13_gram168_run16_eq : (box36647_13_gram168_run8.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649864925471547492a062)) = box36647_13_gram168_run16 := by decide +kernel

private def box36647_13_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram168_run16.bind (run row36647Orientation.signs 8 0x21707120721071547083749287427021))).map Grid.toRows)
private def box36647_13_gram168_run24 : Option (Grid 11) := box36647_13_gram168_run24Rows.map Grid.ofRows
private theorem box36647_13_gram168_run24_eq : (box36647_13_gram168_run16.bind (run row36647Orientation.signs 8 0x21707120721071547083749287427021)) = box36647_13_gram168_run24 := by decide +kernel

private theorem box36647_13_gram168_run : box36647_13_gram167_left.bind (run row36647Orientation.signs 32 0x2170712072107154708374928742702182a980a9a9649864925471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1) = box36647_13_gram168_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x2170712072107154708374928742702182a980a9a9649864925471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1 box36647_13_gram168_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x2170712072107154708374928742702182a980a9a9649864925471547492a062605290a160a1502142a6a4659265a165 box36647_13_gram168_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x2170712072107154708374928742702182a980a9a9649864925471547492a062 box36647_13_gram168_run16_eq (box36647_13_gram168_run24_eq)))

def box36647_13_gram168 : Tree 11 := .close 32 0x2170712072107154708374928742702182a980a9a9649864925471547492a062605290a160a1502142a6a4659265a165216586a48694a96495646154a06260a1
private theorem box36647_13_gram168_checked : box36647_13_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram167_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram168_run (by decide +kernel)

private def box36647_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram167_right.bind (run row36647Orientation.signs 8 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051502182a980a942a67495a4659265a1652165a964986495646154a06290a160a1))).map Grid.toRows)
private def box36647_13_gram169_run0 : Option (Grid 11) := box36647_13_gram169_run0Rows.map Grid.ofRows
private theorem box36647_13_gram169_run0_eq : (box36647_13_gram167_right.bind (run row36647Orientation.signs 8 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051502182a980a942a67495a4659265a1652165a964986495646154a06290a160a1)) = box36647_13_gram169_run0 := by decide +kernel

private def box36647_13_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram169_run0.bind (run row36647Orientation.signs 8 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051502182a980a942a67495a4659265a165))).map Grid.toRows)
private def box36647_13_gram169_run8 : Option (Grid 11) := box36647_13_gram169_run8Rows.map Grid.ofRows
private theorem box36647_13_gram169_run8_eq : (box36647_13_gram169_run0.bind (run row36647Orientation.signs 8 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051502182a980a942a67495a4659265a165)) = box36647_13_gram169_run8 := by decide +kernel

private def box36647_13_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram169_run8.bind (run row36647Orientation.signs 8 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051))).map Grid.toRows)
private def box36647_13_gram169_run16 : Option (Grid 11) := box36647_13_gram169_run16Rows.map Grid.ofRows
private theorem box36647_13_gram169_run16_eq : (box36647_13_gram169_run8.bind (run row36647Orientation.signs 8 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051)) = box36647_13_gram169_run16 := by decide +kernel

private def box36647_13_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram169_run16.bind (run row36647Orientation.signs 8 0x7043749243824372407270424071745140513270712082a9925472547154))).map Grid.toRows)
private def box36647_13_gram169_run24 : Option (Grid 11) := box36647_13_gram169_run24Rows.map Grid.ofRows
private theorem box36647_13_gram169_run24_eq : (box36647_13_gram169_run16.bind (run row36647Orientation.signs 8 0x7043749243824372407270424071745140513270712082a9925472547154)) = box36647_13_gram169_run24 := by decide +kernel

private def box36647_13_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram169_run24.bind (run row36647Orientation.signs 7 0x7043749243824372407270424071))).map Grid.toRows)
private def box36647_13_gram169_run32 : Option (Grid 11) := box36647_13_gram169_run32Rows.map Grid.ofRows
private theorem box36647_13_gram169_run32_eq : (box36647_13_gram169_run24.bind (run row36647Orientation.signs 7 0x7043749243824372407270424071)) = box36647_13_gram169_run32 := by decide +kernel

private theorem box36647_13_gram169_run : box36647_13_gram167_right.bind (run row36647Orientation.signs 39 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051502182a980a942a67495a4659265a1652165a964986495646154a06290a160a1) = box36647_13_gram169_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051502182a980a942a67495a4659265a1652165a964986495646154a06290a160a1 box36647_13_gram169_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051502182a980a942a67495a4659265a165 box36647_13_gram169_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051 box36647_13_gram169_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x7043749243824372407270424071745140513270712082a9925472547154 box36647_13_gram169_run24_eq (box36647_13_gram169_run32_eq))))

def box36647_13_gram169 : Tree 11 := .close 39 0x7043749243824372407270424071745140513270712082a99254725471547054708374929842874250a140a14051502182a980a942a67495a4659265a1652165a964986495646154a06290a160a1
private theorem box36647_13_gram169_checked : box36647_13_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram167_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram169_run (by decide +kernel)

def box36647_13_gram167 : Tree 11 := .split 15 0x86a4a9649154a0626052504240515021a4654265a1652165956461544251 4 6 (-189438841107856) box36647_13_gram168 box36647_13_gram169
private theorem box36647_13_gram167_checked : box36647_13_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram166_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram167_run box36647_13_gram167_left_eq box36647_13_gram167_right_eq box36647_13_gram168_checked box36647_13_gram169_checked

private def box36647_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram166_right.bind (run row36647Orientation.signs 8 0xa9649154a06260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_13_gram170_run0 : Option (Grid 11) := box36647_13_gram170_run0Rows.map Grid.ofRows
private theorem box36647_13_gram170_run0_eq : (box36647_13_gram166_right.bind (run row36647Orientation.signs 8 0xa9649154a06260525042405150217495a4654265a1652165956461544251)) = box36647_13_gram170_run0 := by decide +kernel

private def box36647_13_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram170_run0.bind (run row36647Orientation.signs 7 0xa9649154a0626052504240515021))).map Grid.toRows)
private def box36647_13_gram170_run8 : Option (Grid 11) := box36647_13_gram170_run8Rows.map Grid.ofRows
private theorem box36647_13_gram170_run8_eq : (box36647_13_gram170_run0.bind (run row36647Orientation.signs 7 0xa9649154a0626052504240515021)) = box36647_13_gram170_run8 := by decide +kernel

private theorem box36647_13_gram170_run : box36647_13_gram166_right.bind (run row36647Orientation.signs 15 0xa9649154a06260525042405150217495a4654265a1652165956461544251) = box36647_13_gram170_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa9649154a06260525042405150217495a4654265a1652165956461544251 box36647_13_gram170_run0_eq (box36647_13_gram170_run8_eq)

private def box36647_13_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram170_run8 0 0 4 6 (-189438841107856) false).map Grid.toRows)
private def box36647_13_gram170_left : Option (Grid 11) := box36647_13_gram170_leftRows.map Grid.ofRows
private theorem box36647_13_gram170_left_eq : splitChild? row36647Orientation.signs box36647_13_gram170_run8 0 0 4 6 (-189438841107856) false = box36647_13_gram170_left := by decide +kernel

private def box36647_13_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram170_run8 0 0 4 6 (-189438841107856) true).map Grid.toRows)
private def box36647_13_gram170_right : Option (Grid 11) := box36647_13_gram170_rightRows.map Grid.ofRows
private theorem box36647_13_gram170_right_eq : splitChild? row36647Orientation.signs box36647_13_gram170_run8 0 0 4 6 (-189438841107856) true = box36647_13_gram170_right := by decide +kernel

private def box36647_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram170_left.bind (run row36647Orientation.signs 8 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492a062605290a160a14051502192a6a465a165216586a48694a9646154a06260a1))).map Grid.toRows)
private def box36647_13_gram171_run0 : Option (Grid 11) := box36647_13_gram171_run0Rows.map Grid.ofRows
private theorem box36647_13_gram171_run0_eq : (box36647_13_gram170_left.bind (run row36647Orientation.signs 8 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492a062605290a160a14051502192a6a465a165216586a48694a9646154a06260a1)) = box36647_13_gram171_run0 := by decide +kernel

private def box36647_13_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram171_run0.bind (run row36647Orientation.signs 8 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492a062605290a160a14051502192a6a465))).map Grid.toRows)
private def box36647_13_gram171_run8 : Option (Grid 11) := box36647_13_gram171_run8Rows.map Grid.ofRows
private theorem box36647_13_gram171_run8_eq : (box36647_13_gram171_run0.bind (run row36647Orientation.signs 8 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492a062605290a160a14051502192a6a465)) = box36647_13_gram171_run8 := by decide +kernel

private def box36647_13_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram171_run8.bind (run row36647Orientation.signs 8 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492))).map Grid.toRows)
private def box36647_13_gram171_run16 : Option (Grid 11) := box36647_13_gram171_run16Rows.map Grid.ofRows
private theorem box36647_13_gram171_run16_eq : (box36647_13_gram171_run8.bind (run row36647Orientation.signs 8 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492)) = box36647_13_gram171_run16 := by decide +kernel

private def box36647_13_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram171_run16.bind (run row36647Orientation.signs 8 0x8073807287427042407174517021712082a9986471547083749287427042))).map Grid.toRows)
private def box36647_13_gram171_run24 : Option (Grid 11) := box36647_13_gram171_run24Rows.map Grid.ofRows
private theorem box36647_13_gram171_run24_eq : (box36647_13_gram171_run16.bind (run row36647Orientation.signs 8 0x8073807287427042407174517021712082a9986471547083749287427042)) = box36647_13_gram171_run24 := by decide +kernel

private def box36647_13_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram171_run24.bind (run row36647Orientation.signs 7 0x8073807287427042407174517021))).map Grid.toRows)
private def box36647_13_gram171_run32 : Option (Grid 11) := box36647_13_gram171_run32Rows.map Grid.ofRows
private theorem box36647_13_gram171_run32_eq : (box36647_13_gram171_run24.bind (run row36647Orientation.signs 7 0x8073807287427042407174517021)) = box36647_13_gram171_run32 := by decide +kernel

private theorem box36647_13_gram171_run : box36647_13_gram170_left.bind (run row36647Orientation.signs 39 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492a062605290a160a14051502192a6a465a165216586a48694a9646154a06260a1) = box36647_13_gram171_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492a062605290a160a14051502192a6a465a165216586a48694a9646154a06260a1 box36647_13_gram171_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492a062605290a160a14051502192a6a465 box36647_13_gram171_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492 box36647_13_gram171_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x8073807287427042407174517021712082a9986471547083749287427042 box36647_13_gram171_run24_eq (box36647_13_gram171_run32_eq))))

def box36647_13_gram171 : Tree 11 := .close 39 0x8073807287427042407174517021712082a998647154708374928742704240a182a980a992a686a4a96498647492a062605290a160a14051502192a6a465a165216586a48694a9646154a06260a1
private theorem box36647_13_gram171_checked : box36647_13_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram170_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram171_run (by decide +kernel)

private def box36647_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram170_right.bind (run row36647Orientation.signs 8 0x40a88073a06260528742704240a14051502182a980a942a67495a46592652165a96498649564615490a1))).map Grid.toRows)
private def box36647_13_gram172_run0 : Option (Grid 11) := box36647_13_gram172_run0Rows.map Grid.ofRows
private theorem box36647_13_gram172_run0_eq : (box36647_13_gram170_right.bind (run row36647Orientation.signs 8 0x40a88073a06260528742704240a14051502182a980a942a67495a46592652165a96498649564615490a1)) = box36647_13_gram172_run0 := by decide +kernel

private def box36647_13_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram172_run0.bind (run row36647Orientation.signs 8 0x40a88073a06260528742704240a14051502182a980a942a67495))).map Grid.toRows)
private def box36647_13_gram172_run8 : Option (Grid 11) := box36647_13_gram172_run8Rows.map Grid.ofRows
private theorem box36647_13_gram172_run8_eq : (box36647_13_gram172_run0.bind (run row36647Orientation.signs 8 0x40a88073a06260528742704240a14051502182a980a942a67495)) = box36647_13_gram172_run8 := by decide +kernel

private def box36647_13_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram172_run8.bind (run row36647Orientation.signs 5 0x40a88073a06260528742))).map Grid.toRows)
private def box36647_13_gram172_run16 : Option (Grid 11) := box36647_13_gram172_run16Rows.map Grid.ofRows
private theorem box36647_13_gram172_run16_eq : (box36647_13_gram172_run8.bind (run row36647Orientation.signs 5 0x40a88073a06260528742)) = box36647_13_gram172_run16 := by decide +kernel

private theorem box36647_13_gram172_run : box36647_13_gram170_right.bind (run row36647Orientation.signs 21 0x40a88073a06260528742704240a14051502182a980a942a67495a46592652165a96498649564615490a1) = box36647_13_gram172_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a88073a06260528742704240a14051502182a980a942a67495a46592652165a96498649564615490a1 box36647_13_gram172_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a88073a06260528742704240a14051502182a980a942a67495 box36647_13_gram172_run8_eq (box36647_13_gram172_run16_eq))

def box36647_13_gram172 : Tree 11 := .close 21 0x40a88073a06260528742704240a14051502182a980a942a67495a46592652165a96498649564615490a1
private theorem box36647_13_gram172_checked : box36647_13_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram170_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram172_run (by decide +kernel)

def box36647_13_gram170 : Tree 11 := .split 15 0xa9649154a06260525042405150217495a4654265a1652165956461544251 4 6 (-189438841107856) box36647_13_gram171 box36647_13_gram172
private theorem box36647_13_gram170_checked : box36647_13_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram166_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram170_run box36647_13_gram170_left_eq box36647_13_gram170_right_eq box36647_13_gram171_checked box36647_13_gram172_checked

def box36647_13_gram166 : Tree 11 := .split 5 0x90419154405186949564 4 5 (88835589508000) box36647_13_gram167 box36647_13_gram170
private theorem box36647_13_gram166_checked : box36647_13_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram165_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram166_run box36647_13_gram166_left_eq box36647_13_gram166_right_eq box36647_13_gram167_checked box36647_13_gram170_checked

private def box36647_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram165_right.bind (run row36647Orientation.signs 2 0xa6526541))).map Grid.toRows)
private def box36647_13_gram173_run0 : Option (Grid 11) := box36647_13_gram173_run0Rows.map Grid.ofRows
private theorem box36647_13_gram173_run0_eq : (box36647_13_gram165_right.bind (run row36647Orientation.signs 2 0xa6526541)) = box36647_13_gram173_run0 := by decide +kernel

private theorem box36647_13_gram173_run : box36647_13_gram165_right.bind (run row36647Orientation.signs 2 0xa6526541) = box36647_13_gram173_run0 :=
  box36647_13_gram173_run0_eq

def box36647_13_gram173 : Tree 11 := .close 2 0xa6526541
private theorem box36647_13_gram173_checked : box36647_13_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram165_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram173_run (by decide +kernel)

def box36647_13_gram165 : Tree 11 := .split 12 0xa452405242515021216521a5a165615421a6619491549564 4 6 (-178641837361425) box36647_13_gram166 box36647_13_gram173
private theorem box36647_13_gram165_checked : box36647_13_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram153_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram165_run box36647_13_gram165_left_eq box36647_13_gram165_right_eq box36647_13_gram166_checked box36647_13_gram173_checked

def box36647_13_gram153 : Tree 11 := .split 11 0xa26565a2a26565a2a26565a2a26565a261a5a2659564 4 5 (76457783358413) box36647_13_gram154 box36647_13_gram165
theorem box36647_13_gram153_checked : box36647_13_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram152_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram153_run box36647_13_gram153_left_eq box36647_13_gram153_right_eq box36647_13_gram154_checked box36647_13_gram165_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
