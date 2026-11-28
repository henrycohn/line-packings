module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_22_gram35_run : box30328_22_gram34_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram34_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram34_left

private def box30328_22_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram34_left 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram35_left : Option (Grid 12) := box30328_22_gram35_leftRows.map Grid.ofRows
private theorem box30328_22_gram35_left_eq : splitChild? row30328Orientation.signs box30328_22_gram34_left 0 0 5 7 (-187146056203559) false = box30328_22_gram35_left := by decide +kernel

private def box30328_22_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram34_left 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram35_right : Option (Grid 12) := box30328_22_gram35_rightRows.map Grid.ofRows
private theorem box30328_22_gram35_right_eq : splitChild? row30328Orientation.signs box30328_22_gram34_left 0 0 5 7 (-187146056203559) true = box30328_22_gram35_right := by decide +kernel

private def box30328_22_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram35_left.bind (run row30328Orientation.signs 32 0xb073b3a0a37072b5b073a072b05274b1b271b3a0a3707120721072b571a5b052b271a051a1207120721072b571a5b073a072b271b3a0a120712072b5b073a072b052b271721072b571a5a120a072b271a3707210b3a771a5a051a370a120a072721071a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram36_run0 : Option (Grid 12) := box30328_22_gram36_run0Rows.map Grid.ofRows
private theorem box30328_22_gram36_run0_eq : (box30328_22_gram35_left.bind (run row30328Orientation.signs 32 0xb073b3a0a37072b5b073a072b05274b1b271b3a0a3707120721072b571a5b052b271a051a1207120721072b571a5b073a072b271b3a0a120712072b5b073a072b052b271721072b571a5a120a072b271a3707210b3a771a5a051a370a120a072721071a5a051712072b5a1b5b2a5ba75)) = box30328_22_gram36_run0 := by decide +kernel

private def box30328_22_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram36_run0.bind (run row30328Orientation.signs 24 0xb073b3a0a37072b5b073a072b05274b1b271b3a0a3707120721072b571a5b052b271a051a1207120721072b571a5b073))).map Grid.toRows)
private def box30328_22_gram36_run32 : Option (Grid 12) := box30328_22_gram36_run32Rows.map Grid.ofRows
private theorem box30328_22_gram36_run32_eq : (box30328_22_gram36_run0.bind (run row30328Orientation.signs 24 0xb073b3a0a37072b5b073a072b05274b1b271b3a0a3707120721072b571a5b052b271a051a1207120721072b571a5b073)) = box30328_22_gram36_run32 := by decide +kernel

private theorem box30328_22_gram36_run : box30328_22_gram35_left.bind (run row30328Orientation.signs 56 0xb073b3a0a37072b5b073a072b05274b1b271b3a0a3707120721072b571a5b052b271a051a1207120721072b571a5b073a072b271b3a0a120712072b5b073a072b052b271721072b571a5a120a072b271a3707210b3a771a5a051a370a120a072721071a5a051712072b5a1b5b2a5ba75) = box30328_22_gram36_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xb073b3a0a37072b5b073a072b05274b1b271b3a0a3707120721072b571a5b052b271a051a1207120721072b571a5b073a072b271b3a0a120712072b5b073a072b052b271721072b571a5a120a072b271a3707210b3a771a5a051a370a120a072721071a5a051712072b5a1b5b2a5ba75 box30328_22_gram36_run0_eq (box30328_22_gram36_run32_eq)

private def box30328_22_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram36_run32 0 0 0 5 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram36_left : Option (Grid 12) := box30328_22_gram36_leftRows.map Grid.ofRows
private theorem box30328_22_gram36_left_eq : splitChild? row30328Orientation.signs box30328_22_gram36_run32 0 0 0 5 (105357406632722) false = box30328_22_gram36_left := by decide +kernel

private def box30328_22_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram36_run32 0 0 0 5 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram36_right : Option (Grid 12) := box30328_22_gram36_rightRows.map Grid.ofRows
private theorem box30328_22_gram36_right_eq : splitChild? row30328Orientation.signs box30328_22_gram36_run32 0 0 0 5 (105357406632722) true = box30328_22_gram36_right := by decide +kernel

private def box30328_22_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram36_left.bind (run row30328Orientation.signs 32 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a2538053a37280528732653263b882b68653a2538253a37263726532403153203120321063b843b882b6865363726172653265b0b370b250532071203120b3107210321086baa853a37263726072b07131505320712031207210321053b731b7a8b5b3a07120312072b5a372a072b0523270b210721072b5b052b2714251a0512150))).map Grid.toRows)
private def box30328_22_gram37_run0 : Option (Grid 12) := box30328_22_gram37_run0Rows.map Grid.ofRows
private theorem box30328_22_gram37_run0_eq : (box30328_22_gram36_left.bind (run row30328Orientation.signs 32 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a2538053a37280528732653263b882b68653a2538253a37263726532403153203120321063b843b882b6865363726172653265b0b370b250532071203120b3107210321086baa853a37263726072b07131505320712031207210321053b731b7a8b5b3a07120312072b5a372a072b0523270b210721072b5b052b2714251a0512150)) = box30328_22_gram37_run0 := by decide +kernel

private def box30328_22_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram37_run0.bind (run row30328Orientation.signs 32 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a2538053a37280528732653263b882b68653a2538253a37263726532403153203120321063b843b882b6865363726172653265b0b370b250532071203120b3107210))).map Grid.toRows)
private def box30328_22_gram37_run32 : Option (Grid 12) := box30328_22_gram37_run32Rows.map Grid.ofRows
private theorem box30328_22_gram37_run32_eq : (box30328_22_gram37_run0.bind (run row30328Orientation.signs 32 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a2538053a37280528732653263b882b68653a2538253a37263726532403153203120321063b843b882b6865363726172653265b0b370b250532071203120b3107210)) = box30328_22_gram37_run32 := by decide +kernel

private def box30328_22_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram37_run32.bind (run row30328Orientation.signs 32 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a253))).map Grid.toRows)
private def box30328_22_gram37_run64 : Option (Grid 12) := box30328_22_gram37_run64Rows.map Grid.ofRows
private theorem box30328_22_gram37_run64_eq : (box30328_22_gram37_run32.bind (run row30328Orientation.signs 32 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a253)) = box30328_22_gram37_run64 := by decide +kernel

private theorem box30328_22_gram37_run : box30328_22_gram36_left.bind (run row30328Orientation.signs 96 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a2538053a37280528732653263b882b68653a2538253a37263726532403153203120321063b843b882b6865363726172653265b0b370b250532071203120b3107210321086baa853a37263726072b07131505320712031207210321053b731b7a8b5b3a07120312072b5a372a072b0523270b210721072b5b052b2714251a0512150) = box30328_22_gram37_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a2538053a37280528732653263b882b68653a2538253a37263726532403153203120321063b843b882b6865363726172653265b0b370b250532071203120b3107210321086baa853a37263726072b07131505320712031207210321053b731b7a8b5b3a07120312072b5a372a072b0523270b210721072b5b052b2714251a0512150 box30328_22_gram37_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a2538053a37280528732653263b882b68653a2538253a37263726532403153203120321063b843b882b6865363726172653265b0b370b250532071203120b3107210 box30328_22_gram37_run32_eq (box30328_22_gram37_run64_eq))

def box30328_22_gram37 : Tree 12 := .close 96 0x764374a243a2a432643243616341423164a963b8428343a243828672a3728732a632a4324271748063b882767483a2538672a37280528732827687658653a2538053a37280528732653263b882b68653a2538253a37263726532403153203120321063b843b882b6865363726172653265b0b370b250532071203120b3107210321086baa853a37263726072b07131505320712031207210321053b731b7a8b5b3a07120312072b5a372a072b0523270b210721072b5b052b2714251a0512150
private theorem box30328_22_gram37_checked : box30328_22_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram37_run (by decide +kernel)

private def box30328_22_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram36_right.bind (run row30328Orientation.signs 21 0x43b8b3a0a372321031b7a8b5b3a0a372a0726072b071327071203120721072b5b052b271a05132702150))).map Grid.toRows)
private def box30328_22_gram38_run0 : Option (Grid 12) := box30328_22_gram38_run0Rows.map Grid.ofRows
private theorem box30328_22_gram38_run0_eq : (box30328_22_gram36_right.bind (run row30328Orientation.signs 21 0x43b8b3a0a372321031b7a8b5b3a0a372a0726072b071327071203120721072b5b052b271a05132702150)) = box30328_22_gram38_run0 := by decide +kernel

private theorem box30328_22_gram38_run : box30328_22_gram36_right.bind (run row30328Orientation.signs 21 0x43b8b3a0a372321031b7a8b5b3a0a372a0726072b071327071203120721072b5b052b271a05132702150) = box30328_22_gram38_run0 :=
  box30328_22_gram38_run0_eq

private def box30328_22_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram38_run0 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram38_left : Option (Grid 12) := box30328_22_gram38_leftRows.map Grid.ofRows
private theorem box30328_22_gram38_left_eq : splitChild? row30328Orientation.signs box30328_22_gram38_run0 0 0 0 7 (82539853424829) false = box30328_22_gram38_left := by decide +kernel

private def box30328_22_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram38_run0 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram38_right : Option (Grid 12) := box30328_22_gram38_rightRows.map Grid.ofRows
private theorem box30328_22_gram38_right_eq : splitChild? row30328Orientation.signs box30328_22_gram38_run0 0 0 0 7 (82539853424829) true = box30328_22_gram38_right := by decide +kernel

private def box30328_22_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram38_left.bind (run row30328Orientation.signs 32 0x6431431064a963b840b6b486a46386534382a3726532427164314231741064a963b843b882b686536372a432427142314031a6b065b0ba705320b4107410b2104210321043b853b7a672a3726172a0726072b0714031b3703270317071207210))).map Grid.toRows)
private def box30328_22_gram39_run0 : Option (Grid 12) := box30328_22_gram39_run0Rows.map Grid.ofRows
private theorem box30328_22_gram39_run0_eq : (box30328_22_gram38_left.bind (run row30328Orientation.signs 32 0x6431431064a963b840b6b486a46386534382a3726532427164314231741064a963b843b882b686536372a432427142314031a6b065b0ba705320b4107410b2104210321043b853b7a672a3726172a0726072b0714031b3703270317071207210)) = box30328_22_gram39_run0 := by decide +kernel

private def box30328_22_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram39_run0.bind (run row30328Orientation.signs 16 0x6431431064a963b840b6b486a46386534382a3726532427164314231741064a9))).map Grid.toRows)
private def box30328_22_gram39_run32 : Option (Grid 12) := box30328_22_gram39_run32Rows.map Grid.ofRows
private theorem box30328_22_gram39_run32_eq : (box30328_22_gram39_run0.bind (run row30328Orientation.signs 16 0x6431431064a963b840b6b486a46386534382a3726532427164314231741064a9)) = box30328_22_gram39_run32 := by decide +kernel

private theorem box30328_22_gram39_run : box30328_22_gram38_left.bind (run row30328Orientation.signs 48 0x6431431064a963b840b6b486a46386534382a3726532427164314231741064a963b843b882b686536372a432427142314031a6b065b0ba705320b4107410b2104210321043b853b7a672a3726172a0726072b0714031b3703270317071207210) = box30328_22_gram39_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x6431431064a963b840b6b486a46386534382a3726532427164314231741064a963b843b882b686536372a432427142314031a6b065b0ba705320b4107410b2104210321043b853b7a672a3726172a0726072b0714031b3703270317071207210 box30328_22_gram39_run0_eq (box30328_22_gram39_run32_eq)

def box30328_22_gram39 : Tree 12 := .close 48 0x6431431064a963b840b6b486a46386534382a3726532427164314231741064a963b843b882b686536372a432427142314031a6b065b0ba705320b4107410b2104210321043b853b7a672a3726172a0726072b0714031b3703270317071207210
private theorem box30328_22_gram39_checked : box30328_22_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram39_run (by decide +kernel)

private def box30328_22_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram38_right.bind (run row30328Orientation.signs 14 0x65b0a85365a2a253a37253204210321043b853b7b0734031b3703170))).map Grid.toRows)
private def box30328_22_gram40_run0 : Option (Grid 12) := box30328_22_gram40_run0Rows.map Grid.ofRows
private theorem box30328_22_gram40_run0_eq : (box30328_22_gram38_right.bind (run row30328Orientation.signs 14 0x65b0a85365a2a253a37253204210321043b853b7b0734031b3703170)) = box30328_22_gram40_run0 := by decide +kernel

private theorem box30328_22_gram40_run : box30328_22_gram38_right.bind (run row30328Orientation.signs 14 0x65b0a85365a2a253a37253204210321043b853b7b0734031b3703170) = box30328_22_gram40_run0 :=
  box30328_22_gram40_run0_eq

private def box30328_22_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram40_run0 0 0 5 7 (-197591226135900) false).map Grid.toRows)
private def box30328_22_gram40_left : Option (Grid 12) := box30328_22_gram40_leftRows.map Grid.ofRows
private theorem box30328_22_gram40_left_eq : splitChild? row30328Orientation.signs box30328_22_gram40_run0 0 0 5 7 (-197591226135900) false = box30328_22_gram40_left := by decide +kernel

private def box30328_22_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram40_run0 0 0 5 7 (-197591226135900) true).map Grid.toRows)
private def box30328_22_gram40_right : Option (Grid 12) := box30328_22_gram40_rightRows.map Grid.ofRows
private theorem box30328_22_gram40_right_eq : splitChild? row30328Orientation.signs box30328_22_gram40_run0 0 0 5 7 (-197591226135900) true = box30328_22_gram40_right := by decide +kernel

private def box30328_22_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram40_left.bind (run row30328Orientation.signs 32 0x643242b1b471b46174614361634164314231746064a942b6b486b286638586538253a4825382438263726172a832a6327632853265324271643164a963b8658782767483a853a2538672a3728732a632a43242717410321063b882b68653a2538253a372637261724231403131707120721086ba53b772b571a5ba7582738753))).map Grid.toRows)
private def box30328_22_gram41_run0 : Option (Grid 12) := box30328_22_gram41_run0Rows.map Grid.ofRows
private theorem box30328_22_gram41_run0_eq : (box30328_22_gram40_left.bind (run row30328Orientation.signs 32 0x643242b1b471b46174614361634164314231746064a942b6b486b286638586538253a4825382438263726172a832a6327632853265324271643164a963b8658782767483a853a2538672a3728732a632a43242717410321063b882b68653a2538253a372637261724231403131707120721086ba53b772b571a5ba7582738753)) = box30328_22_gram41_run0 := by decide +kernel

private def box30328_22_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram41_run0.bind (run row30328Orientation.signs 32 0x643242b1b471b46174614361634164314231746064a942b6b486b286638586538253a4825382438263726172a832a6327632853265324271643164a963b86587))).map Grid.toRows)
private def box30328_22_gram41_run32 : Option (Grid 12) := box30328_22_gram41_run32Rows.map Grid.ofRows
private theorem box30328_22_gram41_run32_eq : (box30328_22_gram41_run0.bind (run row30328Orientation.signs 32 0x643242b1b471b46174614361634164314231746064a942b6b486b286638586538253a4825382438263726172a832a6327632853265324271643164a963b86587)) = box30328_22_gram41_run32 := by decide +kernel

private theorem box30328_22_gram41_run : box30328_22_gram40_left.bind (run row30328Orientation.signs 64 0x643242b1b471b46174614361634164314231746064a942b6b486b286638586538253a4825382438263726172a832a6327632853265324271643164a963b8658782767483a853a2538672a3728732a632a43242717410321063b882b68653a2538253a372637261724231403131707120721086ba53b772b571a5ba7582738753) = box30328_22_gram41_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x643242b1b471b46174614361634164314231746064a942b6b486b286638586538253a4825382438263726172a832a6327632853265324271643164a963b8658782767483a853a2538672a3728732a632a43242717410321063b882b68653a2538253a372637261724231403131707120721086ba53b772b571a5ba7582738753 box30328_22_gram41_run0_eq (box30328_22_gram41_run32_eq)

def box30328_22_gram41 : Tree 12 := .close 64 0x643242b1b471b46174614361634164314231746064a942b6b486b286638586538253a4825382438263726172a832a6327632853265324271643164a963b8658782767483a853a2538672a3728732a632a43242717410321063b882b68653a2538253a372637261724231403131707120721086ba53b772b571a5ba7582738753
private theorem box30328_22_gram41_checked : box30328_22_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram40_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram41_run (by decide +kernel)

private def box30328_22_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram40_right.bind (run row30328Orientation.signs 16 0x65838563536263526532321063b865838653657263723170721053b772b571a5))).map Grid.toRows)
private def box30328_22_gram42_run0 : Option (Grid 12) := box30328_22_gram42_run0Rows.map Grid.ofRows
private theorem box30328_22_gram42_run0_eq : (box30328_22_gram40_right.bind (run row30328Orientation.signs 16 0x65838563536263526532321063b865838653657263723170721053b772b571a5)) = box30328_22_gram42_run0 := by decide +kernel

private theorem box30328_22_gram42_run : box30328_22_gram40_right.bind (run row30328Orientation.signs 16 0x65838563536263526532321063b865838653657263723170721053b772b571a5) = box30328_22_gram42_run0 :=
  box30328_22_gram42_run0_eq

def box30328_22_gram42 : Tree 12 := .close 16 0x65838563536263526532321063b865838653657263723170721053b772b571a5
private theorem box30328_22_gram42_checked : box30328_22_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram40_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram42_run (by decide +kernel)

def box30328_22_gram40 : Tree 12 := .split 14 0x65b0a85365a2a253a37253204210321043b853b7b0734031b3703170 5 7 (-197591226135900) box30328_22_gram41 box30328_22_gram42
private theorem box30328_22_gram40_checked : box30328_22_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram38_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram40_run box30328_22_gram40_left_eq box30328_22_gram40_right_eq box30328_22_gram41_checked box30328_22_gram42_checked

def box30328_22_gram38 : Tree 12 := .split 21 0x43b8b3a0a372321031b7a8b5b3a0a372a0726072b071327071203120721072b5b052b271a05132702150 0 7 (82539853424829) box30328_22_gram39 box30328_22_gram40
private theorem box30328_22_gram38_checked : box30328_22_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram36_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram38_run box30328_22_gram38_left_eq box30328_22_gram38_right_eq box30328_22_gram39_checked box30328_22_gram40_checked

def box30328_22_gram36 : Tree 12 := .split 56 0xb073b3a0a37072b5b073a072b05274b1b271b3a0a3707120721072b571a5b052b271a051a1207120721072b571a5b073a072b271b3a0a120712072b5b073a072b052b271721072b571a5a120a072b271a3707210b3a771a5a051a370a120a072721071a5a051712072b5a1b5b2a5ba75 0 5 (105357406632722) box30328_22_gram37 box30328_22_gram38
private theorem box30328_22_gram36_checked : box30328_22_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram35_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram36_run box30328_22_gram36_left_eq box30328_22_gram36_right_eq box30328_22_gram37_checked box30328_22_gram38_checked

private def box30328_22_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram35_right.bind (run row30328Orientation.signs 16 0x70b5b075b052b271b0717210b0a771a5a172a0517120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_22_gram43_run0 : Option (Grid 12) := box30328_22_gram43_run0Rows.map Grid.ofRows
private theorem box30328_22_gram43_run0_eq : (box30328_22_gram35_right.bind (run row30328Orientation.signs 16 0x70b5b075b052b271b0717210b0a771a5a172a0517120721072b5b2a571a5ba75)) = box30328_22_gram43_run0 := by decide +kernel

private theorem box30328_22_gram43_run : box30328_22_gram35_right.bind (run row30328Orientation.signs 16 0x70b5b075b052b271b0717210b0a771a5a172a0517120721072b5b2a571a5ba75) = box30328_22_gram43_run0 :=
  box30328_22_gram43_run0_eq

def box30328_22_gram43 : Tree 12 := .close 16 0x70b5b075b052b271b0717210b0a771a5a172a0517120721072b5b2a571a5ba75
private theorem box30328_22_gram43_checked : box30328_22_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram35_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram43_run (by decide +kernel)

def box30328_22_gram35 : Tree 12 := .split 0 0x0 5 7 (-187146056203559) box30328_22_gram36 box30328_22_gram43
theorem box30328_22_gram35_checked : box30328_22_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram34_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram35_run box30328_22_gram35_left_eq box30328_22_gram35_right_eq box30328_22_gram36_checked box30328_22_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
