module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_17_gram249_run : box30328_17_gram248_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram248_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram248_left

private def box30328_17_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram248_left 0 0 0 5 (184070452786755) false).map Grid.toRows)
private def box30328_17_gram249_left : Option (Grid 12) := box30328_17_gram249_leftRows.map Grid.ofRows
private theorem box30328_17_gram249_left_eq : splitChild? row30328Orientation.signs box30328_17_gram248_left 0 0 0 5 (184070452786755) false = box30328_17_gram249_left := by decide +kernel

private def box30328_17_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram248_left 0 0 0 5 (184070452786755) true).map Grid.toRows)
private def box30328_17_gram249_right : Option (Grid 12) := box30328_17_gram249_rightRows.map Grid.ofRows
private theorem box30328_17_gram249_right_eq : splitChild? row30328Orientation.signs box30328_17_gram248_left 0 0 0 5 (184070452786755) true = box30328_17_gram249_right := by decide +kernel

private def box30328_17_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram249_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_17_gram250_run0 : Option (Grid 12) := box30328_17_gram250_run0Rows.map Grid.ofRows
private theorem box30328_17_gram250_run0_eq : (box30328_17_gram249_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_17_gram250_run0 := by decide +kernel

private theorem box30328_17_gram250_run : box30328_17_gram249_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_17_gram250_run0 :=
  box30328_17_gram250_run0_eq

private def box30328_17_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram250_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram250_left : Option (Grid 12) := box30328_17_gram250_leftRows.map Grid.ofRows
private theorem box30328_17_gram250_left_eq : splitChild? row30328Orientation.signs box30328_17_gram250_run0 0 0 0 7 (91901038730146) false = box30328_17_gram250_left := by decide +kernel

private def box30328_17_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram250_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram250_right : Option (Grid 12) := box30328_17_gram250_rightRows.map Grid.ofRows
private theorem box30328_17_gram250_right_eq : splitChild? row30328Orientation.signs box30328_17_gram250_run0 0 0 0 7 (91901038730146) true = box30328_17_gram250_right := by decide +kernel

private theorem box30328_17_gram251_run : box30328_17_gram250_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram250_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram250_left

private def box30328_17_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram250_left 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram251_left : Option (Grid 12) := box30328_17_gram251_leftRows.map Grid.ofRows
private theorem box30328_17_gram251_left_eq : splitChild? row30328Orientation.signs box30328_17_gram250_left 0 0 5 7 (-185622415560506) false = box30328_17_gram251_left := by decide +kernel

private def box30328_17_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram250_left 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram251_right : Option (Grid 12) := box30328_17_gram251_rightRows.map Grid.ofRows
private theorem box30328_17_gram251_right_eq : splitChild? row30328Orientation.signs box30328_17_gram250_left 0 0 5 7 (-185622415560506) true = box30328_17_gram251_right := by decide +kernel

private def box30328_17_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram251_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram252_run0 : Option (Grid 12) := box30328_17_gram252_run0Rows.map Grid.ofRows
private theorem box30328_17_gram252_run0_eq : (box30328_17_gram251_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram252_run0 := by decide +kernel

private theorem box30328_17_gram252_run : box30328_17_gram251_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram252_run0 :=
  box30328_17_gram252_run0_eq

def box30328_17_gram252 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram252_checked : box30328_17_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram252_run (by decide +kernel)

private def box30328_17_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram251_right.bind (run row30328Orientation.signs 23 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram253_run0 : Option (Grid 12) := box30328_17_gram253_run0Rows.map Grid.ofRows
private theorem box30328_17_gram253_run0_eq : (box30328_17_gram251_right.bind (run row30328Orientation.signs 23 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_17_gram253_run0 := by decide +kernel

private theorem box30328_17_gram253_run : box30328_17_gram251_right.bind (run row30328Orientation.signs 23 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_17_gram253_run0 :=
  box30328_17_gram253_run0_eq

private def box30328_17_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram253_run0 0 0 0 5 (172549276029679) false).map Grid.toRows)
private def box30328_17_gram253_left : Option (Grid 12) := box30328_17_gram253_leftRows.map Grid.ofRows
private theorem box30328_17_gram253_left_eq : splitChild? row30328Orientation.signs box30328_17_gram253_run0 0 0 0 5 (172549276029679) false = box30328_17_gram253_left := by decide +kernel

private def box30328_17_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram253_run0 0 0 0 5 (172549276029679) true).map Grid.toRows)
private def box30328_17_gram253_right : Option (Grid 12) := box30328_17_gram253_rightRows.map Grid.ofRows
private theorem box30328_17_gram253_right_eq : splitChild? row30328Orientation.signs box30328_17_gram253_run0 0 0 0 5 (172549276029679) true = box30328_17_gram253_right := by decide +kernel

private def box30328_17_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram253_left.bind (run row30328Orientation.signs 32 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8a8b782b6a0b5b0a586738073a8538753a372a17232a0531063b8a3726072b05286b1b271b3a072a032a063703170a372617231726072b052b271a05171b072a032a0a372a172b052b271a051ba2171b072a032a0a0b5b0a5a372a172b052b271a051a1b071b072a03270b052a051a1b0b2a072a0a0b5b0a5b052a05140512150))).map Grid.toRows)
private def box30328_17_gram254_run0 : Option (Grid 12) := box30328_17_gram254_run0Rows.map Grid.ofRows
private theorem box30328_17_gram254_run0_eq : (box30328_17_gram253_left.bind (run row30328Orientation.signs 32 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8a8b782b6a0b5b0a586738073a8538753a372a17232a0531063b8a3726072b05286b1b271b3a072a032a063703170a372617231726072b052b271a05171b072a032a0a372a172b052b271a051ba2171b072a032a0a0b5b0a5a372a172b052b271a051a1b071b072a03270b052a051a1b0b2a072a0a0b5b0a5b052a05140512150)) = box30328_17_gram254_run0 := by decide +kernel

private def box30328_17_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram254_run0.bind (run row30328Orientation.signs 32 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8a8b782b6a0b5b0a586738073a8538753a372a17232a0531063b8a3726072b05286b1b271b3a072a032a063703170a372617231726072b052b271a05171b072a0))).map Grid.toRows)
private def box30328_17_gram254_run32 : Option (Grid 12) := box30328_17_gram254_run32Rows.map Grid.ofRows
private theorem box30328_17_gram254_run32_eq : (box30328_17_gram254_run0.bind (run row30328Orientation.signs 32 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8a8b782b6a0b5b0a586738073a8538753a372a17232a0531063b8a3726072b05286b1b271b3a072a032a063703170a372617231726072b052b271a05171b072a0)) = box30328_17_gram254_run32 := by decide +kernel

private def box30328_17_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram254_run32.bind (run row30328Orientation.signs 32 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8))).map Grid.toRows)
private def box30328_17_gram254_run64 : Option (Grid 12) := box30328_17_gram254_run64Rows.map Grid.ofRows
private theorem box30328_17_gram254_run64_eq : (box30328_17_gram254_run32.bind (run row30328Orientation.signs 32 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8)) = box30328_17_gram254_run64 := by decide +kernel

private def box30328_17_gram254_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram254_run64.bind (run row30328Orientation.signs 32 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271))).map Grid.toRows)
private def box30328_17_gram254_run96 : Option (Grid 12) := box30328_17_gram254_run96Rows.map Grid.ofRows
private theorem box30328_17_gram254_run96_eq : (box30328_17_gram254_run64.bind (run row30328Orientation.signs 32 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271)) = box30328_17_gram254_run96 := by decide +kernel

private def box30328_17_gram254_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram254_run96.bind (run row30328Orientation.signs 20 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a870))).map Grid.toRows)
private def box30328_17_gram254_run128 : Option (Grid 12) := box30328_17_gram254_run128Rows.map Grid.ofRows
private theorem box30328_17_gram254_run128_eq : (box30328_17_gram254_run96.bind (run row30328Orientation.signs 20 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a870)) = box30328_17_gram254_run128 := by decide +kernel

private theorem box30328_17_gram254_run : box30328_17_gram253_left.bind (run row30328Orientation.signs 148 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8a8b782b6a0b5b0a586738073a8538753a372a17232a0531063b8a3726072b05286b1b271b3a072a032a063703170a372617231726072b052b271a05171b072a032a0a372a172b052b271a051ba2171b072a032a0a0b5b0a5a372a172b052b271a051a1b071b072a03270b052a051a1b0b2a072a0a0b5b0a5b052a05140512150) = box30328_17_gram254_run128 :=
  run_from_eq row30328Orientation.signs 32 116 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8a8b782b6a0b5b0a586738073a8538753a372a17232a0531063b8a3726072b05286b1b271b3a072a032a063703170a372617231726072b052b271a05171b072a032a0a372a172b052b271a051ba2171b072a032a0a0b5b0a5a372a172b052b271a051a1b071b072a03270b052a051a1b0b2a072a0a0b5b0a5b052a05140512150 box30328_17_gram254_run0_eq (run_from_eq row30328Orientation.signs 32 84 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8a8b782b6a0b5b0a586738073a8538753a372a17232a0531063b8a3726072b05286b1b271b3a072a032a063703170a372617231726072b052b271a05171b072a0 box30328_17_gram254_run32_eq (run_from_eq row30328Orientation.signs 32 52 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8 box30328_17_gram254_run64_eq (run_from_eq row30328Orientation.signs 32 20 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271 box30328_17_gram254_run96_eq (box30328_17_gram254_run128_eq))))

private def box30328_17_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram254_run128 0 0 5 7 (-174877220190305) false).map Grid.toRows)
private def box30328_17_gram254_left : Option (Grid 12) := box30328_17_gram254_leftRows.map Grid.ofRows
private theorem box30328_17_gram254_left_eq : splitChild? row30328Orientation.signs box30328_17_gram254_run128 0 0 5 7 (-174877220190305) false = box30328_17_gram254_left := by decide +kernel

private def box30328_17_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram254_run128 0 0 5 7 (-174877220190305) true).map Grid.toRows)
private def box30328_17_gram254_right : Option (Grid 12) := box30328_17_gram254_rightRows.map Grid.ofRows
private theorem box30328_17_gram254_right_eq : splitChild? row30328Orientation.signs box30328_17_gram254_run128 0 0 5 7 (-174877220190305) true = box30328_17_gram254_right := by decide +kernel

private def box30328_17_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram254_left.bind (run row30328Orientation.signs 7 0x6341643143803180317081508520))).map Grid.toRows)
private def box30328_17_gram255_run0 : Option (Grid 12) := box30328_17_gram255_run0Rows.map Grid.ofRows
private theorem box30328_17_gram255_run0_eq : (box30328_17_gram254_left.bind (run row30328Orientation.signs 7 0x6341643143803180317081508520)) = box30328_17_gram255_run0 := by decide +kernel

private theorem box30328_17_gram255_run : box30328_17_gram254_left.bind (run row30328Orientation.signs 7 0x6341643143803180317081508520) = box30328_17_gram255_run0 :=
  box30328_17_gram255_run0_eq

def box30328_17_gram255 : Tree 12 := .close 7 0x6341643143803180317081508520
private theorem box30328_17_gram255_checked : box30328_17_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram254_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram255_run (by decide +kernel)

private def box30328_17_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram254_right.bind (run row30328Orientation.signs 7 0x6341643143803180317081508520))).map Grid.toRows)
private def box30328_17_gram256_run0 : Option (Grid 12) := box30328_17_gram256_run0Rows.map Grid.ofRows
private theorem box30328_17_gram256_run0_eq : (box30328_17_gram254_right.bind (run row30328Orientation.signs 7 0x6341643143803180317081508520)) = box30328_17_gram256_run0 := by decide +kernel

private theorem box30328_17_gram256_run : box30328_17_gram254_right.bind (run row30328Orientation.signs 7 0x6341643143803180317081508520) = box30328_17_gram256_run0 :=
  box30328_17_gram256_run0_eq

def box30328_17_gram256 : Tree 12 := .close 7 0x6341643143803180317081508520
private theorem box30328_17_gram256_checked : box30328_17_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram256_run (by decide +kernel)

def box30328_17_gram254 : Tree 12 := .split 148 0x64a982767685638572856583708380738653825353826172876280528532653272a032a0a480a8706370a8508730658782b663858073607387538653a253825353826572a3728052653272a032a06370873063b882b6a0b582538672a3726072b05280528732b271a051b3a032a082b6865382538672a372a172a6b071b072a032a0652063b882b6a0b5b0a586738253a372b052b271a051ba2171b0b3a082a072a032a0637063b8a8b782b6a0b5b0a586738073a8538753a372a17232a0531063b8a3726072b05286b1b271b3a072a032a063703170a372617231726072b052b271a05171b072a032a0a372a172b052b271a051ba2171b072a032a0a0b5b0a5a372a172b052b271a051a1b071b072a03270b052a051a1b0b2a072a0a0b5b0a5b052a05140512150 5 7 (-174877220190305) box30328_17_gram255 box30328_17_gram256
private theorem box30328_17_gram254_checked : box30328_17_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram253_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram254_run box30328_17_gram254_left_eq box30328_17_gram254_right_eq box30328_17_gram255_checked box30328_17_gram256_checked

private def box30328_17_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram253_right.bind (run row30328Orientation.signs 20 0x6072b052a051ba21a1b0b2a072a0a8b7a0b5b0a5b052a05187b0a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_17_gram257_run0 : Option (Grid 12) := box30328_17_gram257_run0Rows.map Grid.ofRows
private theorem box30328_17_gram257_run0_eq : (box30328_17_gram253_right.bind (run row30328Orientation.signs 20 0x6072b052a051ba21a1b0b2a072a0a8b7a0b5b0a5b052a05187b0a1b0b2a0a0b5b0a5b052a0512150)) = box30328_17_gram257_run0 := by decide +kernel

private theorem box30328_17_gram257_run : box30328_17_gram253_right.bind (run row30328Orientation.signs 20 0x6072b052a051ba21a1b0b2a072a0a8b7a0b5b0a5b052a05187b0a1b0b2a0a0b5b0a5b052a0512150) = box30328_17_gram257_run0 :=
  box30328_17_gram257_run0_eq

private def box30328_17_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram257_run0 0 0 0 7 (80379861973070) false).map Grid.toRows)
private def box30328_17_gram257_left : Option (Grid 12) := box30328_17_gram257_leftRows.map Grid.ofRows
private theorem box30328_17_gram257_left_eq : splitChild? row30328Orientation.signs box30328_17_gram257_run0 0 0 0 7 (80379861973070) false = box30328_17_gram257_left := by decide +kernel

private def box30328_17_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram257_run0 0 0 0 7 (80379861973070) true).map Grid.toRows)
private def box30328_17_gram257_right : Option (Grid 12) := box30328_17_gram257_rightRows.map Grid.ofRows
private theorem box30328_17_gram257_right_eq : splitChild? row30328Orientation.signs box30328_17_gram257_run0 0 0 0 7 (80379861973070) true = box30328_17_gram257_right := by decide +kernel

private def box30328_17_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram257_left.bind (run row30328Orientation.signs 32 0x85638653538265728532653263707630321063b882b6867387538253607272a0b3703170b3105310321063b8a2b5b1a58673b3a2a372a172b071a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753a1723172a0726072b052b271b07171b0b3a072a032a0a37063705370))).map Grid.toRows)
private def box30328_17_gram258_run0 : Option (Grid 12) := box30328_17_gram258_run0Rows.map Grid.ofRows
private theorem box30328_17_gram258_run0_eq : (box30328_17_gram257_left.bind (run row30328Orientation.signs 32 0x85638653538265728532653263707630321063b882b6867387538253607272a0b3703170b3105310321063b8a2b5b1a58673b3a2a372a172b071a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753a1723172a0726072b052b271b07171b0b3a072a032a0a37063705370)) = box30328_17_gram258_run0 := by decide +kernel

private def box30328_17_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram258_run0.bind (run row30328Orientation.signs 30 0x85638653538265728532653263707630321063b882b6867387538253607272a0b3703170b3105310321063b8a2b5b1a58673b3a2a372a172b071a051))).map Grid.toRows)
private def box30328_17_gram258_run32 : Option (Grid 12) := box30328_17_gram258_run32Rows.map Grid.ofRows
private theorem box30328_17_gram258_run32_eq : (box30328_17_gram258_run0.bind (run row30328Orientation.signs 30 0x85638653538265728532653263707630321063b882b6867387538253607272a0b3703170b3105310321063b8a2b5b1a58673b3a2a372a172b071a051)) = box30328_17_gram258_run32 := by decide +kernel

private theorem box30328_17_gram258_run : box30328_17_gram257_left.bind (run row30328Orientation.signs 62 0x85638653538265728532653263707630321063b882b6867387538253607272a0b3703170b3105310321063b8a2b5b1a58673b3a2a372a172b071a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753a1723172a0726072b052b271b07171b0b3a072a032a0a37063705370) = box30328_17_gram258_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x85638653538265728532653263707630321063b882b6867387538253607272a0b3703170b3105310321063b8a2b5b1a58673b3a2a372a172b071a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753a1723172a0726072b052b271b07171b0b3a072a032a0a37063705370 box30328_17_gram258_run0_eq (box30328_17_gram258_run32_eq)

def box30328_17_gram258 : Tree 12 := .close 62 0x85638653538265728532653263707630321063b882b6867387538253607272a0b3703170b3105310321063b8a2b5b1a58673b3a2a372a172b071a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753a1723172a0726072b052b271b07171b0b3a072a032a0a37063705370
private theorem box30328_17_gram258_checked : box30328_17_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram258_run (by decide +kernel)

private def box30328_17_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram257_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram259_run0 : Option (Grid 12) := box30328_17_gram259_run0Rows.map Grid.ofRows
private theorem box30328_17_gram259_run0_eq : (box30328_17_gram257_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram259_run0 := by decide +kernel

private theorem box30328_17_gram259_run : box30328_17_gram257_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram259_run0 :=
  box30328_17_gram259_run0_eq

def box30328_17_gram259 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram259_checked : box30328_17_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram259_run (by decide +kernel)

def box30328_17_gram257 : Tree 12 := .split 20 0x6072b052a051ba21a1b0b2a072a0a8b7a0b5b0a5b052a05187b0a1b0b2a0a0b5b0a5b052a0512150 0 7 (80379861973070) box30328_17_gram258 box30328_17_gram259
private theorem box30328_17_gram257_checked : box30328_17_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram253_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram257_run box30328_17_gram257_left_eq box30328_17_gram257_right_eq box30328_17_gram258_checked box30328_17_gram259_checked

def box30328_17_gram253 : Tree 12 := .split 23 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (172549276029679) box30328_17_gram254 box30328_17_gram257
private theorem box30328_17_gram253_checked : box30328_17_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram251_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram253_run box30328_17_gram253_left_eq box30328_17_gram253_right_eq box30328_17_gram254_checked box30328_17_gram257_checked

def box30328_17_gram251 : Tree 12 := .split 0 0x0 5 7 (-185622415560506) box30328_17_gram252 box30328_17_gram253
private theorem box30328_17_gram251_checked : box30328_17_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram251_run box30328_17_gram251_left_eq box30328_17_gram251_right_eq box30328_17_gram252_checked box30328_17_gram253_checked

private def box30328_17_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram250_right.bind (run row30328Orientation.signs 6 0xa073b052b271725071507230))).map Grid.toRows)
private def box30328_17_gram260_run0 : Option (Grid 12) := box30328_17_gram260_run0Rows.map Grid.ofRows
private theorem box30328_17_gram260_run0_eq : (box30328_17_gram250_right.bind (run row30328Orientation.signs 6 0xa073b052b271725071507230)) = box30328_17_gram260_run0 := by decide +kernel

private theorem box30328_17_gram260_run : box30328_17_gram250_right.bind (run row30328Orientation.signs 6 0xa073b052b271725071507230) = box30328_17_gram260_run0 :=
  box30328_17_gram260_run0_eq

private def box30328_17_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram260_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram260_left : Option (Grid 12) := box30328_17_gram260_leftRows.map Grid.ofRows
private theorem box30328_17_gram260_left_eq : splitChild? row30328Orientation.signs box30328_17_gram260_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram260_left := by decide +kernel

private def box30328_17_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram260_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram260_right : Option (Grid 12) := box30328_17_gram260_rightRows.map Grid.ofRows
private theorem box30328_17_gram260_right_eq : splitChild? row30328Orientation.signs box30328_17_gram260_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram260_right := by decide +kernel

private def box30328_17_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram260_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram261_run0 : Option (Grid 12) := box30328_17_gram261_run0Rows.map Grid.ofRows
private theorem box30328_17_gram261_run0_eq : (box30328_17_gram260_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram261_run0 := by decide +kernel

private theorem box30328_17_gram261_run : box30328_17_gram260_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram261_run0 :=
  box30328_17_gram261_run0_eq

def box30328_17_gram261 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram261_checked : box30328_17_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram260_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram261_run (by decide +kernel)

private def box30328_17_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram260_right.bind (run row30328Orientation.signs 7 0x72b56372b2a03270a0b5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram262_run0 : Option (Grid 12) := box30328_17_gram262_run0Rows.map Grid.ofRows
private theorem box30328_17_gram262_run0_eq : (box30328_17_gram260_right.bind (run row30328Orientation.signs 7 0x72b56372b2a03270a0b5b0a5ba75)) = box30328_17_gram262_run0 := by decide +kernel

private theorem box30328_17_gram262_run : box30328_17_gram260_right.bind (run row30328Orientation.signs 7 0x72b56372b2a03270a0b5b0a5ba75) = box30328_17_gram262_run0 :=
  box30328_17_gram262_run0_eq

private def box30328_17_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram262_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram262_left : Option (Grid 12) := box30328_17_gram262_leftRows.map Grid.ofRows
private theorem box30328_17_gram262_left_eq : splitChild? row30328Orientation.signs box30328_17_gram262_run0 0 0 0 7 (103422215487222) false = box30328_17_gram262_left := by decide +kernel

private def box30328_17_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram262_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram262_right : Option (Grid 12) := box30328_17_gram262_rightRows.map Grid.ofRows
private theorem box30328_17_gram262_right_eq : splitChild? row30328Orientation.signs box30328_17_gram262_run0 0 0 0 7 (103422215487222) true = box30328_17_gram262_right := by decide +kernel

private def box30328_17_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram262_left.bind (run row30328Orientation.signs 29 0x85208276807382535382805286708750873082768052873082b68673805263b882b6825386706370823080738753b3a2a3726072537032707250))).map Grid.toRows)
private def box30328_17_gram263_run0 : Option (Grid 12) := box30328_17_gram263_run0Rows.map Grid.ofRows
private theorem box30328_17_gram263_run0_eq : (box30328_17_gram262_left.bind (run row30328Orientation.signs 29 0x85208276807382535382805286708750873082768052873082b68673805263b882b6825386706370823080738753b3a2a3726072537032707250)) = box30328_17_gram263_run0 := by decide +kernel

private theorem box30328_17_gram263_run : box30328_17_gram262_left.bind (run row30328Orientation.signs 29 0x85208276807382535382805286708750873082768052873082b68673805263b882b6825386706370823080738753b3a2a3726072537032707250) = box30328_17_gram263_run0 :=
  box30328_17_gram263_run0_eq

def box30328_17_gram263 : Tree 12 := .close 29 0x85208276807382535382805286708750873082768052873082b68673805263b882b6825386706370823080738753b3a2a3726072537032707250
private theorem box30328_17_gram263_checked : box30328_17_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram262_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram263_run (by decide +kernel)

private def box30328_17_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram262_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram264_run0 : Option (Grid 12) := box30328_17_gram264_run0Rows.map Grid.ofRows
private theorem box30328_17_gram264_run0_eq : (box30328_17_gram262_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram264_run0 := by decide +kernel

private theorem box30328_17_gram264_run : box30328_17_gram262_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram264_run0 :=
  box30328_17_gram264_run0_eq

def box30328_17_gram264 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram264_checked : box30328_17_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram262_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram264_run (by decide +kernel)

def box30328_17_gram262 : Tree 12 := .split 7 0x72b56372b2a03270a0b5b0a5ba75 0 7 (103422215487222) box30328_17_gram263 box30328_17_gram264
private theorem box30328_17_gram262_checked : box30328_17_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram260_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram262_run box30328_17_gram262_left_eq box30328_17_gram262_right_eq box30328_17_gram263_checked box30328_17_gram264_checked

def box30328_17_gram260 : Tree 12 := .split 6 0xa073b052b271725071507230 5 7 (-185622415560506) box30328_17_gram261 box30328_17_gram262
private theorem box30328_17_gram260_checked : box30328_17_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram250_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram260_run box30328_17_gram260_left_eq box30328_17_gram260_right_eq box30328_17_gram261_checked box30328_17_gram262_checked

def box30328_17_gram250 : Tree 12 := .split 2 0x61202150 0 7 (91901038730146) box30328_17_gram251 box30328_17_gram260
private theorem box30328_17_gram250_checked : box30328_17_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram249_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram250_run box30328_17_gram250_left_eq box30328_17_gram250_right_eq box30328_17_gram251_checked box30328_17_gram260_checked

private def box30328_17_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram249_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram265_run0 : Option (Grid 12) := box30328_17_gram265_run0Rows.map Grid.ofRows
private theorem box30328_17_gram265_run0_eq : (box30328_17_gram249_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram265_run0 := by decide +kernel

private theorem box30328_17_gram265_run : box30328_17_gram249_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram265_run0 :=
  box30328_17_gram265_run0_eq

def box30328_17_gram265 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram265_checked : box30328_17_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram265_run (by decide +kernel)

def box30328_17_gram249 : Tree 12 := .split 0 0x0 0 5 (184070452786755) box30328_17_gram250 box30328_17_gram265
theorem box30328_17_gram249_checked : box30328_17_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram248_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram249_run box30328_17_gram249_left_eq box30328_17_gram249_right_eq box30328_17_gram250_checked box30328_17_gram265_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
