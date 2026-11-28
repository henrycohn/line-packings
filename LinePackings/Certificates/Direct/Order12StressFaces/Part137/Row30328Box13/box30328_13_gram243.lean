module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_13_gram243_run : box30328_13_gram242_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram242_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram242_left

private def box30328_13_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram242_left 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram243_left : Option (Grid 12) := box30328_13_gram243_leftRows.map Grid.ofRows
private theorem box30328_13_gram243_left_eq : splitChild? row30328Orientation.signs box30328_13_gram242_left 0 0 0 7 (90268420643304) false = box30328_13_gram243_left := by decide +kernel

private def box30328_13_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram242_left 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram243_right : Option (Grid 12) := box30328_13_gram243_rightRows.map Grid.ofRows
private theorem box30328_13_gram243_right_eq : splitChild? row30328Orientation.signs box30328_13_gram242_left 0 0 0 7 (90268420643304) true = box30328_13_gram243_right := by decide +kernel

private theorem box30328_13_gram244_run : box30328_13_gram243_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram243_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram243_left

private def box30328_13_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram243_left 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram244_left : Option (Grid 12) := box30328_13_gram244_leftRows.map Grid.ofRows
private theorem box30328_13_gram244_left_eq : splitChild? row30328Orientation.signs box30328_13_gram243_left 0 0 5 7 (-140561289538332) false = box30328_13_gram244_left := by decide +kernel

private def box30328_13_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram243_left 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram244_right : Option (Grid 12) := box30328_13_gram244_rightRows.map Grid.ofRows
private theorem box30328_13_gram244_right_eq : splitChild? row30328Orientation.signs box30328_13_gram243_left 0 0 5 7 (-140561289538332) true = box30328_13_gram244_right := by decide +kernel

private def box30328_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram244_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_13_gram245_run0 : Option (Grid 12) := box30328_13_gram245_run0Rows.map Grid.ofRows
private theorem box30328_13_gram245_run0_eq : (box30328_13_gram244_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_13_gram245_run0 := by decide +kernel

private theorem box30328_13_gram245_run : box30328_13_gram244_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_13_gram245_run0 :=
  box30328_13_gram245_run0_eq

private def box30328_13_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram245_run0 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram245_left : Option (Grid 12) := box30328_13_gram245_leftRows.map Grid.ofRows
private theorem box30328_13_gram245_left_eq : splitChild? row30328Orientation.signs box30328_13_gram245_run0 0 0 0 5 (171542280333921) false = box30328_13_gram245_left := by decide +kernel

private def box30328_13_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram245_run0 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram245_right : Option (Grid 12) := box30328_13_gram245_rightRows.map Grid.ofRows
private theorem box30328_13_gram245_right_eq : splitChild? row30328Orientation.signs box30328_13_gram245_run0 0 0 0 5 (171542280333921) true = box30328_13_gram245_right := by decide +kernel

private def box30328_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram245_left.bind (run row30328Orientation.signs 32 0x873232a087608630763063b860b882b680b6a2b5807386536572a3726372a0726072b052b271a05172a032a0b310531063b8a2b5b1a586758765b3a26572a372a1723172a072b271b071a051a1b03270b170652071207210a0b772b571a5a1726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150))).map Grid.toRows)
private def box30328_13_gram246_run0 : Option (Grid 12) := box30328_13_gram246_run0Rows.map Grid.ofRows
private theorem box30328_13_gram246_run0_eq : (box30328_13_gram245_left.bind (run row30328Orientation.signs 32 0x873232a087608630763063b860b882b680b6a2b5807386536572a3726372a0726072b052b271a05172a032a0b310531063b8a2b5b1a586758765b3a26572a372a1723172a072b271b071a051a1b03270b170652071207210a0b772b571a5a1726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150)) = box30328_13_gram246_run0 := by decide +kernel

private def box30328_13_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram246_run0.bind (run row30328Orientation.signs 32 0x873232a087608630763063b860b882b680b6a2b5807386536572a3726372a0726072b052b271a05172a032a0b310531063b8a2b5b1a586758765b3a26572a372a172))).map Grid.toRows)
private def box30328_13_gram246_run32 : Option (Grid 12) := box30328_13_gram246_run32Rows.map Grid.ofRows
private theorem box30328_13_gram246_run32_eq : (box30328_13_gram246_run0.bind (run row30328Orientation.signs 32 0x873232a087608630763063b860b882b680b6a2b5807386536572a3726372a0726072b052b271a05172a032a0b310531063b8a2b5b1a586758765b3a26572a372a172)) = box30328_13_gram246_run32 := by decide +kernel

private def box30328_13_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram246_run32.bind (run row30328Orientation.signs 1 0x8732))).map Grid.toRows)
private def box30328_13_gram246_run64 : Option (Grid 12) := box30328_13_gram246_run64Rows.map Grid.ofRows
private theorem box30328_13_gram246_run64_eq : (box30328_13_gram246_run32.bind (run row30328Orientation.signs 1 0x8732)) = box30328_13_gram246_run64 := by decide +kernel

private theorem box30328_13_gram246_run : box30328_13_gram245_left.bind (run row30328Orientation.signs 65 0x873232a087608630763063b860b882b680b6a2b5807386536572a3726372a0726072b052b271a05172a032a0b310531063b8a2b5b1a586758765b3a26572a372a1723172a072b271b071a051a1b03270b170652071207210a0b772b571a5a1726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150) = box30328_13_gram246_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x873232a087608630763063b860b882b680b6a2b5807386536572a3726372a0726072b052b271a05172a032a0b310531063b8a2b5b1a586758765b3a26572a372a1723172a072b271b071a051a1b03270b170652071207210a0b772b571a5a1726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150 box30328_13_gram246_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x873232a087608630763063b860b882b680b6a2b5807386536572a3726372a0726072b052b271a05172a032a0b310531063b8a2b5b1a586758765b3a26572a372a172 box30328_13_gram246_run32_eq (box30328_13_gram246_run64_eq))

def box30328_13_gram246 : Tree 12 := .close 65 0x873232a087608630763063b860b882b680b6a2b5807386536572a3726372a0726072b052b271a05172a032a0b310531063b8a2b5b1a586758765b3a26572a372a1723172a072b271b071a051a1b03270b170652071207210a0b772b571a5a1726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150
private theorem box30328_13_gram246_checked : box30328_13_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram246_run (by decide +kernel)

private def box30328_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram245_right.bind (run row30328Orientation.signs 32 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5867587658073a8536572a372a072b052b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a072b052b271b071a051a1b071b072a03270a2b572b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_13_gram247_run0 : Option (Grid 12) := box30328_13_gram247_run0Rows.map Grid.ofRows
private theorem box30328_13_gram247_run0_eq : (box30328_13_gram245_right.bind (run row30328Orientation.signs 32 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5867587658073a8536572a372a072b052b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a072b052b271b071a051a1b071b072a03270a2b572b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150)) = box30328_13_gram247_run0 := by decide +kernel

private def box30328_13_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram247_run0.bind (run row30328Orientation.signs 32 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5867587658073a8536572a372a072b052b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a072b052b271b071a051a1b0))).map Grid.toRows)
private def box30328_13_gram247_run32 : Option (Grid 12) := box30328_13_gram247_run32Rows.map Grid.ofRows
private theorem box30328_13_gram247_run32_eq : (box30328_13_gram247_run0.bind (run row30328Orientation.signs 32 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5867587658073a8536572a372a072b052b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a072b052b271b071a051a1b0)) = box30328_13_gram247_run32 := by decide +kernel

private def box30328_13_gram247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram247_run32.bind (run row30328Orientation.signs 27 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5))).map Grid.toRows)
private def box30328_13_gram247_run64 : Option (Grid 12) := box30328_13_gram247_run64Rows.map Grid.ofRows
private theorem box30328_13_gram247_run64_eq : (box30328_13_gram247_run32.bind (run row30328Orientation.signs 27 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5)) = box30328_13_gram247_run64 := by decide +kernel

private theorem box30328_13_gram247_run : box30328_13_gram245_right.bind (run row30328Orientation.signs 91 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5867587658073a8536572a372a072b052b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a072b052b271b071a051a1b071b072a03270a2b572b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150) = box30328_13_gram247_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5867587658073a8536572a372a072b052b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a072b052b271b071a051a1b071b072a03270a2b572b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150 box30328_13_gram247_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5867587658073a8536572a372a072b052b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a072b052b271b071a051a1b0 box30328_13_gram247_run32_eq (box30328_13_gram247_run64_eq))

def box30328_13_gram247 : Tree 12 := .close 91 0x86535382637276328532653232a063b882b6a2b586738253a3726372a072a051a1b0b2a082a072a032a0b370b310531063b882b6a2b5867587658073a8536572a372a072b052b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a072b052b271b071a051a1b071b072a03270a2b572b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150
private theorem box30328_13_gram247_checked : box30328_13_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram245_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram247_run (by decide +kernel)

def box30328_13_gram245 : Tree 12 := .split 2 0xa1b5ba75 0 5 (171542280333921) box30328_13_gram246 box30328_13_gram247
private theorem box30328_13_gram245_checked : box30328_13_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram245_run box30328_13_gram245_left_eq box30328_13_gram245_right_eq box30328_13_gram246_checked box30328_13_gram247_checked

private def box30328_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram244_right.bind (run row30328Orientation.signs 5 0x72a0a0b5807387b5ba75))).map Grid.toRows)
private def box30328_13_gram248_run0 : Option (Grid 12) := box30328_13_gram248_run0Rows.map Grid.ofRows
private theorem box30328_13_gram248_run0_eq : (box30328_13_gram244_right.bind (run row30328Orientation.signs 5 0x72a0a0b5807387b5ba75)) = box30328_13_gram248_run0 := by decide +kernel

private theorem box30328_13_gram248_run : box30328_13_gram244_right.bind (run row30328Orientation.signs 5 0x72a0a0b5807387b5ba75) = box30328_13_gram248_run0 :=
  box30328_13_gram248_run0_eq

private def box30328_13_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram248_run0 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram248_left : Option (Grid 12) := box30328_13_gram248_leftRows.map Grid.ofRows
private theorem box30328_13_gram248_left_eq : splitChild? row30328Orientation.signs box30328_13_gram248_run0 0 0 0 5 (171542280333921) false = box30328_13_gram248_left := by decide +kernel

private def box30328_13_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram248_run0 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram248_right : Option (Grid 12) := box30328_13_gram248_rightRows.map Grid.ofRows
private theorem box30328_13_gram248_right_eq : splitChild? row30328Orientation.signs box30328_13_gram248_run0 0 0 0 5 (171542280333921) true = box30328_13_gram248_right := by decide +kernel

private def box30328_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram248_left.bind (run row30328Orientation.signs 13 0x7150712072b571a5a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_13_gram249_run0 : Option (Grid 12) := box30328_13_gram249_run0Rows.map Grid.ofRows
private theorem box30328_13_gram249_run0_eq : (box30328_13_gram248_left.bind (run row30328Orientation.signs 13 0x7150712072b571a5a172b2717120721072b571a5a152b2512150)) = box30328_13_gram249_run0 := by decide +kernel

private theorem box30328_13_gram249_run : box30328_13_gram248_left.bind (run row30328Orientation.signs 13 0x7150712072b571a5a172b2717120721072b571a5a152b2512150) = box30328_13_gram249_run0 :=
  box30328_13_gram249_run0_eq

def box30328_13_gram249 : Tree 12 := .close 13 0x7150712072b571a5a172b2717120721072b571a5a152b2512150
private theorem box30328_13_gram249_checked : box30328_13_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram249_run (by decide +kernel)

private def box30328_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram248_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a032a08730a8b782b680b692a68675876597a2a6726572a372a0726072b052a0513270721092a6a2b572b571a5b275a175a672a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_13_gram250_run0 : Option (Grid 12) := box30328_13_gram250_run0Rows.map Grid.ofRows
private theorem box30328_13_gram250_run0_eq : (box30328_13_gram248_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a032a08730a8b782b680b692a68675876597a2a6726572a372a0726072b052a0513270721092a6a2b572b571a5b275a175a672a172b2717120721072b571a5a152b2512150)) = box30328_13_gram250_run0 := by decide +kernel

private def box30328_13_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram250_run0.bind (run row30328Orientation.signs 10 0x9184987291728172873271b082a072a032a08730))).map Grid.toRows)
private def box30328_13_gram250_run32 : Option (Grid 12) := box30328_13_gram250_run32Rows.map Grid.ofRows
private theorem box30328_13_gram250_run32_eq : (box30328_13_gram250_run0.bind (run row30328Orientation.signs 10 0x9184987291728172873271b082a072a032a08730)) = box30328_13_gram250_run32 := by decide +kernel

private theorem box30328_13_gram250_run : box30328_13_gram248_right.bind (run row30328Orientation.signs 42 0x9184987291728172873271b082a072a032a08730a8b782b680b692a68675876597a2a6726572a372a0726072b052a0513270721092a6a2b572b571a5b275a175a672a172b2717120721072b571a5a152b2512150) = box30328_13_gram250_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x9184987291728172873271b082a072a032a08730a8b782b680b692a68675876597a2a6726572a372a0726072b052a0513270721092a6a2b572b571a5b275a175a672a172b2717120721072b571a5a152b2512150 box30328_13_gram250_run0_eq (box30328_13_gram250_run32_eq)

def box30328_13_gram250 : Tree 12 := .close 42 0x9184987291728172873271b082a072a032a08730a8b782b680b692a68675876597a2a6726572a372a0726072b052a0513270721092a6a2b572b571a5b275a175a672a172b2717120721072b571a5a152b2512150
private theorem box30328_13_gram250_checked : box30328_13_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram250_run (by decide +kernel)

def box30328_13_gram248 : Tree 12 := .split 5 0x72a0a0b5807387b5ba75 0 5 (171542280333921) box30328_13_gram249 box30328_13_gram250
private theorem box30328_13_gram248_checked : box30328_13_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram248_run box30328_13_gram248_left_eq box30328_13_gram248_right_eq box30328_13_gram249_checked box30328_13_gram250_checked

def box30328_13_gram244 : Tree 12 := .split 0 0x0 5 7 (-140561289538332) box30328_13_gram245 box30328_13_gram248
private theorem box30328_13_gram244_checked : box30328_13_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram243_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram244_run box30328_13_gram244_left_eq box30328_13_gram244_right_eq box30328_13_gram245_checked box30328_13_gram248_checked

private def box30328_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram243_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_13_gram251_run0 : Option (Grid 12) := box30328_13_gram251_run0Rows.map Grid.ofRows
private theorem box30328_13_gram251_run0_eq : (box30328_13_gram243_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_13_gram251_run0 := by decide +kernel

private theorem box30328_13_gram251_run : box30328_13_gram243_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_13_gram251_run0 :=
  box30328_13_gram251_run0_eq

private def box30328_13_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram251_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram251_left : Option (Grid 12) := box30328_13_gram251_leftRows.map Grid.ofRows
private theorem box30328_13_gram251_left_eq : splitChild? row30328Orientation.signs box30328_13_gram251_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram251_left := by decide +kernel

private def box30328_13_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram251_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram251_right : Option (Grid 12) := box30328_13_gram251_rightRows.map Grid.ofRows
private theorem box30328_13_gram251_right_eq : splitChild? row30328Orientation.signs box30328_13_gram251_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram251_right := by decide +kernel

private def box30328_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram251_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram252_run0 : Option (Grid 12) := box30328_13_gram252_run0Rows.map Grid.ofRows
private theorem box30328_13_gram252_run0_eq : (box30328_13_gram251_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_13_gram252_run0 := by decide +kernel

private theorem box30328_13_gram252_run : box30328_13_gram251_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_13_gram252_run0 :=
  box30328_13_gram252_run0_eq

private def box30328_13_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram252_run0 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram252_left : Option (Grid 12) := box30328_13_gram252_leftRows.map Grid.ofRows
private theorem box30328_13_gram252_left_eq : splitChild? row30328Orientation.signs box30328_13_gram252_run0 0 0 0 5 (171542280333921) false = box30328_13_gram252_left := by decide +kernel

private def box30328_13_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram252_run0 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram252_right : Option (Grid 12) := box30328_13_gram252_rightRows.map Grid.ofRows
private theorem box30328_13_gram252_right_eq : splitChild? row30328Orientation.signs box30328_13_gram252_run0 0 0 0 5 (171542280333921) true = box30328_13_gram252_right := by decide +kernel

private def box30328_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram252_left.bind (run row30328Orientation.signs 32 0x52808250852082b68073867287628052873272a0873082b6a0b58673b0528052a051a1b0b2a063b882b6b0a58253a051a1b0b3a086706370a0b5827380738753a3726072b05272a05310321031703172a051a1b071b0b2a032a0a37272a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_13_gram253_run0 : Option (Grid 12) := box30328_13_gram253_run0Rows.map Grid.ofRows
private theorem box30328_13_gram253_run0_eq : (box30328_13_gram252_left.bind (run row30328Orientation.signs 32 0x52808250852082b68073867287628052873272a0873082b6a0b58673b0528052a051a1b0b2a063b882b6b0a58253a051a1b0b3a086706370a0b5827380738753a3726072b05272a05310321031703172a051a1b071b0b2a032a0a37272a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150)) = box30328_13_gram253_run0 := by decide +kernel

private def box30328_13_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram253_run0.bind (run row30328Orientation.signs 31 0x52808250852082b68073867287628052873272a0873082b6a0b58673b0528052a051a1b0b2a063b882b6b0a58253a051a1b0b3a086706370a0b582738073))).map Grid.toRows)
private def box30328_13_gram253_run32 : Option (Grid 12) := box30328_13_gram253_run32Rows.map Grid.ofRows
private theorem box30328_13_gram253_run32_eq : (box30328_13_gram253_run0.bind (run row30328Orientation.signs 31 0x52808250852082b68073867287628052873272a0873082b6a0b58673b0528052a051a1b0b2a063b882b6b0a58253a051a1b0b3a086706370a0b582738073)) = box30328_13_gram253_run32 := by decide +kernel

private theorem box30328_13_gram253_run : box30328_13_gram252_left.bind (run row30328Orientation.signs 63 0x52808250852082b68073867287628052873272a0873082b6a0b58673b0528052a051a1b0b2a063b882b6b0a58253a051a1b0b3a086706370a0b5827380738753a3726072b05272a05310321031703172a051a1b071b0b2a032a0a37272a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150) = box30328_13_gram253_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x52808250852082b68073867287628052873272a0873082b6a0b58673b0528052a051a1b0b2a063b882b6b0a58253a051a1b0b3a086706370a0b5827380738753a3726072b05272a05310321031703172a051a1b071b0b2a032a0a37272a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150 box30328_13_gram253_run0_eq (box30328_13_gram253_run32_eq)

def box30328_13_gram253 : Tree 12 := .close 63 0x52808250852082b68073867287628052873272a0873082b6a0b58673b0528052a051a1b0b2a063b882b6b0a58253a051a1b0b3a086706370a0b5827380738753a3726072b05272a05310321031703172a051a1b071b0b2a032a0a37272a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150
private theorem box30328_13_gram253_checked : box30328_13_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram253_run (by decide +kernel)

private def box30328_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram252_right.bind (run row30328Orientation.signs 24 0xa0b5b0a58073b052a05187b0a1b0b2a0b0528230b2a072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_13_gram254_run0 : Option (Grid 12) := box30328_13_gram254_run0Rows.map Grid.ofRows
private theorem box30328_13_gram254_run0_eq : (box30328_13_gram252_right.bind (run row30328Orientation.signs 24 0xa0b5b0a58073b052a05187b0a1b0b2a0b0528230b2a072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150)) = box30328_13_gram254_run0 := by decide +kernel

private theorem box30328_13_gram254_run : box30328_13_gram252_right.bind (run row30328Orientation.signs 24 0xa0b5b0a58073b052a05187b0a1b0b2a0b0528230b2a072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150) = box30328_13_gram254_run0 :=
  box30328_13_gram254_run0_eq

private def box30328_13_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram254_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram254_left : Option (Grid 12) := box30328_13_gram254_leftRows.map Grid.ofRows
private theorem box30328_13_gram254_left_eq : splitChild? row30328Orientation.signs box30328_13_gram254_run0 0 0 0 7 (101878972027678) false = box30328_13_gram254_left := by decide +kernel

private def box30328_13_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram254_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram254_right : Option (Grid 12) := box30328_13_gram254_rightRows.map Grid.ofRows
private theorem box30328_13_gram254_right_eq : splitChild? row30328Orientation.signs box30328_13_gram254_run0 0 0 0 7 (101878972027678) true = box30328_13_gram254_right := by decide +kernel

private def box30328_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram254_left.bind (run row30328Orientation.signs 32 0x856386535382853265326370652063b882b6b3a58673875382536572607282a072a06370b3105310321063b8b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a8b7a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210))).map Grid.toRows)
private def box30328_13_gram255_run0 : Option (Grid 12) := box30328_13_gram255_run0Rows.map Grid.ofRows
private theorem box30328_13_gram255_run0_eq : (box30328_13_gram254_left.bind (run row30328Orientation.signs 32 0x856386535382853265326370652063b882b6b3a58673875382536572607282a072a06370b3105310321063b8b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a8b7a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210)) = box30328_13_gram255_run0 := by decide +kernel

private def box30328_13_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram255_run0.bind (run row30328Orientation.signs 23 0x856386535382853265326370652063b882b6b3a58673875382536572607282a072a06370b3105310321063b8b1a5))).map Grid.toRows)
private def box30328_13_gram255_run32 : Option (Grid 12) := box30328_13_gram255_run32Rows.map Grid.ofRows
private theorem box30328_13_gram255_run32_eq : (box30328_13_gram255_run0.bind (run row30328Orientation.signs 23 0x856386535382853265326370652063b882b6b3a58673875382536572607282a072a06370b3105310321063b8b1a5)) = box30328_13_gram255_run32 := by decide +kernel

private theorem box30328_13_gram255_run : box30328_13_gram254_left.bind (run row30328Orientation.signs 55 0x856386535382853265326370652063b882b6b3a58673875382536572607282a072a06370b3105310321063b8b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a8b7a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210) = box30328_13_gram255_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x856386535382853265326370652063b882b6b3a58673875382536572607282a072a06370b3105310321063b8b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a8b7a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210 box30328_13_gram255_run0_eq (box30328_13_gram255_run32_eq)

def box30328_13_gram255 : Tree 12 := .close 55 0x856386535382853265326370652063b882b6b3a58673875382536572607282a072a06370b3105310321063b8b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a8b7a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210
private theorem box30328_13_gram255_checked : box30328_13_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram254_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram255_run (by decide +kernel)

private def box30328_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram254_right.bind (run row30328Orientation.signs 32 0x8563538285326370652063b860b882b6b3a58673807387538253b0528052b2a0b3105310321063b882b6a2b5b1a58253b052b2a082a08670637031707130b310a8b7a0738073a8533172607287b0a1b0537032707250))).map Grid.toRows)
private def box30328_13_gram256_run0 : Option (Grid 12) := box30328_13_gram256_run0Rows.map Grid.ofRows
private theorem box30328_13_gram256_run0_eq : (box30328_13_gram254_right.bind (run row30328Orientation.signs 32 0x8563538285326370652063b860b882b6b3a58673807387538253b0528052b2a0b3105310321063b882b6a2b5b1a58253b052b2a082a08670637031707130b310a8b7a0738073a8533172607287b0a1b0537032707250)) = box30328_13_gram256_run0 := by decide +kernel

private def box30328_13_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram256_run0.bind (run row30328Orientation.signs 11 0x8563538285326370652063b860b882b6b3a586738073))).map Grid.toRows)
private def box30328_13_gram256_run32 : Option (Grid 12) := box30328_13_gram256_run32Rows.map Grid.ofRows
private theorem box30328_13_gram256_run32_eq : (box30328_13_gram256_run0.bind (run row30328Orientation.signs 11 0x8563538285326370652063b860b882b6b3a586738073)) = box30328_13_gram256_run32 := by decide +kernel

private theorem box30328_13_gram256_run : box30328_13_gram254_right.bind (run row30328Orientation.signs 43 0x8563538285326370652063b860b882b6b3a58673807387538253b0528052b2a0b3105310321063b882b6a2b5b1a58253b052b2a082a08670637031707130b310a8b7a0738073a8533172607287b0a1b0537032707250) = box30328_13_gram256_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8563538285326370652063b860b882b6b3a58673807387538253b0528052b2a0b3105310321063b882b6a2b5b1a58253b052b2a082a08670637031707130b310a8b7a0738073a8533172607287b0a1b0537032707250 box30328_13_gram256_run0_eq (box30328_13_gram256_run32_eq)

def box30328_13_gram256 : Tree 12 := .close 43 0x8563538285326370652063b860b882b6b3a58673807387538253b0528052b2a0b3105310321063b882b6a2b5b1a58253b052b2a082a08670637031707130b310a8b7a0738073a8533172607287b0a1b0537032707250
private theorem box30328_13_gram256_checked : box30328_13_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram256_run (by decide +kernel)

def box30328_13_gram254 : Tree 12 := .split 24 0xa0b5b0a58073b052a05187b0a1b0b2a0b0528230b2a072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150 0 7 (101878972027678) box30328_13_gram255 box30328_13_gram256
private theorem box30328_13_gram254_checked : box30328_13_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram254_run box30328_13_gram254_left_eq box30328_13_gram254_right_eq box30328_13_gram255_checked box30328_13_gram256_checked

def box30328_13_gram252 : Tree 12 := .split 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (171542280333921) box30328_13_gram253 box30328_13_gram254
private theorem box30328_13_gram252_checked : box30328_13_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram251_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram252_run box30328_13_gram252_left_eq box30328_13_gram252_right_eq box30328_13_gram253_checked box30328_13_gram254_checked

private def box30328_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram251_right.bind (run row30328Orientation.signs 5 0x807365b7b3a787b5ba75))).map Grid.toRows)
private def box30328_13_gram257_run0 : Option (Grid 12) := box30328_13_gram257_run0Rows.map Grid.ofRows
private theorem box30328_13_gram257_run0_eq : (box30328_13_gram251_right.bind (run row30328Orientation.signs 5 0x807365b7b3a787b5ba75)) = box30328_13_gram257_run0 := by decide +kernel

private theorem box30328_13_gram257_run : box30328_13_gram251_right.bind (run row30328Orientation.signs 5 0x807365b7b3a787b5ba75) = box30328_13_gram257_run0 :=
  box30328_13_gram257_run0_eq

private def box30328_13_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram257_run0 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram257_left : Option (Grid 12) := box30328_13_gram257_leftRows.map Grid.ofRows
private theorem box30328_13_gram257_left_eq : splitChild? row30328Orientation.signs box30328_13_gram257_run0 0 0 0 5 (171542280333921) false = box30328_13_gram257_left := by decide +kernel

private def box30328_13_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram257_run0 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram257_right : Option (Grid 12) := box30328_13_gram257_rightRows.map Grid.ofRows
private theorem box30328_13_gram257_right_eq : splitChild? row30328Orientation.signs box30328_13_gram257_run0 0 0 0 5 (171542280333921) true = box30328_13_gram257_right := by decide +kernel

private def box30328_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram257_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_13_gram258_run0 : Option (Grid 12) := box30328_13_gram258_run0Rows.map Grid.ofRows
private theorem box30328_13_gram258_run0_eq : (box30328_13_gram257_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150)) = box30328_13_gram258_run0 := by decide +kernel

private theorem box30328_13_gram258_run : box30328_13_gram257_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150) = box30328_13_gram258_run0 :=
  box30328_13_gram258_run0_eq

private def box30328_13_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram258_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram258_left : Option (Grid 12) := box30328_13_gram258_leftRows.map Grid.ofRows
private theorem box30328_13_gram258_left_eq : splitChild? row30328Orientation.signs box30328_13_gram258_run0 0 0 0 7 (101878972027678) false = box30328_13_gram258_left := by decide +kernel

private def box30328_13_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram258_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram258_right : Option (Grid 12) := box30328_13_gram258_rightRows.map Grid.ofRows
private theorem box30328_13_gram258_right_eq : splitChild? row30328Orientation.signs box30328_13_gram258_run0 0 0 0 7 (101878972027678) true = box30328_13_gram258_right := by decide +kernel

private def box30328_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram258_left.bind (run row30328Orientation.signs 32 0x8653538285728732653282a072a032a06370531063b8a8b782b6a2b58675b27587656572a372a0726072a051327031707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b071327071207210b0a772b571a56372a172b27172a032707120))).map Grid.toRows)
private def box30328_13_gram259_run0 : Option (Grid 12) := box30328_13_gram259_run0Rows.map Grid.ofRows
private theorem box30328_13_gram259_run0_eq : (box30328_13_gram258_left.bind (run row30328Orientation.signs 32 0x8653538285728732653282a072a032a06370531063b8a8b782b6a2b58675b27587656572a372a0726072a051327031707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b071327071207210b0a772b571a56372a172b27172a032707120)) = box30328_13_gram259_run0 := by decide +kernel

private def box30328_13_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram259_run0.bind (run row30328Orientation.signs 18 0x8653538285728732653282a072a032a06370531063b8a8b782b6a2b58675b27587656572))).map Grid.toRows)
private def box30328_13_gram259_run32 : Option (Grid 12) := box30328_13_gram259_run32Rows.map Grid.ofRows
private theorem box30328_13_gram259_run32_eq : (box30328_13_gram259_run0.bind (run row30328Orientation.signs 18 0x8653538285728732653282a072a032a06370531063b8a8b782b6a2b58675b27587656572)) = box30328_13_gram259_run32 := by decide +kernel

private theorem box30328_13_gram259_run : box30328_13_gram258_left.bind (run row30328Orientation.signs 50 0x8653538285728732653282a072a032a06370531063b8a8b782b6a2b58675b27587656572a372a0726072a051327031707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b071327071207210b0a772b571a56372a172b27172a032707120) = box30328_13_gram259_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x8653538285728732653282a072a032a06370531063b8a8b782b6a2b58675b27587656572a372a0726072a051327031707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b071327071207210b0a772b571a56372a172b27172a032707120 box30328_13_gram259_run0_eq (box30328_13_gram259_run32_eq)

def box30328_13_gram259 : Tree 12 := .close 50 0x8653538285728732653282a072a032a06370531063b8a8b782b6a2b58675b27587656572a372a0726072a051327031707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b071327071207210b0a772b571a56372a172b27172a032707120
private theorem box30328_13_gram259_checked : box30328_13_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram259_run (by decide +kernel)

private def box30328_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram258_right.bind (run row30328Orientation.signs 32 0x765353826532825082305310321063b882b680b68673807363703170b31063b8b1a571a58675a17587656572a17231726072b052b271b3a072a0327071306520a0b7a2b572b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230))).map Grid.toRows)
private def box30328_13_gram260_run0 : Option (Grid 12) := box30328_13_gram260_run0Rows.map Grid.ofRows
private theorem box30328_13_gram260_run0_eq : (box30328_13_gram258_right.bind (run row30328Orientation.signs 32 0x765353826532825082305310321063b882b680b68673807363703170b31063b8b1a571a58675a17587656572a17231726072b052b271b3a072a0327071306520a0b7a2b572b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230)) = box30328_13_gram260_run0 := by decide +kernel

private def box30328_13_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram260_run0.bind (run row30328Orientation.signs 28 0x765353826532825082305310321063b882b680b68673807363703170b31063b8b1a571a58675a17587656572a17231726072b052b271b3a0))).map Grid.toRows)
private def box30328_13_gram260_run32 : Option (Grid 12) := box30328_13_gram260_run32Rows.map Grid.ofRows
private theorem box30328_13_gram260_run32_eq : (box30328_13_gram260_run0.bind (run row30328Orientation.signs 28 0x765353826532825082305310321063b882b680b68673807363703170b31063b8b1a571a58675a17587656572a17231726072b052b271b3a0)) = box30328_13_gram260_run32 := by decide +kernel

private theorem box30328_13_gram260_run : box30328_13_gram258_right.bind (run row30328Orientation.signs 60 0x765353826532825082305310321063b882b680b68673807363703170b31063b8b1a571a58675a17587656572a17231726072b052b271b3a072a0327071306520a0b7a2b572b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230) = box30328_13_gram260_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x765353826532825082305310321063b882b680b68673807363703170b31063b8b1a571a58675a17587656572a17231726072b052b271b3a072a0327071306520a0b7a2b572b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230 box30328_13_gram260_run0_eq (box30328_13_gram260_run32_eq)

def box30328_13_gram260 : Tree 12 := .close 60 0x765353826532825082305310321063b882b680b68673807363703170b31063b8b1a571a58675a17587656572a17231726072b052b271b3a072a0327071306520a0b7a2b572b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230
private theorem box30328_13_gram260_checked : box30328_13_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram258_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram260_run (by decide +kernel)

def box30328_13_gram258 : Tree 12 := .split 8 0x72a072b5a0b571a5a152b052b2512150 0 7 (101878972027678) box30328_13_gram259 box30328_13_gram260
private theorem box30328_13_gram258_checked : box30328_13_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram257_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram258_run box30328_13_gram258_left_eq box30328_13_gram258_right_eq box30328_13_gram259_checked box30328_13_gram260_checked

private def box30328_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram257_right.bind (run row30328Orientation.signs 30 0x72b5a0b571a56072b052a1b0b2a072a0a0b5b0a5b052b2a072b5a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a572a072b5a0b5b052b2512150))).map Grid.toRows)
private def box30328_13_gram261_run0 : Option (Grid 12) := box30328_13_gram261_run0Rows.map Grid.ofRows
private theorem box30328_13_gram261_run0_eq : (box30328_13_gram257_right.bind (run row30328Orientation.signs 30 0x72b5a0b571a56072b052a1b0b2a072a0a0b5b0a5b052b2a072b5a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a572a072b5a0b5b052b2512150)) = box30328_13_gram261_run0 := by decide +kernel

private theorem box30328_13_gram261_run : box30328_13_gram257_right.bind (run row30328Orientation.signs 30 0x72b5a0b571a56072b052a1b0b2a072a0a0b5b0a5b052b2a072b5a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a572a072b5a0b5b052b2512150) = box30328_13_gram261_run0 :=
  box30328_13_gram261_run0_eq

private def box30328_13_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram261_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram261_left : Option (Grid 12) := box30328_13_gram261_leftRows.map Grid.ofRows
private theorem box30328_13_gram261_left_eq : splitChild? row30328Orientation.signs box30328_13_gram261_run0 0 0 0 7 (101878972027678) false = box30328_13_gram261_left := by decide +kernel

private def box30328_13_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram261_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram261_right : Option (Grid 12) := box30328_13_gram261_rightRows.map Grid.ofRows
private theorem box30328_13_gram261_right_eq : splitChild? row30328Orientation.signs box30328_13_gram261_run0 0 0 0 7 (101878972027678) true = box30328_13_gram261_right := by decide +kernel

private def box30328_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram261_left.bind (run row30328Orientation.signs 32 0x763063b886536532b3706370b3105310321063b8867565726072b052b271b071317065207120b310721072b5b1a571a5a1723172b052b27172a0327071207210))).map Grid.toRows)
private def box30328_13_gram262_run0 : Option (Grid 12) := box30328_13_gram262_run0Rows.map Grid.ofRows
private theorem box30328_13_gram262_run0_eq : (box30328_13_gram261_left.bind (run row30328Orientation.signs 32 0x763063b886536532b3706370b3105310321063b8867565726072b052b271b071317065207120b310721072b5b1a571a5a1723172b052b27172a0327071207210)) = box30328_13_gram262_run0 := by decide +kernel

private theorem box30328_13_gram262_run : box30328_13_gram261_left.bind (run row30328Orientation.signs 32 0x763063b886536532b3706370b3105310321063b8867565726072b052b271b071317065207120b310721072b5b1a571a5a1723172b052b27172a0327071207210) = box30328_13_gram262_run0 :=
  box30328_13_gram262_run0_eq

def box30328_13_gram262 : Tree 12 := .close 32 0x763063b886536532b3706370b3105310321063b8867565726072b052b271b071317065207120b310721072b5b1a571a5a1723172b052b27172a0327071207210
private theorem box30328_13_gram262_checked : box30328_13_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram262_run (by decide +kernel)

private def box30328_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram261_right.bind (run row30328Orientation.signs 32 0x532032105386327672b56385b265658386536532637031705310321063b871a586736072a1b072a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a0637032706520))).map Grid.toRows)
private def box30328_13_gram263_run0 : Option (Grid 12) := box30328_13_gram263_run0Rows.map Grid.ofRows
private theorem box30328_13_gram263_run0_eq : (box30328_13_gram261_right.bind (run row30328Orientation.signs 32 0x532032105386327672b56385b265658386536532637031705310321063b871a586736072a1b072a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a0637032706520)) = box30328_13_gram263_run0 := by decide +kernel

private def box30328_13_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram263_run0.bind (run row30328Orientation.signs 29 0x532032105386327672b56385b265658386536532637031705310321063b871a586736072a1b072a0637031707130b31063b8b376a2b572b5a0b5))).map Grid.toRows)
private def box30328_13_gram263_run32 : Option (Grid 12) := box30328_13_gram263_run32Rows.map Grid.ofRows
private theorem box30328_13_gram263_run32_eq : (box30328_13_gram263_run0.bind (run row30328Orientation.signs 29 0x532032105386327672b56385b265658386536532637031705310321063b871a586736072a1b072a0637031707130b31063b8b376a2b572b5a0b5)) = box30328_13_gram263_run32 := by decide +kernel

private theorem box30328_13_gram263_run : box30328_13_gram261_right.bind (run row30328Orientation.signs 61 0x532032105386327672b56385b265658386536532637031705310321063b871a586736072a1b072a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a0637032706520) = box30328_13_gram263_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x532032105386327672b56385b265658386536532637031705310321063b871a586736072a1b072a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a0637032706520 box30328_13_gram263_run0_eq (box30328_13_gram263_run32_eq)

def box30328_13_gram263 : Tree 12 := .close 61 0x532032105386327672b56385b265658386536532637031705310321063b871a586736072a1b072a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a0637032706520
private theorem box30328_13_gram263_checked : box30328_13_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram261_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram263_run (by decide +kernel)

def box30328_13_gram261 : Tree 12 := .split 30 0x72b5a0b571a56072b052a1b0b2a072a0a0b5b0a5b052b2a072b5a0b5b0a5b052b2a0a0b56372b052b2a03270a0b5b0a572a072b5a0b5b052b2512150 0 7 (101878972027678) box30328_13_gram262 box30328_13_gram263
private theorem box30328_13_gram261_checked : box30328_13_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram257_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram261_run box30328_13_gram261_left_eq box30328_13_gram261_right_eq box30328_13_gram262_checked box30328_13_gram263_checked

def box30328_13_gram257 : Tree 12 := .split 5 0x807365b7b3a787b5ba75 0 5 (171542280333921) box30328_13_gram258 box30328_13_gram261
private theorem box30328_13_gram257_checked : box30328_13_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram251_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram257_run box30328_13_gram257_left_eq box30328_13_gram257_right_eq box30328_13_gram258_checked box30328_13_gram261_checked

def box30328_13_gram251 : Tree 12 := .split 1 0xa073 5 7 (-140561289538332) box30328_13_gram252 box30328_13_gram257
private theorem box30328_13_gram251_checked : box30328_13_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram243_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram251_run box30328_13_gram251_left_eq box30328_13_gram251_right_eq box30328_13_gram252_checked box30328_13_gram257_checked

def box30328_13_gram243 : Tree 12 := .split 0 0x0 0 7 (90268420643304) box30328_13_gram244 box30328_13_gram251
theorem box30328_13_gram243_checked : box30328_13_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram242_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram243_run box30328_13_gram243_left_eq box30328_13_gram243_right_eq box30328_13_gram244_checked box30328_13_gram251_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
