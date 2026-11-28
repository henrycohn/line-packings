module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27662_9_start : Option (Grid 12) := box27662_9_startRows.map Grid.ofRows
private theorem box27662_9_start_eq : (some (angleStart row27662Pattern row27662Cuts (207112806300908, 207482242207841))) = box27662_9_start := by decide +kernel

private def box27662_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_start.bind (run row27662Orientation.signs 9 0xb57697b4b27676b2b276a152a05243909240))).map Grid.toRows)
private def box27662_9_gram0_run0 : Option (Grid 12) := box27662_9_gram0_run0Rows.map Grid.ofRows
private theorem box27662_9_gram0_run0_eq : (box27662_9_start.bind (run row27662Orientation.signs 9 0xb57697b4b27676b2b276a152a05243909240)) = box27662_9_gram0_run0 := by decide +kernel

private theorem box27662_9_gram0_run : box27662_9_start.bind (run row27662Orientation.signs 9 0xb57697b4b27676b2b276a152a05243909240) = box27662_9_gram0_run0 :=
  box27662_9_gram0_run0_eq

private def box27662_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram0_run0 0 0 1 7 (-114872357371954) false).map Grid.toRows)
private def box27662_9_gram0_left : Option (Grid 12) := box27662_9_gram0_leftRows.map Grid.ofRows
private theorem box27662_9_gram0_left_eq : splitChild? row27662Orientation.signs box27662_9_gram0_run0 0 0 1 7 (-114872357371954) false = box27662_9_gram0_left := by decide +kernel

private def box27662_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram0_run0 0 0 1 7 (-114872357371954) true).map Grid.toRows)
private def box27662_9_gram0_right : Option (Grid 12) := box27662_9_gram0_rightRows.map Grid.ofRows
private theorem box27662_9_gram0_right_eq : splitChild? row27662Orientation.signs box27662_9_gram0_run0 0 0 1 7 (-114872357371954) true = box27662_9_gram0_right := by decide +kernel

private def box27662_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram0_left.bind (run row27662Orientation.signs 27 0x321021baa1b832a8b2a6a175b1939173b3a2ba82b271a231a32173212130321032a8b1a821b7a287b18771a5a1759174ba82a7818271))).map Grid.toRows)
private def box27662_9_gram1_run0 : Option (Grid 12) := box27662_9_gram1_run0Rows.map Grid.ofRows
private theorem box27662_9_gram1_run0_eq : (box27662_9_gram0_left.bind (run row27662Orientation.signs 27 0x321021baa1b832a8b2a6a175b1939173b3a2ba82b271a231a32173212130321032a8b1a821b7a287b18771a5a1759174ba82a7818271)) = box27662_9_gram1_run0 := by decide +kernel

private theorem box27662_9_gram1_run : box27662_9_gram0_left.bind (run row27662Orientation.signs 27 0x321021baa1b832a8b2a6a175b1939173b3a2ba82b271a231a32173212130321032a8b1a821b7a287b18771a5a1759174ba82a7818271) = box27662_9_gram1_run0 :=
  box27662_9_gram1_run0_eq

def box27662_9_gram1 : Tree 12 := .close 27 0x321021baa1b832a8b2a6a175b1939173b3a2ba82b271a231a32173212130321032a8b1a821b7a287b18771a5a1759174ba82a7818271
private theorem box27662_9_gram1_checked : box27662_9_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_9_gram1_run (by decide +kernel)

private def box27662_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_9_gram2_run0 : Option (Grid 12) := box27662_9_gram2_run0Rows.map Grid.ofRows
private theorem box27662_9_gram2_run0_eq : (box27662_9_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_9_gram2_run0 := by decide +kernel

private theorem box27662_9_gram2_run : box27662_9_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_9_gram2_run0 :=
  box27662_9_gram2_run0_eq

private def box27662_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram2_run0 0 0 3 7 (117528569079968) false).map Grid.toRows)
private def box27662_9_gram2_left : Option (Grid 12) := box27662_9_gram2_leftRows.map Grid.ofRows
private theorem box27662_9_gram2_left_eq : splitChild? row27662Orientation.signs box27662_9_gram2_run0 0 0 3 7 (117528569079968) false = box27662_9_gram2_left := by decide +kernel

private def box27662_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram2_run0 0 0 3 7 (117528569079968) true).map Grid.toRows)
private def box27662_9_gram2_right : Option (Grid 12) := box27662_9_gram2_rightRows.map Grid.ofRows
private theorem box27662_9_gram2_right_eq : splitChild? row27662Orientation.signs box27662_9_gram2_run0 0 0 3 7 (117528569079968) true = box27662_9_gram2_right := by decide +kernel

private theorem box27662_9_gram3_run : box27662_9_gram2_left.bind (run row27662Orientation.signs 0 0x0) = box27662_9_gram2_left :=
  run_from_zero row27662Orientation.signs 0 box27662_9_gram2_left

private def box27662_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram2_left 0 0 1 7 (-69094882116934) false).map Grid.toRows)
private def box27662_9_gram3_left : Option (Grid 12) := box27662_9_gram3_leftRows.map Grid.ofRows
private theorem box27662_9_gram3_left_eq : splitChild? row27662Orientation.signs box27662_9_gram2_left 0 0 1 7 (-69094882116934) false = box27662_9_gram3_left := by decide +kernel

private def box27662_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram2_left 0 0 1 7 (-69094882116934) true).map Grid.toRows)
private def box27662_9_gram3_right : Option (Grid 12) := box27662_9_gram3_rightRows.map Grid.ofRows
private theorem box27662_9_gram3_right_eq : splitChild? row27662Orientation.signs box27662_9_gram2_left 0 0 1 7 (-69094882116934) true = box27662_9_gram3_right := by decide +kernel

private def box27662_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram3_left.bind (run row27662Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27662_9_gram4_run0 : Option (Grid 12) := box27662_9_gram4_run0Rows.map Grid.ofRows
private theorem box27662_9_gram4_run0_eq : (box27662_9_gram3_left.bind (run row27662Orientation.signs 2 0x54718271)) = box27662_9_gram4_run0 := by decide +kernel

private theorem box27662_9_gram4_run : box27662_9_gram3_left.bind (run row27662Orientation.signs 2 0x54718271) = box27662_9_gram4_run0 :=
  box27662_9_gram4_run0_eq

private def box27662_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram4_run0 0 0 3 7 (72551732516032) false).map Grid.toRows)
private def box27662_9_gram4_left : Option (Grid 12) := box27662_9_gram4_leftRows.map Grid.ofRows
private theorem box27662_9_gram4_left_eq : splitChild? row27662Orientation.signs box27662_9_gram4_run0 0 0 3 7 (72551732516032) false = box27662_9_gram4_left := by decide +kernel

private def box27662_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram4_run0 0 0 3 7 (72551732516032) true).map Grid.toRows)
private def box27662_9_gram4_right : Option (Grid 12) := box27662_9_gram4_rightRows.map Grid.ofRows
private theorem box27662_9_gram4_right_eq : splitChild? row27662Orientation.signs box27662_9_gram4_run0 0 0 3 7 (72551732516032) true = box27662_9_gram4_right := by decide +kernel

private def box27662_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram4_left.bind (run row27662Orientation.signs 22 0x40b9b475b5735473b073703143b9b7a8b5a8b4a8b3a873a885a7b3a7a38773a5a475a783ba73a753b0727031))).map Grid.toRows)
private def box27662_9_gram5_run0 : Option (Grid 12) := box27662_9_gram5_run0Rows.map Grid.ofRows
private theorem box27662_9_gram5_run0_eq : (box27662_9_gram4_left.bind (run row27662Orientation.signs 22 0x40b9b475b5735473b073703143b9b7a8b5a8b4a8b3a873a885a7b3a7a38773a5a475a783ba73a753b0727031)) = box27662_9_gram5_run0 := by decide +kernel

private theorem box27662_9_gram5_run : box27662_9_gram4_left.bind (run row27662Orientation.signs 22 0x40b9b475b5735473b073703143b9b7a8b5a8b4a8b3a873a885a7b3a7a38773a5a475a783ba73a753b0727031) = box27662_9_gram5_run0 :=
  box27662_9_gram5_run0_eq

def box27662_9_gram5 : Tree 12 := .close 22 0x40b9b475b5735473b073703143b9b7a8b5a8b4a8b3a873a885a7b3a7a38773a5a475a783ba73a753b0727031
private theorem box27662_9_gram5_checked : box27662_9_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_9_gram5_run (by decide +kernel)

private def box27662_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram4_right.bind (run row27662Orientation.signs 4 0x32102130b3873271))).map Grid.toRows)
private def box27662_9_gram6_run0 : Option (Grid 12) := box27662_9_gram6_run0Rows.map Grid.ofRows
private theorem box27662_9_gram6_run0_eq : (box27662_9_gram4_right.bind (run row27662Orientation.signs 4 0x32102130b3873271)) = box27662_9_gram6_run0 := by decide +kernel

private theorem box27662_9_gram6_run : box27662_9_gram4_right.bind (run row27662Orientation.signs 4 0x32102130b3873271) = box27662_9_gram6_run0 :=
  box27662_9_gram6_run0_eq

private def box27662_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram6_run0 0 0 1 7 (-91983619744444) false).map Grid.toRows)
private def box27662_9_gram6_left : Option (Grid 12) := box27662_9_gram6_leftRows.map Grid.ofRows
private theorem box27662_9_gram6_left_eq : splitChild? row27662Orientation.signs box27662_9_gram6_run0 0 0 1 7 (-91983619744444) false = box27662_9_gram6_left := by decide +kernel

private def box27662_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram6_run0 0 0 1 7 (-91983619744444) true).map Grid.toRows)
private def box27662_9_gram6_right : Option (Grid 12) := box27662_9_gram6_rightRows.map Grid.ofRows
private theorem box27662_9_gram6_right_eq : splitChild? row27662Orientation.signs box27662_9_gram6_run0 0 0 1 7 (-91983619744444) true = box27662_9_gram6_right := by decide +kernel

private def box27662_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram6_left.bind (run row27662Orientation.signs 32 0xb5a8b1a7a175b574b193a781b3a7b4979173a7539753a1328521732153219840954021303210a28382738073504352714031435021303210502121303210213032102130321021303210b18721735043ba82b072a78154714371827132717031))).map Grid.toRows)
private def box27662_9_gram7_run0 : Option (Grid 12) := box27662_9_gram7_run0Rows.map Grid.ofRows
private theorem box27662_9_gram7_run0_eq : (box27662_9_gram6_left.bind (run row27662Orientation.signs 32 0xb5a8b1a7a175b574b193a781b3a7b4979173a7539753a1328521732153219840954021303210a28382738073504352714031435021303210502121303210213032102130321021303210b18721735043ba82b072a78154714371827132717031)) = box27662_9_gram7_run0 := by decide +kernel

private def box27662_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram7_run0.bind (run row27662Orientation.signs 16 0xb5a8b1a7a175b574b193a781b3a7b4979173a7539753a1328521732153219840))).map Grid.toRows)
private def box27662_9_gram7_run32 : Option (Grid 12) := box27662_9_gram7_run32Rows.map Grid.ofRows
private theorem box27662_9_gram7_run32_eq : (box27662_9_gram7_run0.bind (run row27662Orientation.signs 16 0xb5a8b1a7a175b574b193a781b3a7b4979173a7539753a1328521732153219840)) = box27662_9_gram7_run32 := by decide +kernel

private theorem box27662_9_gram7_run : box27662_9_gram6_left.bind (run row27662Orientation.signs 48 0xb5a8b1a7a175b574b193a781b3a7b4979173a7539753a1328521732153219840954021303210a28382738073504352714031435021303210502121303210213032102130321021303210b18721735043ba82b072a78154714371827132717031) = box27662_9_gram7_run32 :=
  run_from_eq row27662Orientation.signs 32 16 0xb5a8b1a7a175b574b193a781b3a7b4979173a7539753a1328521732153219840954021303210a28382738073504352714031435021303210502121303210213032102130321021303210b18721735043ba82b072a78154714371827132717031 box27662_9_gram7_run0_eq (box27662_9_gram7_run32_eq)

private def box27662_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram7_run32 0 0 3 7 (94295469062723) false).map Grid.toRows)
private def box27662_9_gram7_left : Option (Grid 12) := box27662_9_gram7_leftRows.map Grid.ofRows
private theorem box27662_9_gram7_left_eq : splitChild? row27662Orientation.signs box27662_9_gram7_run32 0 0 3 7 (94295469062723) false = box27662_9_gram7_left := by decide +kernel

private def box27662_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram7_run32 0 0 3 7 (94295469062723) true).map Grid.toRows)
private def box27662_9_gram7_right : Option (Grid 12) := box27662_9_gram7_rightRows.map Grid.ofRows
private theorem box27662_9_gram7_right_eq : splitChild? row27662Orientation.signs box27662_9_gram7_run32 0 0 3 7 (94295469062723) true = box27662_9_gram7_right := by decide +kernel

private def box27662_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram7_left.bind (run row27662Orientation.signs 26 0x30b9b395b095b09495a3b593b073a9535043a971a93043b9a9b8b5a8b4a8b3a7a475a783ba73987395738573a073a7539753a481))).map Grid.toRows)
private def box27662_9_gram8_run0 : Option (Grid 12) := box27662_9_gram8_run0Rows.map Grid.ofRows
private theorem box27662_9_gram8_run0_eq : (box27662_9_gram7_left.bind (run row27662Orientation.signs 26 0x30b9b395b095b09495a3b593b073a9535043a971a93043b9a9b8b5a8b4a8b3a7a475a783ba73987395738573a073a7539753a481)) = box27662_9_gram8_run0 := by decide +kernel

private theorem box27662_9_gram8_run : box27662_9_gram7_left.bind (run row27662Orientation.signs 26 0x30b9b395b095b09495a3b593b073a9535043a971a93043b9a9b8b5a8b4a8b3a7a475a783ba73987395738573a073a7539753a481) = box27662_9_gram8_run0 :=
  box27662_9_gram8_run0_eq

def box27662_9_gram8 : Tree 12 := .close 26 0x30b9b395b095b09495a3b593b073a9535043a971a93043b9a9b8b5a8b4a8b3a7a475a783ba73987395738573a073a7539753a481
private theorem box27662_9_gram8_checked : box27662_9_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_9_gram8_run (by decide +kernel)

private def box27662_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram7_right.bind (run row27662Orientation.signs 13 0x71b9b1a8b197b175b593ba73957391739753813271323271b521))).map Grid.toRows)
private def box27662_9_gram9_run0 : Option (Grid 12) := box27662_9_gram9_run0Rows.map Grid.ofRows
private theorem box27662_9_gram9_run0_eq : (box27662_9_gram7_right.bind (run row27662Orientation.signs 13 0x71b9b1a8b197b175b593ba73957391739753813271323271b521)) = box27662_9_gram9_run0 := by decide +kernel

private theorem box27662_9_gram9_run : box27662_9_gram7_right.bind (run row27662Orientation.signs 13 0x71b9b1a8b197b175b593ba73957391739753813271323271b521) = box27662_9_gram9_run0 :=
  box27662_9_gram9_run0_eq

def box27662_9_gram9 : Tree 12 := .close 13 0x71b9b1a8b197b175b593ba73957391739753813271323271b521
private theorem box27662_9_gram9_checked : box27662_9_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27662_9_gram9_run (by decide +kernel)

def box27662_9_gram7 : Tree 12 := .split 48 0xb5a8b1a7a175b574b193a781b3a7b4979173a7539753a1328521732153219840954021303210a28382738073504352714031435021303210502121303210213032102130321021303210b18721735043ba82b072a78154714371827132717031 3 7 (94295469062723) box27662_9_gram8 box27662_9_gram9
private theorem box27662_9_gram7_checked : box27662_9_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_9_gram7_run box27662_9_gram7_left_eq box27662_9_gram7_right_eq box27662_9_gram8_checked box27662_9_gram9_checked

private def box27662_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram6_right.bind (run row27662Orientation.signs 2 0xb1875471))).map Grid.toRows)
private def box27662_9_gram10_run0 : Option (Grid 12) := box27662_9_gram10_run0Rows.map Grid.ofRows
private theorem box27662_9_gram10_run0_eq : (box27662_9_gram6_right.bind (run row27662Orientation.signs 2 0xb1875471)) = box27662_9_gram10_run0 := by decide +kernel

private theorem box27662_9_gram10_run : box27662_9_gram6_right.bind (run row27662Orientation.signs 2 0xb1875471) = box27662_9_gram10_run0 :=
  box27662_9_gram10_run0_eq

private def box27662_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram10_run0 0 0 3 7 (95040150798000) false).map Grid.toRows)
private def box27662_9_gram10_left : Option (Grid 12) := box27662_9_gram10_leftRows.map Grid.ofRows
private theorem box27662_9_gram10_left_eq : splitChild? row27662Orientation.signs box27662_9_gram10_run0 0 0 3 7 (95040150798000) false = box27662_9_gram10_left := by decide +kernel

private def box27662_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram10_run0 0 0 3 7 (95040150798000) true).map Grid.toRows)
private def box27662_9_gram10_right : Option (Grid 12) := box27662_9_gram10_rightRows.map Grid.ofRows
private theorem box27662_9_gram10_right_eq : splitChild? row27662Orientation.signs box27662_9_gram10_run0 0 0 3 7 (95040150798000) true = box27662_9_gram10_right := by decide +kernel

private def box27662_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram10_left.bind (run row27662Orientation.signs 32 0xb0a4b094a094a084ba93a473a953a75340519541b490a490a940531043b9a9b8a3b8b4a8a475b394b094a08454739143a043904350434051502143902180984043b9b4a8b49780435043ba81a481b08140519741502143b9a1b8b4a8b1a8b193ba739143504343b9b4a8b3a7b1a7a475a175a783b083ba739873827381738073a75353717031))).map Grid.toRows)
private def box27662_9_gram11_run0 : Option (Grid 12) := box27662_9_gram11_run0Rows.map Grid.ofRows
private theorem box27662_9_gram11_run0_eq : (box27662_9_gram10_left.bind (run row27662Orientation.signs 32 0xb0a4b094a094a084ba93a473a953a75340519541b490a490a940531043b9a9b8a3b8b4a8a475b394b094a08454739143a043904350434051502143902180984043b9b4a8b49780435043ba81a481b08140519741502143b9a1b8b4a8b1a8b193ba739143504343b9b4a8b3a7b1a7a475a175a783b083ba739873827381738073a75353717031)) = box27662_9_gram11_run0 := by decide +kernel

private def box27662_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram11_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a094a084ba93a473a953a75340519541b490a490a940531043b9a9b8a3b8b4a8a475b394b094a08454739143a043904350434051502143902180984043b9b4a8b497))).map Grid.toRows)
private def box27662_9_gram11_run32 : Option (Grid 12) := box27662_9_gram11_run32Rows.map Grid.ofRows
private theorem box27662_9_gram11_run32_eq : (box27662_9_gram11_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a094a084ba93a473a953a75340519541b490a490a940531043b9a9b8a3b8b4a8a475b394b094a08454739143a043904350434051502143902180984043b9b4a8b497)) = box27662_9_gram11_run32 := by decide +kernel

private def box27662_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram11_run32.bind (run row27662Orientation.signs 3 0xb0a4b094a094))).map Grid.toRows)
private def box27662_9_gram11_run64 : Option (Grid 12) := box27662_9_gram11_run64Rows.map Grid.ofRows
private theorem box27662_9_gram11_run64_eq : (box27662_9_gram11_run32.bind (run row27662Orientation.signs 3 0xb0a4b094a094)) = box27662_9_gram11_run64 := by decide +kernel

private theorem box27662_9_gram11_run : box27662_9_gram10_left.bind (run row27662Orientation.signs 67 0xb0a4b094a094a084ba93a473a953a75340519541b490a490a940531043b9a9b8a3b8b4a8a475b394b094a08454739143a043904350434051502143902180984043b9b4a8b49780435043ba81a481b08140519741502143b9a1b8b4a8b1a8b193ba739143504343b9b4a8b3a7b1a7a475a175a783b083ba739873827381738073a75353717031) = box27662_9_gram11_run64 :=
  run_from_eq row27662Orientation.signs 32 35 0xb0a4b094a094a084ba93a473a953a75340519541b490a490a940531043b9a9b8a3b8b4a8a475b394b094a08454739143a043904350434051502143902180984043b9b4a8b49780435043ba81a481b08140519741502143b9a1b8b4a8b1a8b193ba739143504343b9b4a8b3a7b1a7a475a175a783b083ba739873827381738073a75353717031 box27662_9_gram11_run0_eq (run_from_eq row27662Orientation.signs 32 3 0xb0a4b094a094a084ba93a473a953a75340519541b490a490a940531043b9a9b8a3b8b4a8a475b394b094a08454739143a043904350434051502143902180984043b9b4a8b497 box27662_9_gram11_run32_eq (box27662_9_gram11_run64_eq))

def box27662_9_gram11 : Tree 12 := .close 67 0xb0a4b094a094a084ba93a473a953a75340519541b490a490a940531043b9a9b8a3b8b4a8a475b394b094a08454739143a043904350434051502143902180984043b9b4a8b49780435043ba81a481b08140519741502143b9a1b8b4a8b1a8b193ba739143504343b9b4a8b3a7b1a7a475a175a783b083ba739873827381738073a75353717031
private theorem box27662_9_gram11_checked : box27662_9_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_9_gram11_run (by decide +kernel)

private def box27662_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram10_right.bind (run row27662Orientation.signs 29 0x703221303210a9b8ba73a75392535321954021303210852150212130321082739840213032102130a175b0839873957391738073a75332717031))).map Grid.toRows)
private def box27662_9_gram12_run0 : Option (Grid 12) := box27662_9_gram12_run0Rows.map Grid.ofRows
private theorem box27662_9_gram12_run0_eq : (box27662_9_gram10_right.bind (run row27662Orientation.signs 29 0x703221303210a9b8ba73a75392535321954021303210852150212130321082739840213032102130a175b0839873957391738073a75332717031)) = box27662_9_gram12_run0 := by decide +kernel

private theorem box27662_9_gram12_run : box27662_9_gram10_right.bind (run row27662Orientation.signs 29 0x703221303210a9b8ba73a75392535321954021303210852150212130321082739840213032102130a175b0839873957391738073a75332717031) = box27662_9_gram12_run0 :=
  box27662_9_gram12_run0_eq

private def box27662_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram12_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27662_9_gram12_left : Option (Grid 12) := box27662_9_gram12_leftRows.map Grid.ofRows
private theorem box27662_9_gram12_left_eq : splitChild? row27662Orientation.signs box27662_9_gram12_run0 0 0 1 7 (-80539250930689) false = box27662_9_gram12_left := by decide +kernel

private def box27662_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram12_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27662_9_gram12_right : Option (Grid 12) := box27662_9_gram12_rightRows.map Grid.ofRows
private theorem box27662_9_gram12_right_eq : splitChild? row27662Orientation.signs box27662_9_gram12_run0 0 0 1 7 (-80539250930689) true = box27662_9_gram12_right := by decide +kernel

private def box27662_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram12_left.bind (run row27662Orientation.signs 25 0x52b9b5a892b7b2a6ba93a953a253b352a971527197419231532195402130b5a8a17591735043a98285715471437182713271))).map Grid.toRows)
private def box27662_9_gram13_run0 : Option (Grid 12) := box27662_9_gram13_run0Rows.map Grid.ofRows
private theorem box27662_9_gram13_run0_eq : (box27662_9_gram12_left.bind (run row27662Orientation.signs 25 0x52b9b5a892b7b2a6ba93a953a253b352a971527197419231532195402130b5a8a17591735043a98285715471437182713271)) = box27662_9_gram13_run0 := by decide +kernel

private theorem box27662_9_gram13_run : box27662_9_gram12_left.bind (run row27662Orientation.signs 25 0x52b9b5a892b7b2a6ba93a953a253b352a971527197419231532195402130b5a8a17591735043a98285715471437182713271) = box27662_9_gram13_run0 :=
  box27662_9_gram13_run0_eq

def box27662_9_gram13 : Tree 12 := .close 25 0x52b9b5a892b7b2a6ba93a953a253b352a971527197419231532195402130b5a8a17591735043a98285715471437182713271
private theorem box27662_9_gram13_checked : box27662_9_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_9_gram13_run (by decide +kernel)

private def box27662_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram12_right.bind (run row27662Orientation.signs 32 0xb13232b1b231b395b394b194b49043b9b4a8a475b175a781b571b071a751b321a1b8b175b194b094b593b352b5a8b4a895a3ba93a953a975a971a9b8a1b8b175b593b352b5809540b5a8b497b094b193ba73b0739753a982b352405198409540b5a8b4a8a475ba73a75392535043b35285714051532143509540b5a8b497817380735043857154714371527197417031))).map Grid.toRows)
private def box27662_9_gram14_run0 : Option (Grid 12) := box27662_9_gram14_run0Rows.map Grid.ofRows
private theorem box27662_9_gram14_run0_eq : (box27662_9_gram12_right.bind (run row27662Orientation.signs 32 0xb13232b1b231b395b394b194b49043b9b4a8a475b175a781b571b071a751b321a1b8b175b194b094b593b352b5a8b4a895a3ba93a953a975a971a9b8a1b8b175b593b352b5809540b5a8b497b094b193ba73b0739753a982b352405198409540b5a8b4a8a475ba73a75392535043b35285714051532143509540b5a8b497817380735043857154714371527197417031)) = box27662_9_gram14_run0 := by decide +kernel

private def box27662_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram14_run0.bind (run row27662Orientation.signs 32 0xb13232b1b231b395b394b194b49043b9b4a8a475b175a781b571b071a751b321a1b8b175b194b094b593b352b5a8b4a895a3ba93a953a975a971a9b8a1b8b175b593b352b5809540b5a8b497b094b193))).map Grid.toRows)
private def box27662_9_gram14_run32 : Option (Grid 12) := box27662_9_gram14_run32Rows.map Grid.ofRows
private theorem box27662_9_gram14_run32_eq : (box27662_9_gram14_run0.bind (run row27662Orientation.signs 32 0xb13232b1b231b395b394b194b49043b9b4a8a475b175a781b571b071a751b321a1b8b175b194b094b593b352b5a8b4a895a3ba93a953a975a971a9b8a1b8b175b593b352b5809540b5a8b497b094b193)) = box27662_9_gram14_run32 := by decide +kernel

private def box27662_9_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram14_run32.bind (run row27662Orientation.signs 8 0xb13232b1b231b395b394b194b49043b9))).map Grid.toRows)
private def box27662_9_gram14_run64 : Option (Grid 12) := box27662_9_gram14_run64Rows.map Grid.ofRows
private theorem box27662_9_gram14_run64_eq : (box27662_9_gram14_run32.bind (run row27662Orientation.signs 8 0xb13232b1b231b395b394b194b49043b9)) = box27662_9_gram14_run64 := by decide +kernel

private theorem box27662_9_gram14_run : box27662_9_gram12_right.bind (run row27662Orientation.signs 72 0xb13232b1b231b395b394b194b49043b9b4a8a475b175a781b571b071a751b321a1b8b175b194b094b593b352b5a8b4a895a3ba93a953a975a971a9b8a1b8b175b593b352b5809540b5a8b497b094b193ba73b0739753a982b352405198409540b5a8b4a8a475ba73a75392535043b35285714051532143509540b5a8b497817380735043857154714371527197417031) = box27662_9_gram14_run64 :=
  run_from_eq row27662Orientation.signs 32 40 0xb13232b1b231b395b394b194b49043b9b4a8a475b175a781b571b071a751b321a1b8b175b194b094b593b352b5a8b4a895a3ba93a953a975a971a9b8a1b8b175b593b352b5809540b5a8b497b094b193ba73b0739753a982b352405198409540b5a8b4a8a475ba73a75392535043b35285714051532143509540b5a8b497817380735043857154714371527197417031 box27662_9_gram14_run0_eq (run_from_eq row27662Orientation.signs 32 8 0xb13232b1b231b395b394b194b49043b9b4a8a475b175a781b571b071a751b321a1b8b175b194b094b593b352b5a8b4a895a3ba93a953a975a971a9b8a1b8b175b593b352b5809540b5a8b497b094b193 box27662_9_gram14_run32_eq (box27662_9_gram14_run64_eq))

def box27662_9_gram14 : Tree 12 := .close 72 0xb13232b1b231b395b394b194b49043b9b4a8a475b175a781b571b071a751b321a1b8b175b194b094b593b352b5a8b4a895a3ba93a953a975a971a9b8a1b8b175b593b352b5809540b5a8b497b094b193ba73b0739753a982b352405198409540b5a8b4a8a475ba73a75392535043b35285714051532143509540b5a8b497817380735043857154714371527197417031
private theorem box27662_9_gram14_checked : box27662_9_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_9_gram14_run (by decide +kernel)

def box27662_9_gram12 : Tree 12 := .split 29 0x703221303210a9b8ba73a75392535321954021303210852150212130321082739840213032102130a175b0839873957391738073a75332717031 1 7 (-80539250930689) box27662_9_gram13 box27662_9_gram14
private theorem box27662_9_gram12_checked : box27662_9_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27662_9_gram12_run box27662_9_gram12_left_eq box27662_9_gram12_right_eq box27662_9_gram13_checked box27662_9_gram14_checked

def box27662_9_gram10 : Tree 12 := .split 2 0xb1875471 3 7 (95040150798000) box27662_9_gram11 box27662_9_gram12
private theorem box27662_9_gram10_checked : box27662_9_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_9_gram10_run box27662_9_gram10_left_eq box27662_9_gram10_right_eq box27662_9_gram11_checked box27662_9_gram12_checked

def box27662_9_gram6 : Tree 12 := .split 4 0x32102130b3873271 1 7 (-91983619744444) box27662_9_gram7 box27662_9_gram10
private theorem box27662_9_gram6_checked : box27662_9_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_9_gram6_run box27662_9_gram6_left_eq box27662_9_gram6_right_eq box27662_9_gram7_checked box27662_9_gram10_checked

def box27662_9_gram4 : Tree 12 := .split 2 0x54718271 3 7 (72551732516032) box27662_9_gram5 box27662_9_gram6
private theorem box27662_9_gram4_checked : box27662_9_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_9_gram4_run box27662_9_gram4_left_eq box27662_9_gram4_right_eq box27662_9_gram5_checked box27662_9_gram6_checked

private def box27662_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram3_right.bind (run row27662Orientation.signs 11 0x54717154547171545471715454717154547171545471))).map Grid.toRows)
private def box27662_9_gram15_run0 : Option (Grid 12) := box27662_9_gram15_run0Rows.map Grid.ofRows
private theorem box27662_9_gram15_run0_eq : (box27662_9_gram3_right.bind (run row27662Orientation.signs 11 0x54717154547171545471715454717154547171545471)) = box27662_9_gram15_run0 := by decide +kernel

private theorem box27662_9_gram15_run : box27662_9_gram3_right.bind (run row27662Orientation.signs 11 0x54717154547171545471715454717154547171545471) = box27662_9_gram15_run0 :=
  box27662_9_gram15_run0_eq

def box27662_9_gram15 : Tree 12 := .close 11 0x54717154547171545471715454717154547171545471
private theorem box27662_9_gram15_checked : box27662_9_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27662_9_gram15_run (by decide +kernel)

def box27662_9_gram3 : Tree 12 := .split 0 0x0 1 7 (-69094882116934) box27662_9_gram4 box27662_9_gram15
private theorem box27662_9_gram3_checked : box27662_9_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_9_gram3_run box27662_9_gram3_left_eq box27662_9_gram3_right_eq box27662_9_gram4_checked box27662_9_gram15_checked

private def box27662_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram2_right.bind (run row27662Orientation.signs 19 0x5021954021303210b5935021954021303210b19350212130b39732755094957354739173a753))).map Grid.toRows)
private def box27662_9_gram16_run0 : Option (Grid 12) := box27662_9_gram16_run0Rows.map Grid.ofRows
private theorem box27662_9_gram16_run0_eq : (box27662_9_gram2_right.bind (run row27662Orientation.signs 19 0x5021954021303210b5935021954021303210b19350212130b39732755094957354739173a753)) = box27662_9_gram16_run0 := by decide +kernel

private theorem box27662_9_gram16_run : box27662_9_gram2_right.bind (run row27662Orientation.signs 19 0x5021954021303210b5935021954021303210b19350212130b39732755094957354739173a753) = box27662_9_gram16_run0 :=
  box27662_9_gram16_run0_eq

private def box27662_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram16_run0 0 0 1 7 (-69094882116934) false).map Grid.toRows)
private def box27662_9_gram16_left : Option (Grid 12) := box27662_9_gram16_leftRows.map Grid.ofRows
private theorem box27662_9_gram16_left_eq : splitChild? row27662Orientation.signs box27662_9_gram16_run0 0 0 1 7 (-69094882116934) false = box27662_9_gram16_left := by decide +kernel

private def box27662_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_9_gram16_run0 0 0 1 7 (-69094882116934) true).map Grid.toRows)
private def box27662_9_gram16_right : Option (Grid 12) := box27662_9_gram16_rightRows.map Grid.ofRows
private theorem box27662_9_gram16_right_eq : splitChild? row27662Orientation.signs box27662_9_gram16_run0 0 0 1 7 (-69094882116934) true = box27662_9_gram16_right := by decide +kernel

private def box27662_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram16_left.bind (run row27662Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27662_9_gram17_run0 : Option (Grid 12) := box27662_9_gram17_run0Rows.map Grid.ofRows
private theorem box27662_9_gram17_run0_eq : (box27662_9_gram16_left.bind (run row27662Orientation.signs 2 0x31203271)) = box27662_9_gram17_run0 := by decide +kernel

private theorem box27662_9_gram17_run : box27662_9_gram16_left.bind (run row27662Orientation.signs 2 0x31203271) = box27662_9_gram17_run0 :=
  box27662_9_gram17_run0_eq

def box27662_9_gram17 : Tree 12 := .close 2 0x31203271
private theorem box27662_9_gram17_checked : box27662_9_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27662_9_gram17_run (by decide +kernel)

private def box27662_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram16_right.bind (run row27662Orientation.signs 32 0xa152a132a27152713271a751a72121303210a1b8b197a2b6b295ba75b175a1759754715492535471b271527132719541213053103210b5a8b597b1979754715491735043ba71857154714371327195418541b197a1759754915471545471))).map Grid.toRows)
private def box27662_9_gram18_run0 : Option (Grid 12) := box27662_9_gram18_run0Rows.map Grid.ofRows
private theorem box27662_9_gram18_run0_eq : (box27662_9_gram16_right.bind (run row27662Orientation.signs 32 0xa152a132a27152713271a751a72121303210a1b8b197a2b6b295ba75b175a1759754715492535471b271527132719541213053103210b5a8b597b1979754715491735043ba71857154714371327195418541b197a1759754915471545471)) = box27662_9_gram18_run0 := by decide +kernel

private def box27662_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_9_gram18_run0.bind (run row27662Orientation.signs 15 0xa152a132a27152713271a751a72121303210a1b8b197a2b6b295ba75b175))).map Grid.toRows)
private def box27662_9_gram18_run32 : Option (Grid 12) := box27662_9_gram18_run32Rows.map Grid.ofRows
private theorem box27662_9_gram18_run32_eq : (box27662_9_gram18_run0.bind (run row27662Orientation.signs 15 0xa152a132a27152713271a751a72121303210a1b8b197a2b6b295ba75b175)) = box27662_9_gram18_run32 := by decide +kernel

private theorem box27662_9_gram18_run : box27662_9_gram16_right.bind (run row27662Orientation.signs 47 0xa152a132a27152713271a751a72121303210a1b8b197a2b6b295ba75b175a1759754715492535471b271527132719541213053103210b5a8b597b1979754715491735043ba71857154714371327195418541b197a1759754915471545471) = box27662_9_gram18_run32 :=
  run_from_eq row27662Orientation.signs 32 15 0xa152a132a27152713271a751a72121303210a1b8b197a2b6b295ba75b175a1759754715492535471b271527132719541213053103210b5a8b597b1979754715491735043ba71857154714371327195418541b197a1759754915471545471 box27662_9_gram18_run0_eq (box27662_9_gram18_run32_eq)

def box27662_9_gram18 : Tree 12 := .close 47 0xa152a132a27152713271a751a72121303210a1b8b197a2b6b295ba75b175a1759754715492535471b271527132719541213053103210b5a8b597b1979754715491735043ba71857154714371327195418541b197a1759754915471545471
private theorem box27662_9_gram18_checked : box27662_9_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27662_9_gram18_run (by decide +kernel)

def box27662_9_gram16 : Tree 12 := .split 19 0x5021954021303210b5935021954021303210b19350212130b39732755094957354739173a753 1 7 (-69094882116934) box27662_9_gram17 box27662_9_gram18
private theorem box27662_9_gram16_checked : box27662_9_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_9_gram16_run box27662_9_gram16_left_eq box27662_9_gram16_right_eq box27662_9_gram17_checked box27662_9_gram18_checked

def box27662_9_gram2 : Tree 12 := .split 1 0x9574 3 7 (117528569079968) box27662_9_gram3 box27662_9_gram16
private theorem box27662_9_gram2_checked : box27662_9_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_9_gram2_run box27662_9_gram2_left_eq box27662_9_gram2_right_eq box27662_9_gram3_checked box27662_9_gram16_checked

def box27662_9_gram0 : Tree 12 := .split 9 0xb57697b4b27676b2b276a152a05243909240 1 7 (-114872357371954) box27662_9_gram1 box27662_9_gram2
private theorem box27662_9_gram0_checked : box27662_9_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_9_start = true :=
  Tree.checkToFrom_split_eq box27662_9_gram0_run box27662_9_gram0_left_eq box27662_9_gram0_right_eq box27662_9_gram1_checked box27662_9_gram2_checked

def box27662_9 : CoherenceTree 12 := .box box27662_9_gram0

theorem box27662_9_checked : box27662_9.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27662_9_gram0)
    box27662_9_start_eq box27662_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
