module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27662_11_start : Option (Grid 12) := box27662_11_startRows.map Grid.ofRows
private theorem box27662_11_start_eq : (some (angleStart row27662Pattern row27662Cuts (207851678114774, 208221114021707))) = box27662_11_start := by decide +kernel

private def box27662_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_start.bind (run row27662Orientation.signs 8 0xa481b27697b476b2a152a05243909240))).map Grid.toRows)
private def box27662_11_gram0_run0 : Option (Grid 12) := box27662_11_gram0_run0Rows.map Grid.ofRows
private theorem box27662_11_gram0_run0_eq : (box27662_11_start.bind (run row27662Orientation.signs 8 0xa481b27697b476b2a152a05243909240)) = box27662_11_gram0_run0 := by decide +kernel

private theorem box27662_11_gram0_run : box27662_11_start.bind (run row27662Orientation.signs 8 0xa481b27697b476b2a152a05243909240) = box27662_11_gram0_run0 :=
  box27662_11_gram0_run0_eq

private def box27662_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram0_run0 0 0 1 7 (-115015376168557) false).map Grid.toRows)
private def box27662_11_gram0_left : Option (Grid 12) := box27662_11_gram0_leftRows.map Grid.ofRows
private theorem box27662_11_gram0_left_eq : splitChild? row27662Orientation.signs box27662_11_gram0_run0 0 0 1 7 (-115015376168557) false = box27662_11_gram0_left := by decide +kernel

private def box27662_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram0_run0 0 0 1 7 (-115015376168557) true).map Grid.toRows)
private def box27662_11_gram0_right : Option (Grid 12) := box27662_11_gram0_rightRows.map Grid.ofRows
private theorem box27662_11_gram0_right_eq : splitChild? row27662Orientation.signs box27662_11_gram0_run0 0 0 1 7 (-115015376168557) true = box27662_11_gram0_right := by decide +kernel

private def box27662_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram0_left.bind (run row27662Orientation.signs 26 0xb19391b2b3a2b1a2ba82b271a2319231a32192302130321032a8b1a8a287b18771a521a5a17591749173ba82b172a78182717351))).map Grid.toRows)
private def box27662_11_gram1_run0 : Option (Grid 12) := box27662_11_gram1_run0Rows.map Grid.ofRows
private theorem box27662_11_gram1_run0_eq : (box27662_11_gram0_left.bind (run row27662Orientation.signs 26 0xb19391b2b3a2b1a2ba82b271a2319231a32192302130321032a8b1a8a287b18771a521a5a17591749173ba82b172a78182717351)) = box27662_11_gram1_run0 := by decide +kernel

private theorem box27662_11_gram1_run : box27662_11_gram0_left.bind (run row27662Orientation.signs 26 0xb19391b2b3a2b1a2ba82b271a2319231a32192302130321032a8b1a8a287b18771a521a5a17591749173ba82b172a78182717351) = box27662_11_gram1_run0 :=
  box27662_11_gram1_run0_eq

def box27662_11_gram1 : Tree 12 := .close 26 0xb19391b2b3a2b1a2ba82b271a2319231a32192302130321032a8b1a8a287b18771a521a5a17591749173ba82b172a78182717351
private theorem box27662_11_gram1_checked : box27662_11_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_11_gram1_run (by decide +kernel)

private def box27662_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_11_gram2_run0 : Option (Grid 12) := box27662_11_gram2_run0Rows.map Grid.ofRows
private theorem box27662_11_gram2_run0_eq : (box27662_11_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_11_gram2_run0 := by decide +kernel

private theorem box27662_11_gram2_run : box27662_11_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_11_gram2_run0 :=
  box27662_11_gram2_run0_eq

private def box27662_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram2_run0 0 0 3 7 (118773944489446) false).map Grid.toRows)
private def box27662_11_gram2_left : Option (Grid 12) := box27662_11_gram2_leftRows.map Grid.ofRows
private theorem box27662_11_gram2_left_eq : splitChild? row27662Orientation.signs box27662_11_gram2_run0 0 0 3 7 (118773944489446) false = box27662_11_gram2_left := by decide +kernel

private def box27662_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram2_run0 0 0 3 7 (118773944489446) true).map Grid.toRows)
private def box27662_11_gram2_right : Option (Grid 12) := box27662_11_gram2_rightRows.map Grid.ofRows
private theorem box27662_11_gram2_right_eq : splitChild? row27662Orientation.signs box27662_11_gram2_run0 0 0 3 7 (118773944489446) true = box27662_11_gram2_right := by decide +kernel

private def box27662_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram2_left.bind (run row27662Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27662_11_gram3_run0 : Option (Grid 12) := box27662_11_gram3_run0Rows.map Grid.ofRows
private theorem box27662_11_gram3_run0_eq : (box27662_11_gram2_left.bind (run row27662Orientation.signs 1 0xb387)) = box27662_11_gram3_run0 := by decide +kernel

private theorem box27662_11_gram3_run : box27662_11_gram2_left.bind (run row27662Orientation.signs 1 0xb387) = box27662_11_gram3_run0 :=
  box27662_11_gram3_run0_eq

private def box27662_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram3_run0 0 0 1 7 (-70255673286828) false).map Grid.toRows)
private def box27662_11_gram3_left : Option (Grid 12) := box27662_11_gram3_leftRows.map Grid.ofRows
private theorem box27662_11_gram3_left_eq : splitChild? row27662Orientation.signs box27662_11_gram3_run0 0 0 1 7 (-70255673286828) false = box27662_11_gram3_left := by decide +kernel

private def box27662_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram3_run0 0 0 1 7 (-70255673286828) true).map Grid.toRows)
private def box27662_11_gram3_right : Option (Grid 12) := box27662_11_gram3_rightRows.map Grid.ofRows
private theorem box27662_11_gram3_right_eq : splitChild? row27662Orientation.signs box27662_11_gram3_run0 0 0 1 7 (-70255673286828) true = box27662_11_gram3_right := by decide +kernel

private def box27662_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram3_left.bind (run row27662Orientation.signs 4 0xa175a78154718271))).map Grid.toRows)
private def box27662_11_gram4_run0 : Option (Grid 12) := box27662_11_gram4_run0Rows.map Grid.ofRows
private theorem box27662_11_gram4_run0_eq : (box27662_11_gram3_left.bind (run row27662Orientation.signs 4 0xa175a78154718271)) = box27662_11_gram4_run0 := by decide +kernel

private theorem box27662_11_gram4_run : box27662_11_gram3_left.bind (run row27662Orientation.signs 4 0xa175a78154718271) = box27662_11_gram4_run0 :=
  box27662_11_gram4_run0_eq

private def box27662_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram4_run0 0 0 3 7 (74199016706104) false).map Grid.toRows)
private def box27662_11_gram4_left : Option (Grid 12) := box27662_11_gram4_leftRows.map Grid.ofRows
private theorem box27662_11_gram4_left_eq : splitChild? row27662Orientation.signs box27662_11_gram4_run0 0 0 3 7 (74199016706104) false = box27662_11_gram4_left := by decide +kernel

private def box27662_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram4_run0 0 0 3 7 (74199016706104) true).map Grid.toRows)
private def box27662_11_gram4_right : Option (Grid 12) := box27662_11_gram4_rightRows.map Grid.ofRows
private theorem box27662_11_gram4_right_eq : splitChild? row27662Orientation.signs box27662_11_gram4_run0 0 0 3 7 (74199016706104) true = box27662_11_gram4_right := by decide +kernel

private def box27662_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram4_left.bind (run row27662Orientation.signs 19 0x807380437043403143b9b4a8b387b493ba7343b9b7a8b4a873a8b3a7a387a475a783ba73a753))).map Grid.toRows)
private def box27662_11_gram5_run0 : Option (Grid 12) := box27662_11_gram5_run0Rows.map Grid.ofRows
private theorem box27662_11_gram5_run0_eq : (box27662_11_gram4_left.bind (run row27662Orientation.signs 19 0x807380437043403143b9b4a8b387b493ba7343b9b7a8b4a873a8b3a7a387a475a783ba73a753)) = box27662_11_gram5_run0 := by decide +kernel

private theorem box27662_11_gram5_run : box27662_11_gram4_left.bind (run row27662Orientation.signs 19 0x807380437043403143b9b4a8b387b493ba7343b9b7a8b4a873a8b3a7a387a475a783ba73a753) = box27662_11_gram5_run0 :=
  box27662_11_gram5_run0_eq

def box27662_11_gram5 : Tree 12 := .close 19 0x807380437043403143b9b4a8b387b493ba7343b9b7a8b4a873a8b3a7a387a475a783ba73a753
private theorem box27662_11_gram5_checked : box27662_11_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_11_gram5_run (by decide +kernel)

private def box27662_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram4_right.bind (run row27662Orientation.signs 5 0x50212130321021303271))).map Grid.toRows)
private def box27662_11_gram6_run0 : Option (Grid 12) := box27662_11_gram6_run0Rows.map Grid.ofRows
private theorem box27662_11_gram6_run0_eq : (box27662_11_gram4_right.bind (run row27662Orientation.signs 5 0x50212130321021303271)) = box27662_11_gram6_run0 := by decide +kernel

private theorem box27662_11_gram6_run : box27662_11_gram4_right.bind (run row27662Orientation.signs 5 0x50212130321021303271) = box27662_11_gram6_run0 :=
  box27662_11_gram6_run0_eq

private def box27662_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram6_run0 0 0 1 7 (-92635524727693) false).map Grid.toRows)
private def box27662_11_gram6_left : Option (Grid 12) := box27662_11_gram6_leftRows.map Grid.ofRows
private theorem box27662_11_gram6_left_eq : splitChild? row27662Orientation.signs box27662_11_gram6_run0 0 0 1 7 (-92635524727693) false = box27662_11_gram6_left := by decide +kernel

private def box27662_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram6_run0 0 0 1 7 (-92635524727693) true).map Grid.toRows)
private def box27662_11_gram6_right : Option (Grid 12) := box27662_11_gram6_rightRows.map Grid.ofRows
private theorem box27662_11_gram6_right_eq : splitChild? row27662Orientation.signs box27662_11_gram6_run0 0 0 1 7 (-92635524727693) true = box27662_11_gram6_right := by decide +kernel

private def box27662_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram6_left.bind (run row27662Orientation.signs 32 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021a940954021303210a9b8b3a7b1a7b193a283ba73987395738273b073a753a132a9715271a2314031a32173215321502143509840a93021303210b3a7a2838073a7539753a051703140317321532150214350954021303210a4758541a03121303210b187a175b08391732173a07380735043a7815471437182713271a7517031))).map Grid.toRows)
private def box27662_11_gram7_run0 : Option (Grid 12) := box27662_11_gram7_run0Rows.map Grid.ofRows
private theorem box27662_11_gram7_run0_eq : (box27662_11_gram6_left.bind (run row27662Orientation.signs 32 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021a940954021303210a9b8b3a7b1a7b193a283ba73987395738273b073a753a132a9715271a2314031a32173215321502143509840a93021303210b3a7a2838073a7539753a051703140317321532150214350954021303210a4758541a03121303210b187a175b08391732173a07380735043a7815471437182713271a7517031)) = box27662_11_gram7_run0 := by decide +kernel

private def box27662_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram7_run0.bind (run row27662Orientation.signs 32 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021a940954021303210a9b8b3a7b1a7b193a283ba73987395738273b073a753a132a9715271a2314031a32173215321502143509840a93021303210b3a7a2838073))).map Grid.toRows)
private def box27662_11_gram7_run32 : Option (Grid 12) := box27662_11_gram7_run32Rows.map Grid.ofRows
private theorem box27662_11_gram7_run32_eq : (box27662_11_gram7_run0.bind (run row27662Orientation.signs 32 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021a940954021303210a9b8b3a7b1a7b193a283ba73987395738273b073a753a132a9715271a2314031a32173215321502143509840a93021303210b3a7a2838073)) = box27662_11_gram7_run32 := by decide +kernel

private def box27662_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram7_run32.bind (run row27662Orientation.signs 32 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021))).map Grid.toRows)
private def box27662_11_gram7_run64 : Option (Grid 12) := box27662_11_gram7_run64Rows.map Grid.ofRows
private theorem box27662_11_gram7_run64_eq : (box27662_11_gram7_run32.bind (run row27662Orientation.signs 32 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021)) = box27662_11_gram7_run64 := by decide +kernel

private def box27662_11_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram7_run64.bind (run row27662Orientation.signs 12 0xb0a5b095a095b09495a3b5935043a051b031b321a3215321))).map Grid.toRows)
private def box27662_11_gram7_run96 : Option (Grid 12) := box27662_11_gram7_run96Rows.map Grid.ofRows
private theorem box27662_11_gram7_run96_eq : (box27662_11_gram7_run64.bind (run row27662Orientation.signs 12 0xb0a5b095a095b09495a3b5935043a051b031b321a3215321)) = box27662_11_gram7_run96 := by decide +kernel

private theorem box27662_11_gram7_run : box27662_11_gram6_left.bind (run row27662Orientation.signs 108 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021a940954021303210a9b8b3a7b1a7b193a283ba73987395738273b073a753a132a9715271a2314031a32173215321502143509840a93021303210b3a7a2838073a7539753a051703140317321532150214350954021303210a4758541a03121303210b187a175b08391732173a07380735043a7815471437182713271a7517031) = box27662_11_gram7_run96 :=
  run_from_eq row27662Orientation.signs 32 76 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021a940954021303210a9b8b3a7b1a7b193a283ba73987395738273b073a753a132a9715271a2314031a32173215321502143509840a93021303210b3a7a2838073a7539753a051703140317321532150214350954021303210a4758541a03121303210b187a175b08391732173a07380735043a7815471437182713271a7517031 box27662_11_gram7_run0_eq (run_from_eq row27662Orientation.signs 32 44 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021a940954021303210a9b8b3a7b1a7b193a283ba73987395738273b073a753a132a9715271a2314031a32173215321502143509840a93021303210b3a7a2838073 box27662_11_gram7_run32_eq (run_from_eq row27662Orientation.signs 32 12 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021 box27662_11_gram7_run64_eq (box27662_11_gram7_run96_eq)))

def box27662_11_gram7 : Tree 12 := .close 108 0xb0a5b095a095b09495a3b5935043a051b031b321a321532150214350954054302130321043a9a9b8b5a8b4a8b1a8a475a17598a395a3ba93b193a28398738573a953a753504385328132a781b2815271a321732153215021a940954021303210a9b8b3a7b1a7b193a283ba73987395738273b073a753a132a9715271a2314031a32173215321502143509840a93021303210b3a7a2838073a7539753a051703140317321532150214350954021303210a4758541a03121303210b187a175b08391732173a07380735043a7815471437182713271a7517031
private theorem box27662_11_gram7_checked : box27662_11_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27662_11_gram7_run (by decide +kernel)

private def box27662_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram6_right.bind (run row27662Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27662_11_gram8_run0 : Option (Grid 12) := box27662_11_gram8_run0Rows.map Grid.ofRows
private theorem box27662_11_gram8_run0_eq : (box27662_11_gram6_right.bind (run row27662Orientation.signs 1 0x5471)) = box27662_11_gram8_run0 := by decide +kernel

private theorem box27662_11_gram8_run : box27662_11_gram6_right.bind (run row27662Orientation.signs 1 0x5471) = box27662_11_gram8_run0 :=
  box27662_11_gram8_run0_eq

private def box27662_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram8_run0 0 0 3 7 (96486480597775) false).map Grid.toRows)
private def box27662_11_gram8_left : Option (Grid 12) := box27662_11_gram8_leftRows.map Grid.ofRows
private theorem box27662_11_gram8_left_eq : splitChild? row27662Orientation.signs box27662_11_gram8_run0 0 0 3 7 (96486480597775) false = box27662_11_gram8_left := by decide +kernel

private def box27662_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram8_run0 0 0 3 7 (96486480597775) true).map Grid.toRows)
private def box27662_11_gram8_right : Option (Grid 12) := box27662_11_gram8_rightRows.map Grid.ofRows
private theorem box27662_11_gram8_right_eq : splitChild? row27662Orientation.signs box27662_11_gram8_run0 0 0 3 7 (96486480597775) true = box27662_11_gram8_right := by decide +kernel

private def box27662_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram8_left.bind (run row27662Orientation.signs 10 0x43b9b4a8ba738541b3a7a475a7838173a7535371))).map Grid.toRows)
private def box27662_11_gram9_run0 : Option (Grid 12) := box27662_11_gram9_run0Rows.map Grid.ofRows
private theorem box27662_11_gram9_run0_eq : (box27662_11_gram8_left.bind (run row27662Orientation.signs 10 0x43b9b4a8ba738541b3a7a475a7838173a7535371)) = box27662_11_gram9_run0 := by decide +kernel

private theorem box27662_11_gram9_run : box27662_11_gram8_left.bind (run row27662Orientation.signs 10 0x43b9b4a8ba738541b3a7a475a7838173a7535371) = box27662_11_gram9_run0 :=
  box27662_11_gram9_run0_eq

private def box27662_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram9_run0 0 0 1 7 (-81445599007261) false).map Grid.toRows)
private def box27662_11_gram9_left : Option (Grid 12) := box27662_11_gram9_leftRows.map Grid.ofRows
private theorem box27662_11_gram9_left_eq : splitChild? row27662Orientation.signs box27662_11_gram9_run0 0 0 1 7 (-81445599007261) false = box27662_11_gram9_left := by decide +kernel

private def box27662_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram9_run0 0 0 1 7 (-81445599007261) true).map Grid.toRows)
private def box27662_11_gram9_right : Option (Grid 12) := box27662_11_gram9_rightRows.map Grid.ofRows
private theorem box27662_11_gram9_right_eq : splitChild? row27662Orientation.signs box27662_11_gram9_run0 0 0 1 7 (-81445599007261) true = box27662_11_gram9_right := by decide +kernel

private def box27662_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram9_left.bind (run row27662Orientation.signs 24 0x531053b9b5a8b394b493954350438571502143509540213043b9b4a8b3a7a475ba738173a75350438471547153713271))).map Grid.toRows)
private def box27662_11_gram10_run0 : Option (Grid 12) := box27662_11_gram10_run0Rows.map Grid.ofRows
private theorem box27662_11_gram10_run0_eq : (box27662_11_gram9_left.bind (run row27662Orientation.signs 24 0x531053b9b5a8b394b493954350438571502143509540213043b9b4a8b3a7a475ba738173a75350438471547153713271)) = box27662_11_gram10_run0 := by decide +kernel

private theorem box27662_11_gram10_run : box27662_11_gram9_left.bind (run row27662Orientation.signs 24 0x531053b9b5a8b394b493954350438571502143509540213043b9b4a8b3a7a475ba738173a75350438471547153713271) = box27662_11_gram10_run0 :=
  box27662_11_gram10_run0_eq

def box27662_11_gram10 : Tree 12 := .close 24 0x531053b9b5a8b394b493954350438571502143509540213043b9b4a8b3a7a475ba738173a75350438471547153713271
private theorem box27662_11_gram10_checked : box27662_11_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27662_11_gram10_run (by decide +kernel)

private def box27662_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram9_right.bind (run row27662Orientation.signs 9 0x437143b9b4a8b3a7a4754375a75354715371))).map Grid.toRows)
private def box27662_11_gram11_run0 : Option (Grid 12) := box27662_11_gram11_run0Rows.map Grid.ofRows
private theorem box27662_11_gram11_run0_eq : (box27662_11_gram9_right.bind (run row27662Orientation.signs 9 0x437143b9b4a8b3a7a4754375a75354715371)) = box27662_11_gram11_run0 := by decide +kernel

private theorem box27662_11_gram11_run : box27662_11_gram9_right.bind (run row27662Orientation.signs 9 0x437143b9b4a8b3a7a4754375a75354715371) = box27662_11_gram11_run0 :=
  box27662_11_gram11_run0_eq

def box27662_11_gram11 : Tree 12 := .close 9 0x437143b9b4a8b3a7a4754375a75354715371
private theorem box27662_11_gram11_checked : box27662_11_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27662_11_gram11_run (by decide +kernel)

def box27662_11_gram9 : Tree 12 := .split 10 0x43b9b4a8ba738541b3a7a475a7838173a7535371 1 7 (-81445599007261) box27662_11_gram10 box27662_11_gram11
private theorem box27662_11_gram9_checked : box27662_11_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27662_11_gram9_run box27662_11_gram9_left_eq box27662_11_gram9_right_eq box27662_11_gram10_checked box27662_11_gram11_checked

private def box27662_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram8_right.bind (run row27662Orientation.signs 32 0xa9b8a9828132ba738273a75397539253703240315321435098409540213032104031502143502130321021303210852150212130321021303210b397b083987395738273917380735043437132717031))).map Grid.toRows)
private def box27662_11_gram12_run0 : Option (Grid 12) := box27662_11_gram12_run0Rows.map Grid.ofRows
private theorem box27662_11_gram12_run0_eq : (box27662_11_gram8_right.bind (run row27662Orientation.signs 32 0xa9b8a9828132ba738273a75397539253703240315321435098409540213032104031502143502130321021303210852150212130321021303210b397b083987395738273917380735043437132717031)) = box27662_11_gram12_run0 := by decide +kernel

private def box27662_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram12_run0.bind (run row27662Orientation.signs 8 0xa9b8a9828132ba738273a75397539253))).map Grid.toRows)
private def box27662_11_gram12_run32 : Option (Grid 12) := box27662_11_gram12_run32Rows.map Grid.ofRows
private theorem box27662_11_gram12_run32_eq : (box27662_11_gram12_run0.bind (run row27662Orientation.signs 8 0xa9b8a9828132ba738273a75397539253)) = box27662_11_gram12_run32 := by decide +kernel

private theorem box27662_11_gram12_run : box27662_11_gram8_right.bind (run row27662Orientation.signs 40 0xa9b8a9828132ba738273a75397539253703240315321435098409540213032104031502143502130321021303210852150212130321021303210b397b083987395738273917380735043437132717031) = box27662_11_gram12_run32 :=
  run_from_eq row27662Orientation.signs 32 8 0xa9b8a9828132ba738273a75397539253703240315321435098409540213032104031502143502130321021303210852150212130321021303210b397b083987395738273917380735043437132717031 box27662_11_gram12_run0_eq (box27662_11_gram12_run32_eq)

private def box27662_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram12_run32 0 0 1 7 (-81445599007261) false).map Grid.toRows)
private def box27662_11_gram12_left : Option (Grid 12) := box27662_11_gram12_leftRows.map Grid.ofRows
private theorem box27662_11_gram12_left_eq : splitChild? row27662Orientation.signs box27662_11_gram12_run32 0 0 1 7 (-81445599007261) false = box27662_11_gram12_left := by decide +kernel

private def box27662_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram12_run32 0 0 1 7 (-81445599007261) true).map Grid.toRows)
private def box27662_11_gram12_right : Option (Grid 12) := box27662_11_gram12_rightRows.map Grid.ofRows
private theorem box27662_11_gram12_right_eq : splitChild? row27662Orientation.signs box27662_11_gram12_run32 0 0 1 7 (-81445599007261) true = box27662_11_gram12_right := by decide +kernel

private def box27662_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram12_left.bind (run row27662Orientation.signs 18 0xb2a6b295ba75b593a2539253b3525271532195402130b5a8504385715471437152713271))).map Grid.toRows)
private def box27662_11_gram13_run0 : Option (Grid 12) := box27662_11_gram13_run0Rows.map Grid.ofRows
private theorem box27662_11_gram13_run0_eq : (box27662_11_gram12_left.bind (run row27662Orientation.signs 18 0xb2a6b295ba75b593a2539253b3525271532195402130b5a8504385715471437152713271)) = box27662_11_gram13_run0 := by decide +kernel

private theorem box27662_11_gram13_run : box27662_11_gram12_left.bind (run row27662Orientation.signs 18 0xb2a6b295ba75b593a2539253b3525271532195402130b5a8504385715471437152713271) = box27662_11_gram13_run0 :=
  box27662_11_gram13_run0_eq

def box27662_11_gram13 : Tree 12 := .close 18 0xb2a6b295ba75b593a2539253b3525271532195402130b5a8504385715471437152713271
private theorem box27662_11_gram13_checked : box27662_11_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_11_gram13_run (by decide +kernel)

private def box27662_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram12_right.bind (run row27662Orientation.signs 32 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8b7a895b7a2b6b276b175b394b19495a3ba93b593a9539753a781b281a7517621b321b4904350954043b9a9b8a1b861b7b276b175b394b194b094b593b352b0714051762198409540b5a8b4a861b7b497a475b175ba93b593b193b073a953a75397535043b3524051532143509540b5a8a97550436152a9718571547143715271))).map Grid.toRows)
private def box27662_11_gram14_run0 : Option (Grid 12) := box27662_11_gram14_run0Rows.map Grid.ofRows
private theorem box27662_11_gram14_run0_eq : (box27662_11_gram12_right.bind (run row27662Orientation.signs 32 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8b7a895b7a2b6b276b175b394b19495a3ba93b593a9539753a781b281a7517621b321b4904350954043b9a9b8a1b861b7b276b175b394b194b094b593b352b0714051762198409540b5a8b4a861b7b497a475b175ba93b593b193b073a953a75397535043b3524051532143509540b5a8a97550436152a9718571547143715271)) = box27662_11_gram14_run0 := by decide +kernel

private def box27662_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram14_run0.bind (run row27662Orientation.signs 32 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8b7a895b7a2b6b276b175b394b19495a3ba93b593a9539753a781b281a7517621b321b4904350954043b9a9b8a1b861b7b276b175b394b194b094b593b352b071))).map Grid.toRows)
private def box27662_11_gram14_run32 : Option (Grid 12) := box27662_11_gram14_run32Rows.map Grid.ofRows
private theorem box27662_11_gram14_run32_eq : (box27662_11_gram14_run0.bind (run row27662Orientation.signs 32 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8b7a895b7a2b6b276b175b394b19495a3ba93b593a9539753a781b281a7517621b321b4904350954043b9a9b8a1b861b7b276b175b394b194b094b593b352b071)) = box27662_11_gram14_run32 := by decide +kernel

private def box27662_11_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram14_run32.bind (run row27662Orientation.signs 12 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8))).map Grid.toRows)
private def box27662_11_gram14_run64 : Option (Grid 12) := box27662_11_gram14_run64Rows.map Grid.ofRows
private theorem box27662_11_gram14_run64_eq : (box27662_11_gram14_run32.bind (run row27662Orientation.signs 12 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8)) = box27662_11_gram14_run64 := by decide +kernel

private theorem box27662_11_gram14_run : box27662_11_gram12_right.bind (run row27662Orientation.signs 76 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8b7a895b7a2b6b276b175b394b19495a3ba93b593a9539753a781b281a7517621b321b4904350954043b9a9b8a1b861b7b276b175b394b194b094b593b352b0714051762198409540b5a8b4a861b7b497a475b175ba93b593b193b073a953a75397535043b3524051532143509540b5a8a97550436152a9718571547143715271) = box27662_11_gram14_run64 :=
  run_from_eq row27662Orientation.signs 32 44 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8b7a895b7a2b6b276b175b394b19495a3ba93b593a9539753a781b281a7517621b321b4904350954043b9a9b8a1b861b7b276b175b394b194b094b593b352b0714051762198409540b5a8b4a861b7b497a475b175ba93b593b193b073a953a75397535043b3524051532143509540b5a8a97550436152a9718571547143715271 box27662_11_gram14_run0_eq (run_from_eq row27662Orientation.signs 32 12 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8b7a895b7a2b6b276b175b394b19495a3ba93b593a9539753a781b281a7517621b321b4904350954043b9a9b8a1b861b7b276b175b394b194b094b593b352b071 box27662_11_gram14_run32_eq (box27662_11_gram14_run64_eq))

def box27662_11_gram14 : Tree 12 := .close 76 0xb2a5b295ba75b593a2539253a781b281b32153b9a3b8a1b8b7a895b7a2b6b276b175b394b19495a3ba93b593a9539753a781b281a7517621b321b4904350954043b9a9b8a1b861b7b276b175b394b194b094b593b352b0714051762198409540b5a8b4a861b7b497a475b175ba93b593b193b073a953a75397535043b3524051532143509540b5a8a97550436152a9718571547143715271
private theorem box27662_11_gram14_checked : box27662_11_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_11_gram14_run (by decide +kernel)

def box27662_11_gram12 : Tree 12 := .split 40 0xa9b8a9828132ba738273a75397539253703240315321435098409540213032104031502143502130321021303210852150212130321021303210b397b083987395738273917380735043437132717031 1 7 (-81445599007261) box27662_11_gram13 box27662_11_gram14
private theorem box27662_11_gram12_checked : box27662_11_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27662_11_gram12_run box27662_11_gram12_left_eq box27662_11_gram12_right_eq box27662_11_gram13_checked box27662_11_gram14_checked

def box27662_11_gram8 : Tree 12 := .split 1 0x5471 3 7 (96486480597775) box27662_11_gram9 box27662_11_gram12
private theorem box27662_11_gram8_checked : box27662_11_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_11_gram8_run box27662_11_gram8_left_eq box27662_11_gram8_right_eq box27662_11_gram9_checked box27662_11_gram12_checked

def box27662_11_gram6 : Tree 12 := .split 5 0x50212130321021303271 1 7 (-92635524727693) box27662_11_gram7 box27662_11_gram8
private theorem box27662_11_gram6_checked : box27662_11_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_11_gram6_run box27662_11_gram6_left_eq box27662_11_gram6_right_eq box27662_11_gram7_checked box27662_11_gram8_checked

def box27662_11_gram4 : Tree 12 := .split 4 0xa175a78154718271 3 7 (74199016706104) box27662_11_gram5 box27662_11_gram6
private theorem box27662_11_gram4_checked : box27662_11_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_11_gram4_run box27662_11_gram4_left_eq box27662_11_gram4_right_eq box27662_11_gram5_checked box27662_11_gram6_checked

private def box27662_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram3_right.bind (run row27662Orientation.signs 5 0x54717154547171545471))).map Grid.toRows)
private def box27662_11_gram15_run0 : Option (Grid 12) := box27662_11_gram15_run0Rows.map Grid.ofRows
private theorem box27662_11_gram15_run0_eq : (box27662_11_gram3_right.bind (run row27662Orientation.signs 5 0x54717154547171545471)) = box27662_11_gram15_run0 := by decide +kernel

private theorem box27662_11_gram15_run : box27662_11_gram3_right.bind (run row27662Orientation.signs 5 0x54717154547171545471) = box27662_11_gram15_run0 :=
  box27662_11_gram15_run0_eq

def box27662_11_gram15 : Tree 12 := .close 5 0x54717154547171545471
private theorem box27662_11_gram15_checked : box27662_11_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box27662_11_gram15_run (by decide +kernel)

def box27662_11_gram3 : Tree 12 := .split 1 0xb387 1 7 (-70255673286828) box27662_11_gram4 box27662_11_gram15
private theorem box27662_11_gram3_checked : box27662_11_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_11_gram3_run box27662_11_gram3_left_eq box27662_11_gram3_right_eq box27662_11_gram4_checked box27662_11_gram15_checked

private theorem box27662_11_gram16_run : box27662_11_gram2_right.bind (run row27662Orientation.signs 0 0x0) = box27662_11_gram2_right :=
  run_from_zero row27662Orientation.signs 0 box27662_11_gram2_right

private def box27662_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram2_right 0 0 1 7 (-67048766485347) false).map Grid.toRows)
private def box27662_11_gram16_left : Option (Grid 12) := box27662_11_gram16_leftRows.map Grid.ofRows
private theorem box27662_11_gram16_left_eq : splitChild? row27662Orientation.signs box27662_11_gram2_right 0 0 1 7 (-67048766485347) false = box27662_11_gram16_left := by decide +kernel

private def box27662_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_11_gram2_right 0 0 1 7 (-67048766485347) true).map Grid.toRows)
private def box27662_11_gram16_right : Option (Grid 12) := box27662_11_gram16_rightRows.map Grid.ofRows
private theorem box27662_11_gram16_right_eq : splitChild? row27662Orientation.signs box27662_11_gram2_right 0 0 1 7 (-67048766485347) true = box27662_11_gram16_right := by decide +kernel

private def box27662_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram16_left.bind (run row27662Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27662_11_gram17_run0 : Option (Grid 12) := box27662_11_gram17_run0Rows.map Grid.ofRows
private theorem box27662_11_gram17_run0_eq : (box27662_11_gram16_left.bind (run row27662Orientation.signs 2 0x31203271)) = box27662_11_gram17_run0 := by decide +kernel

private theorem box27662_11_gram17_run : box27662_11_gram16_left.bind (run row27662Orientation.signs 2 0x31203271) = box27662_11_gram17_run0 :=
  box27662_11_gram17_run0_eq

def box27662_11_gram17 : Tree 12 := .close 2 0x31203271
private theorem box27662_11_gram17_checked : box27662_11_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27662_11_gram17_run (by decide +kernel)

private def box27662_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_11_gram16_right.bind (run row27662Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27662_11_gram18_run0 : Option (Grid 12) := box27662_11_gram18_run0Rows.map Grid.ofRows
private theorem box27662_11_gram18_run0_eq : (box27662_11_gram16_right.bind (run row27662Orientation.signs 2 0x51745471)) = box27662_11_gram18_run0 := by decide +kernel

private theorem box27662_11_gram18_run : box27662_11_gram16_right.bind (run row27662Orientation.signs 2 0x51745471) = box27662_11_gram18_run0 :=
  box27662_11_gram18_run0_eq

def box27662_11_gram18 : Tree 12 := .close 2 0x51745471
private theorem box27662_11_gram18_checked : box27662_11_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27662_11_gram18_run (by decide +kernel)

def box27662_11_gram16 : Tree 12 := .split 0 0x0 1 7 (-67048766485347) box27662_11_gram17 box27662_11_gram18
private theorem box27662_11_gram16_checked : box27662_11_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_11_gram16_run box27662_11_gram16_left_eq box27662_11_gram16_right_eq box27662_11_gram17_checked box27662_11_gram18_checked

def box27662_11_gram2 : Tree 12 := .split 1 0x9574 3 7 (118773944489446) box27662_11_gram3 box27662_11_gram16
private theorem box27662_11_gram2_checked : box27662_11_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_11_gram2_run box27662_11_gram2_left_eq box27662_11_gram2_right_eq box27662_11_gram3_checked box27662_11_gram16_checked

def box27662_11_gram0 : Tree 12 := .split 8 0xa481b27697b476b2a152a05243909240 1 7 (-115015376168557) box27662_11_gram1 box27662_11_gram2
private theorem box27662_11_gram0_checked : box27662_11_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_11_start = true :=
  Tree.checkToFrom_split_eq box27662_11_gram0_run box27662_11_gram0_left_eq box27662_11_gram0_right_eq box27662_11_gram1_checked box27662_11_gram2_checked

def box27662_11 : CoherenceTree 12 := .box box27662_11_gram0

theorem box27662_11_checked : box27662_11.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27662_11_gram0)
    box27662_11_start_eq box27662_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
