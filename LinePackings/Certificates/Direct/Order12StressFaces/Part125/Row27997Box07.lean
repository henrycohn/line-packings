module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27997_7_start : Option (Grid 12) := box27997_7_startRows.map Grid.ofRows
private theorem box27997_7_start_eq : (some (angleStart row27997Pattern row27997Cuts (206373934487043, 206743370393976))) = box27997_7_start := by decide +kernel

private def box27997_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_start.bind (run row27997Orientation.signs 12 0x976470323270764063409783a08370328691639160918640))).map Grid.toRows)
private def box27997_7_gram0_run0 : Option (Grid 12) := box27997_7_gram0_run0Rows.map Grid.ofRows
private theorem box27997_7_gram0_run0_eq : (box27997_7_start.bind (run row27997Orientation.signs 12 0x976470323270764063409783a08370328691639160918640)) = box27997_7_gram0_run0 := by decide +kernel

private theorem box27997_7_gram0_run : box27997_7_start.bind (run row27997Orientation.signs 12 0x976470323270764063409783a08370328691639160918640) = box27997_7_gram0_run0 :=
  box27997_7_gram0_run0_eq

private def box27997_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram0_run0 0 0 3 11 (-113944985933378) false).map Grid.toRows)
private def box27997_7_gram0_left : Option (Grid 12) := box27997_7_gram0_leftRows.map Grid.ofRows
private theorem box27997_7_gram0_left_eq : splitChild? row27997Orientation.signs box27997_7_gram0_run0 0 0 3 11 (-113944985933378) false = box27997_7_gram0_left := by decide +kernel

private def box27997_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram0_run0 0 0 3 11 (-113944985933378) true).map Grid.toRows)
private def box27997_7_gram0_right : Option (Grid 12) := box27997_7_gram0_rightRows.map Grid.ofRows
private theorem box27997_7_gram0_right_eq : splitChild? row27997Orientation.signs box27997_7_gram0_run0 0 0 3 11 (-113944985933378) true = box27997_7_gram0_right := by decide +kernel

private def box27997_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53))).map Grid.toRows)
private def box27997_7_gram1_run0 : Option (Grid 12) := box27997_7_gram1_run0Rows.map Grid.ofRows
private theorem box27997_7_gram1_run0_eq : (box27997_7_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53)) = box27997_7_gram1_run0 := by decide +kernel

private theorem box27997_7_gram1_run : box27997_7_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53) = box27997_7_gram1_run0 :=
  box27997_7_gram1_run0_eq

private def box27997_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram1_run0 0 0 1 11 (79344146749621) false).map Grid.toRows)
private def box27997_7_gram1_left : Option (Grid 12) := box27997_7_gram1_leftRows.map Grid.ofRows
private theorem box27997_7_gram1_left_eq : splitChild? row27997Orientation.signs box27997_7_gram1_run0 0 0 1 11 (79344146749621) false = box27997_7_gram1_left := by decide +kernel

private def box27997_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram1_run0 0 0 1 11 (79344146749621) true).map Grid.toRows)
private def box27997_7_gram1_right : Option (Grid 12) := box27997_7_gram1_rightRows.map Grid.ofRows
private theorem box27997_7_gram1_right_eq : splitChild? row27997Orientation.signs box27997_7_gram1_run0 0 0 1 11 (79344146749621) true = box27997_7_gram1_right := by decide +kernel

private def box27997_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram1_left.bind (run row27997Orientation.signs 21 0x706276b16091b790714070b9b7a8b098b7846184b08487938493819397839183908398b186b1b691b091))).map Grid.toRows)
private def box27997_7_gram2_run0 : Option (Grid 12) := box27997_7_gram2_run0Rows.map Grid.ofRows
private theorem box27997_7_gram2_run0_eq : (box27997_7_gram1_left.bind (run row27997Orientation.signs 21 0x706276b16091b790714070b9b7a8b098b7846184b08487938493819397839183908398b186b1b691b091)) = box27997_7_gram2_run0 := by decide +kernel

private theorem box27997_7_gram2_run : box27997_7_gram1_left.bind (run row27997Orientation.signs 21 0x706276b16091b790714070b9b7a8b098b7846184b08487938493819397839183908398b186b1b691b091) = box27997_7_gram2_run0 :=
  box27997_7_gram2_run0_eq

def box27997_7_gram2 : Tree 12 := .close 21 0x706276b16091b790714070b9b7a8b098b7846184b08487938493819397839183908398b186b1b691b091
private theorem box27997_7_gram2_checked : box27997_7_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_7_gram2_run (by decide +kernel)

private def box27997_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram1_right.bind (run row27997Orientation.signs 6 0x71a587a375a3a3b8a1b5b381))).map Grid.toRows)
private def box27997_7_gram3_run0 : Option (Grid 12) := box27997_7_gram3_run0Rows.map Grid.ofRows
private theorem box27997_7_gram3_run0_eq : (box27997_7_gram1_right.bind (run row27997Orientation.signs 6 0x71a587a375a3a3b8a1b5b381)) = box27997_7_gram3_run0 := by decide +kernel

private theorem box27997_7_gram3_run : box27997_7_gram1_right.bind (run row27997Orientation.signs 6 0x71a587a375a3a3b8a1b5b381) = box27997_7_gram3_run0 :=
  box27997_7_gram3_run0_eq

private def box27997_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram3_run0 0 0 3 11 (-147105280353516) false).map Grid.toRows)
private def box27997_7_gram3_left : Option (Grid 12) := box27997_7_gram3_leftRows.map Grid.ofRows
private theorem box27997_7_gram3_left_eq : splitChild? row27997Orientation.signs box27997_7_gram3_run0 0 0 3 11 (-147105280353516) false = box27997_7_gram3_left := by decide +kernel

private def box27997_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram3_run0 0 0 3 11 (-147105280353516) true).map Grid.toRows)
private def box27997_7_gram3_right : Option (Grid 12) := box27997_7_gram3_rightRows.map Grid.ofRows
private theorem box27997_7_gram3_right_eq : splitChild? row27997Orientation.signs box27997_7_gram3_run0 0 0 3 11 (-147105280353516) true = box27997_7_gram3_right := by decide +kernel

private def box27997_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_7_gram4_run0 : Option (Grid 12) := box27997_7_gram4_run0Rows.map Grid.ofRows
private theorem box27997_7_gram4_run0_eq : (box27997_7_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_7_gram4_run0 := by decide +kernel

private theorem box27997_7_gram4_run : box27997_7_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_7_gram4_run0 :=
  box27997_7_gram4_run0_eq

def box27997_7_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_7_gram4_checked : box27997_7_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_7_gram4_run (by decide +kernel)

private def box27997_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram3_right.bind (run row27997Orientation.signs 29 0xa09770b49764b793b4939483a07370627691a0916091a98197b09430b7a8b7846184879384938193978391839083b0438691a9b898b3b493b083))).map Grid.toRows)
private def box27997_7_gram5_run0 : Option (Grid 12) := box27997_7_gram5_run0Rows.map Grid.ofRows
private theorem box27997_7_gram5_run0_eq : (box27997_7_gram3_right.bind (run row27997Orientation.signs 29 0xa09770b49764b793b4939483a07370627691a0916091a98197b09430b7a8b7846184879384938193978391839083b0438691a9b898b3b493b083)) = box27997_7_gram5_run0 := by decide +kernel

private theorem box27997_7_gram5_run : box27997_7_gram3_right.bind (run row27997Orientation.signs 29 0xa09770b49764b793b4939483a07370627691a0916091a98197b09430b7a8b7846184879384938193978391839083b0438691a9b898b3b493b083) = box27997_7_gram5_run0 :=
  box27997_7_gram5_run0_eq

def box27997_7_gram5 : Tree 12 := .close 29 0xa09770b49764b793b4939483a07370627691a0916091a98197b09430b7a8b7846184879384938193978391839083b0438691a9b898b3b493b083
private theorem box27997_7_gram5_checked : box27997_7_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_7_gram5_run (by decide +kernel)

def box27997_7_gram3 : Tree 12 := .split 6 0x71a587a375a3a3b8a1b5b381 3 11 (-147105280353516) box27997_7_gram4 box27997_7_gram5
private theorem box27997_7_gram3_checked : box27997_7_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_7_gram3_run box27997_7_gram3_left_eq box27997_7_gram3_right_eq box27997_7_gram4_checked box27997_7_gram5_checked

def box27997_7_gram1 : Tree 12 := .split 4 0x87a3a3b8b493ba53 1 11 (79344146749621) box27997_7_gram2 box27997_7_gram3
private theorem box27997_7_gram1_checked : box27997_7_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_7_gram1_run box27997_7_gram1_left_eq box27997_7_gram1_right_eq box27997_7_gram2_checked box27997_7_gram3_checked

private theorem box27997_7_gram6_run : box27997_7_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_7_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_7_gram0_right

private def box27997_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram0_right 0 0 1 11 (82311916275172) false).map Grid.toRows)
private def box27997_7_gram6_left : Option (Grid 12) := box27997_7_gram6_leftRows.map Grid.ofRows
private theorem box27997_7_gram6_left_eq : splitChild? row27997Orientation.signs box27997_7_gram0_right 0 0 1 11 (82311916275172) false = box27997_7_gram6_left := by decide +kernel

private def box27997_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram0_right 0 0 1 11 (82311916275172) true).map Grid.toRows)
private def box27997_7_gram6_right : Option (Grid 12) := box27997_7_gram6_rightRows.map Grid.ofRows
private theorem box27997_7_gram6_right_eq : splitChild? row27997Orientation.signs box27997_7_gram0_right 0 0 1 11 (82311916275172) true = box27997_7_gram6_right := by decide +kernel

private def box27997_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram6_left.bind (run row27997Orientation.signs 10 0xb841b431b430b130b410b398b093908398b1b091))).map Grid.toRows)
private def box27997_7_gram7_run0 : Option (Grid 12) := box27997_7_gram7_run0Rows.map Grid.ofRows
private theorem box27997_7_gram7_run0_eq : (box27997_7_gram6_left.bind (run row27997Orientation.signs 10 0xb841b431b430b130b410b398b093908398b1b091)) = box27997_7_gram7_run0 := by decide +kernel

private theorem box27997_7_gram7_run : box27997_7_gram6_left.bind (run row27997Orientation.signs 10 0xb841b431b430b130b410b398b093908398b1b091) = box27997_7_gram7_run0 :=
  box27997_7_gram7_run0_eq

def box27997_7_gram7 : Tree 12 := .close 10 0xb841b431b430b130b410b398b093908398b1b091
private theorem box27997_7_gram7_checked : box27997_7_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_7_gram7_run (by decide +kernel)

private def box27997_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81))).map Grid.toRows)
private def box27997_7_gram8_run0 : Option (Grid 12) := box27997_7_gram8_run0Rows.map Grid.ofRows
private theorem box27997_7_gram8_run0_eq : (box27997_7_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81)) = box27997_7_gram8_run0 := by decide +kernel

private theorem box27997_7_gram8_run : box27997_7_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81) = box27997_7_gram8_run0 :=
  box27997_7_gram8_run0_eq

private def box27997_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram8_run0 0 0 3 11 (-67545793703079) false).map Grid.toRows)
private def box27997_7_gram8_left : Option (Grid 12) := box27997_7_gram8_leftRows.map Grid.ofRows
private theorem box27997_7_gram8_left_eq : splitChild? row27997Orientation.signs box27997_7_gram8_run0 0 0 3 11 (-67545793703079) false = box27997_7_gram8_left := by decide +kernel

private def box27997_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram8_run0 0 0 3 11 (-67545793703079) true).map Grid.toRows)
private def box27997_7_gram8_right : Option (Grid 12) := box27997_7_gram8_rightRows.map Grid.ofRows
private theorem box27997_7_gram8_right_eq : splitChild? row27997Orientation.signs box27997_7_gram8_run0 0 0 3 11 (-67545793703079) true = box27997_7_gram8_right := by decide +kernel

private theorem box27997_7_gram9_run : box27997_7_gram8_left.bind (run row27997Orientation.signs 0 0x0) = box27997_7_gram8_left :=
  run_from_zero row27997Orientation.signs 0 box27997_7_gram8_left

private def box27997_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram8_left 0 0 1 11 (109770326017733) false).map Grid.toRows)
private def box27997_7_gram9_left : Option (Grid 12) := box27997_7_gram9_leftRows.map Grid.ofRows
private theorem box27997_7_gram9_left_eq : splitChild? row27997Orientation.signs box27997_7_gram8_left 0 0 1 11 (109770326017733) false = box27997_7_gram9_left := by decide +kernel

private def box27997_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram8_left 0 0 1 11 (109770326017733) true).map Grid.toRows)
private def box27997_7_gram9_right : Option (Grid 12) := box27997_7_gram9_rightRows.map Grid.ofRows
private theorem box27997_7_gram9_right_eq : splitChild? row27997Orientation.signs box27997_7_gram8_left 0 0 1 11 (109770326017733) true = box27997_7_gram9_right := by decide +kernel

private def box27997_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091))).map Grid.toRows)
private def box27997_7_gram10_run0 : Option (Grid 12) := box27997_7_gram10_run0Rows.map Grid.ofRows
private theorem box27997_7_gram10_run0_eq : (box27997_7_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091)) = box27997_7_gram10_run0 := by decide +kernel

private theorem box27997_7_gram10_run : box27997_7_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091) = box27997_7_gram10_run0 :=
  box27997_7_gram10_run0_eq

private def box27997_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram10_run0 0 0 3 11 (-90745389818229) false).map Grid.toRows)
private def box27997_7_gram10_left : Option (Grid 12) := box27997_7_gram10_leftRows.map Grid.ofRows
private theorem box27997_7_gram10_left_eq : splitChild? row27997Orientation.signs box27997_7_gram10_run0 0 0 3 11 (-90745389818229) false = box27997_7_gram10_left := by decide +kernel

private def box27997_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_7_gram10_run0 0 0 3 11 (-90745389818229) true).map Grid.toRows)
private def box27997_7_gram10_right : Option (Grid 12) := box27997_7_gram10_rightRows.map Grid.ofRows
private theorem box27997_7_gram10_right_eq : splitChild? row27997Orientation.signs box27997_7_gram10_run0 0 0 3 11 (-90745389818229) true = box27997_7_gram10_right := by decide +kernel

private def box27997_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram10_left.bind (run row27997Orientation.signs 32 0x975075a885a787a597648793759397537653509195b075a89764879397837653b09150918541534195b0759094306574976487a384939083765354b1509195b054b07590a3b863b4976498b394b3b493b083ba53))).map Grid.toRows)
private def box27997_7_gram11_run0 : Option (Grid 12) := box27997_7_gram11_run0Rows.map Grid.ofRows
private theorem box27997_7_gram11_run0_eq : (box27997_7_gram10_left.bind (run row27997Orientation.signs 32 0x975075a885a787a597648793759397537653509195b075a89764879397837653b09150918541534195b0759094306574976487a384939083765354b1509195b054b07590a3b863b4976498b394b3b493b083ba53)) = box27997_7_gram11_run0 := by decide +kernel

private def box27997_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram11_run0.bind (run row27997Orientation.signs 10 0x975075a885a787a5976487937593975376535091))).map Grid.toRows)
private def box27997_7_gram11_run32 : Option (Grid 12) := box27997_7_gram11_run32Rows.map Grid.ofRows
private theorem box27997_7_gram11_run32_eq : (box27997_7_gram11_run0.bind (run row27997Orientation.signs 10 0x975075a885a787a5976487937593975376535091)) = box27997_7_gram11_run32 := by decide +kernel

private theorem box27997_7_gram11_run : box27997_7_gram10_left.bind (run row27997Orientation.signs 42 0x975075a885a787a597648793759397537653509195b075a89764879397837653b09150918541534195b0759094306574976487a384939083765354b1509195b054b07590a3b863b4976498b394b3b493b083ba53) = box27997_7_gram11_run32 :=
  run_from_eq row27997Orientation.signs 32 10 0x975075a885a787a597648793759397537653509195b075a89764879397837653b09150918541534195b0759094306574976487a384939083765354b1509195b054b07590a3b863b4976498b394b3b493b083ba53 box27997_7_gram11_run0_eq (box27997_7_gram11_run32_eq)

def box27997_7_gram11 : Tree 12 := .close 42 0x975075a885a787a597648793759397537653509195b075a89764879397837653b09150918541534195b0759094306574976487a384939083765354b1509195b054b07590a3b863b4976498b394b3b493b083ba53
private theorem box27997_7_gram11_checked : box27997_7_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27997_7_gram11_run (by decide +kernel)

private def box27997_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram10_right.bind (run row27997Orientation.signs 32 0x10b3b043b431b470b760b750b7a875a887a560b4b784876485b37653706286916591509195b0b690759085b96184657497647653b05354b1869165915091854195b054b0759063b963b460b498b394b350b3b493b053b043))).map Grid.toRows)
private def box27997_7_gram12_run0 : Option (Grid 12) := box27997_7_gram12_run0Rows.map Grid.ofRows
private theorem box27997_7_gram12_run0_eq : (box27997_7_gram10_right.bind (run row27997Orientation.signs 32 0x10b3b043b431b470b760b750b7a875a887a560b4b784876485b37653706286916591509195b0b690759085b96184657497647653b05354b1869165915091854195b054b0759063b963b460b498b394b350b3b493b053b043)) = box27997_7_gram12_run0 := by decide +kernel

private def box27997_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram12_run0.bind (run row27997Orientation.signs 12 0x10b3b043b431b470b760b750b7a875a887a560b4b7848764))).map Grid.toRows)
private def box27997_7_gram12_run32 : Option (Grid 12) := box27997_7_gram12_run32Rows.map Grid.ofRows
private theorem box27997_7_gram12_run32_eq : (box27997_7_gram12_run0.bind (run row27997Orientation.signs 12 0x10b3b043b431b470b760b750b7a875a887a560b4b7848764)) = box27997_7_gram12_run32 := by decide +kernel

private theorem box27997_7_gram12_run : box27997_7_gram10_right.bind (run row27997Orientation.signs 44 0x10b3b043b431b470b760b750b7a875a887a560b4b784876485b37653706286916591509195b0b690759085b96184657497647653b05354b1869165915091854195b054b0759063b963b460b498b394b350b3b493b053b043) = box27997_7_gram12_run32 :=
  run_from_eq row27997Orientation.signs 32 12 0x10b3b043b431b470b760b750b7a875a887a560b4b784876485b37653706286916591509195b0b690759085b96184657497647653b05354b1869165915091854195b054b0759063b963b460b498b394b350b3b493b053b043 box27997_7_gram12_run0_eq (box27997_7_gram12_run32_eq)

def box27997_7_gram12 : Tree 12 := .close 44 0x10b3b043b431b470b760b750b7a875a887a560b4b784876485b37653706286916591509195b0b690759085b96184657497647653b05354b1869165915091854195b054b0759063b963b460b498b394b350b3b493b053b043
private theorem box27997_7_gram12_checked : box27997_7_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27997_7_gram12_run (by decide +kernel)

def box27997_7_gram10 : Tree 12 := .split 9 0x65b165915091b481b451549395b1b691b091 3 11 (-90745389818229) box27997_7_gram11 box27997_7_gram12
private theorem box27997_7_gram10_checked : box27997_7_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_7_gram10_run box27997_7_gram10_left_eq box27997_7_gram10_right_eq box27997_7_gram11_checked box27997_7_gram12_checked

private def box27997_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram9_right.bind (run row27997Orientation.signs 29 0x61a5a674a174765365b1a691a48171a9a6b5b195639461849764849395b165b1b691869165916391a98198319431a9b8a1b591b5b19595b1ba81))).map Grid.toRows)
private def box27997_7_gram13_run0 : Option (Grid 12) := box27997_7_gram13_run0Rows.map Grid.ofRows
private theorem box27997_7_gram13_run0_eq : (box27997_7_gram9_right.bind (run row27997Orientation.signs 29 0x61a5a674a174765365b1a691a48171a9a6b5b195639461849764849395b165b1b691869165916391a98198319431a9b8a1b591b5b19595b1ba81)) = box27997_7_gram13_run0 := by decide +kernel

private theorem box27997_7_gram13_run : box27997_7_gram9_right.bind (run row27997Orientation.signs 29 0x61a5a674a174765365b1a691a48171a9a6b5b195639461849764849395b165b1b691869165916391a98198319431a9b8a1b591b5b19595b1ba81) = box27997_7_gram13_run0 :=
  box27997_7_gram13_run0_eq

def box27997_7_gram13 : Tree 12 := .close 29 0x61a5a674a174765365b1a691a48171a9a6b5b195639461849764849395b165b1b691869165916391a98198319431a9b8a1b591b5b19595b1ba81
private theorem box27997_7_gram13_checked : box27997_7_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_7_gram13_run (by decide +kernel)

def box27997_7_gram9 : Tree 12 := .split 0 0x0 1 11 (109770326017733) box27997_7_gram10 box27997_7_gram13
private theorem box27997_7_gram9_checked : box27997_7_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_7_gram9_run box27997_7_gram9_left_eq box27997_7_gram9_right_eq box27997_7_gram10_checked box27997_7_gram13_checked

private def box27997_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram8_right.bind (run row27997Orientation.signs 32 0xa9729742a2914290219092409420a9b842a7a486a672a6918691a291ba819261429021907640a9b8b198a1b598b36091ba8192612190b398b198618498b3869192612160a698b3986184608498b38691a9b8b39898b3))).map Grid.toRows)
private def box27997_7_gram14_run0 : Option (Grid 12) := box27997_7_gram14_run0Rows.map Grid.ofRows
private theorem box27997_7_gram14_run0_eq : (box27997_7_gram8_right.bind (run row27997Orientation.signs 32 0xa9729742a2914290219092409420a9b842a7a486a672a6918691a291ba819261429021907640a9b8b198a1b598b36091ba8192612190b398b198618498b3869192612160a698b3986184608498b38691a9b8b39898b3)) = box27997_7_gram14_run0 := by decide +kernel

private def box27997_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_7_gram14_run0.bind (run row27997Orientation.signs 11 0xa9729742a2914290219092409420a9b842a7a486a672))).map Grid.toRows)
private def box27997_7_gram14_run32 : Option (Grid 12) := box27997_7_gram14_run32Rows.map Grid.ofRows
private theorem box27997_7_gram14_run32_eq : (box27997_7_gram14_run0.bind (run row27997Orientation.signs 11 0xa9729742a2914290219092409420a9b842a7a486a672)) = box27997_7_gram14_run32 := by decide +kernel

private theorem box27997_7_gram14_run : box27997_7_gram8_right.bind (run row27997Orientation.signs 43 0xa9729742a2914290219092409420a9b842a7a486a672a6918691a291ba819261429021907640a9b8b198a1b598b36091ba8192612190b398b198618498b3869192612160a698b3986184608498b38691a9b8b39898b3) = box27997_7_gram14_run32 :=
  run_from_eq row27997Orientation.signs 32 11 0xa9729742a2914290219092409420a9b842a7a486a672a6918691a291ba819261429021907640a9b8b198a1b598b36091ba8192612190b398b198618498b3869192612160a698b3986184608498b38691a9b8b39898b3 box27997_7_gram14_run0_eq (box27997_7_gram14_run32_eq)

def box27997_7_gram14 : Tree 12 := .close 43 0xa9729742a2914290219092409420a9b842a7a486a672a6918691a291ba819261429021907640a9b8b198a1b598b36091ba8192612190b398b198618498b3869192612160a698b3986184608498b38691a9b8b39898b3
private theorem box27997_7_gram14_checked : box27997_7_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_7_gram14_run (by decide +kernel)

def box27997_7_gram8 : Tree 12 := .split 2 0xb195ba81 3 11 (-67545793703079) box27997_7_gram9 box27997_7_gram14
private theorem box27997_7_gram8_checked : box27997_7_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_7_gram8_run box27997_7_gram8_left_eq box27997_7_gram8_right_eq box27997_7_gram9_checked box27997_7_gram14_checked

def box27997_7_gram6 : Tree 12 := .split 0 0x0 1 11 (82311916275172) box27997_7_gram7 box27997_7_gram8
private theorem box27997_7_gram6_checked : box27997_7_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_7_gram6_run box27997_7_gram6_left_eq box27997_7_gram6_right_eq box27997_7_gram7_checked box27997_7_gram8_checked

def box27997_7_gram0 : Tree 12 := .split 12 0x976470323270764063409783a08370328691639160918640 3 11 (-113944985933378) box27997_7_gram1 box27997_7_gram6
private theorem box27997_7_gram0_checked : box27997_7_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_7_start = true :=
  Tree.checkToFrom_split_eq box27997_7_gram0_run box27997_7_gram0_left_eq box27997_7_gram0_right_eq box27997_7_gram1_checked box27997_7_gram6_checked

def box27997_7 : CoherenceTree 12 := .box box27997_7_gram0

theorem box27997_7_checked : box27997_7.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27997_7_gram0)
    box27997_7_start_eq box27997_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
