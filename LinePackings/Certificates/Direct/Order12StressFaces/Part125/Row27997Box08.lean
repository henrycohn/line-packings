module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27997_8_start : Option (Grid 12) := box27997_8_startRows.map Grid.ofRows
private theorem box27997_8_start_eq : (some (angleStart row27997Pattern row27997Cuts (206743370393976, 207112806300908))) = box27997_8_start := by decide +kernel

private def box27997_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_start.bind (run row27997Orientation.signs 13 0x97647032327076406340a073a953703286916391609132708640))).map Grid.toRows)
private def box27997_8_gram0_run0 : Option (Grid 12) := box27997_8_gram0_run0Rows.map Grid.ofRows
private theorem box27997_8_gram0_run0_eq : (box27997_8_start.bind (run row27997Orientation.signs 13 0x97647032327076406340a073a953703286916391609132708640)) = box27997_8_gram0_run0 := by decide +kernel

private theorem box27997_8_gram0_run : box27997_8_start.bind (run row27997Orientation.signs 13 0x97647032327076406340a073a953703286916391609132708640) = box27997_8_gram0_run0 :=
  box27997_8_gram0_run0_eq

private def box27997_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram0_run0 0 0 3 11 (-114671920349500) false).map Grid.toRows)
private def box27997_8_gram0_left : Option (Grid 12) := box27997_8_gram0_leftRows.map Grid.ofRows
private theorem box27997_8_gram0_left_eq : splitChild? row27997Orientation.signs box27997_8_gram0_run0 0 0 3 11 (-114671920349500) false = box27997_8_gram0_left := by decide +kernel

private def box27997_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram0_run0 0 0 3 11 (-114671920349500) true).map Grid.toRows)
private def box27997_8_gram0_right : Option (Grid 12) := box27997_8_gram0_rightRows.map Grid.ofRows
private theorem box27997_8_gram0_right_eq : splitChild? row27997Orientation.signs box27997_8_gram0_run0 0 0 3 11 (-114671920349500) true = box27997_8_gram0_right := by decide +kernel

private def box27997_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram0_left.bind (run row27997Orientation.signs 5 0x87a3a3b8b493b183ba53))).map Grid.toRows)
private def box27997_8_gram1_run0 : Option (Grid 12) := box27997_8_gram1_run0Rows.map Grid.ofRows
private theorem box27997_8_gram1_run0_eq : (box27997_8_gram0_left.bind (run row27997Orientation.signs 5 0x87a3a3b8b493b183ba53)) = box27997_8_gram1_run0 := by decide +kernel

private theorem box27997_8_gram1_run : box27997_8_gram0_left.bind (run row27997Orientation.signs 5 0x87a3a3b8b493b183ba53) = box27997_8_gram1_run0 :=
  box27997_8_gram1_run0_eq

private def box27997_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram1_run0 0 0 1 11 (79249830721370) false).map Grid.toRows)
private def box27997_8_gram1_left : Option (Grid 12) := box27997_8_gram1_leftRows.map Grid.ofRows
private theorem box27997_8_gram1_left_eq : splitChild? row27997Orientation.signs box27997_8_gram1_run0 0 0 1 11 (79249830721370) false = box27997_8_gram1_left := by decide +kernel

private def box27997_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram1_run0 0 0 1 11 (79249830721370) true).map Grid.toRows)
private def box27997_8_gram1_right : Option (Grid 12) := box27997_8_gram1_rightRows.map Grid.ofRows
private theorem box27997_8_gram1_right_eq : splitChild? row27997Orientation.signs box27997_8_gram1_run0 0 0 1 11 (79249830721370) true = box27997_8_gram1_right := by decide +kernel

private def box27997_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram1_left.bind (run row27997Orientation.signs 23 0x6072706276b1b6916091b790714070b9b7a8b098b7846184b08487938493819397839183908398b186b1b691b091))).map Grid.toRows)
private def box27997_8_gram2_run0 : Option (Grid 12) := box27997_8_gram2_run0Rows.map Grid.ofRows
private theorem box27997_8_gram2_run0_eq : (box27997_8_gram1_left.bind (run row27997Orientation.signs 23 0x6072706276b1b6916091b790714070b9b7a8b098b7846184b08487938493819397839183908398b186b1b691b091)) = box27997_8_gram2_run0 := by decide +kernel

private theorem box27997_8_gram2_run : box27997_8_gram1_left.bind (run row27997Orientation.signs 23 0x6072706276b1b6916091b790714070b9b7a8b098b7846184b08487938493819397839183908398b186b1b691b091) = box27997_8_gram2_run0 :=
  box27997_8_gram2_run0_eq

def box27997_8_gram2 : Tree 12 := .close 23 0x6072706276b1b6916091b790714070b9b7a8b098b7846184b08487938493819397839183908398b186b1b691b091
private theorem box27997_8_gram2_checked : box27997_8_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_8_gram2_run (by decide +kernel)

private def box27997_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram1_right.bind (run row27997Orientation.signs 11 0x97647640609171a587a375a39083a3b8a1b598b3b381))).map Grid.toRows)
private def box27997_8_gram3_run0 : Option (Grid 12) := box27997_8_gram3_run0Rows.map Grid.ofRows
private theorem box27997_8_gram3_run0_eq : (box27997_8_gram1_right.bind (run row27997Orientation.signs 11 0x97647640609171a587a375a39083a3b8a1b598b3b381)) = box27997_8_gram3_run0 := by decide +kernel

private theorem box27997_8_gram3_run : box27997_8_gram1_right.bind (run row27997Orientation.signs 11 0x97647640609171a587a375a39083a3b8a1b598b3b381) = box27997_8_gram3_run0 :=
  box27997_8_gram3_run0_eq

private def box27997_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram3_run0 0 0 3 11 (-147425919733939) false).map Grid.toRows)
private def box27997_8_gram3_left : Option (Grid 12) := box27997_8_gram3_leftRows.map Grid.ofRows
private theorem box27997_8_gram3_left_eq : splitChild? row27997Orientation.signs box27997_8_gram3_run0 0 0 3 11 (-147425919733939) false = box27997_8_gram3_left := by decide +kernel

private def box27997_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram3_run0 0 0 3 11 (-147425919733939) true).map Grid.toRows)
private def box27997_8_gram3_right : Option (Grid 12) := box27997_8_gram3_rightRows.map Grid.ofRows
private theorem box27997_8_gram3_right_eq : splitChild? row27997Orientation.signs box27997_8_gram3_run0 0 0 3 11 (-147425919733939) true = box27997_8_gram3_right := by decide +kernel

private def box27997_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_8_gram4_run0 : Option (Grid 12) := box27997_8_gram4_run0Rows.map Grid.ofRows
private theorem box27997_8_gram4_run0_eq : (box27997_8_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_8_gram4_run0 := by decide +kernel

private theorem box27997_8_gram4_run : box27997_8_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_8_gram4_run0 :=
  box27997_8_gram4_run0_eq

def box27997_8_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_8_gram4_checked : box27997_8_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_8_gram4_run (by decide +kernel)

private def box27997_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram3_right.bind (run row27997Orientation.signs 32 0xa097a08770b497648793b49380939483a073804370627691a091609197b0b7909430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083))).map Grid.toRows)
private def box27997_8_gram5_run0 : Option (Grid 12) := box27997_8_gram5_run0Rows.map Grid.ofRows
private theorem box27997_8_gram5_run0_eq : (box27997_8_gram3_right.bind (run row27997Orientation.signs 32 0xa097a08770b497648793b49380939483a073804370627691a091609197b0b7909430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083)) = box27997_8_gram5_run0 := by decide +kernel

private def box27997_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram5_run0.bind (run row27997Orientation.signs 3 0xa097a08770b4))).map Grid.toRows)
private def box27997_8_gram5_run32 : Option (Grid 12) := box27997_8_gram5_run32Rows.map Grid.ofRows
private theorem box27997_8_gram5_run32_eq : (box27997_8_gram5_run0.bind (run row27997Orientation.signs 3 0xa097a08770b4)) = box27997_8_gram5_run32 := by decide +kernel

private theorem box27997_8_gram5_run : box27997_8_gram3_right.bind (run row27997Orientation.signs 35 0xa097a08770b497648793b49380939483a073804370627691a091609197b0b7909430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083) = box27997_8_gram5_run32 :=
  run_from_eq row27997Orientation.signs 32 3 0xa097a08770b497648793b49380939483a073804370627691a091609197b0b7909430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083 box27997_8_gram5_run0_eq (box27997_8_gram5_run32_eq)

def box27997_8_gram5 : Tree 12 := .close 35 0xa097a08770b497648793b49380939483a073804370627691a091609197b0b7909430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083
private theorem box27997_8_gram5_checked : box27997_8_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_8_gram5_run (by decide +kernel)

def box27997_8_gram3 : Tree 12 := .split 11 0x97647640609171a587a375a39083a3b8a1b598b3b381 3 11 (-147425919733939) box27997_8_gram4 box27997_8_gram5
private theorem box27997_8_gram3_checked : box27997_8_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_8_gram3_run box27997_8_gram3_left_eq box27997_8_gram3_right_eq box27997_8_gram4_checked box27997_8_gram5_checked

def box27997_8_gram1 : Tree 12 := .split 5 0x87a3a3b8b493b183ba53 1 11 (79249830721370) box27997_8_gram2 box27997_8_gram3
private theorem box27997_8_gram1_checked : box27997_8_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_8_gram1_run box27997_8_gram1_left_eq box27997_8_gram1_right_eq box27997_8_gram2_checked box27997_8_gram3_checked

private theorem box27997_8_gram6_run : box27997_8_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_8_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_8_gram0_right

private def box27997_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram0_right 0 0 1 11 (82906197983937) false).map Grid.toRows)
private def box27997_8_gram6_left : Option (Grid 12) := box27997_8_gram6_leftRows.map Grid.ofRows
private theorem box27997_8_gram6_left_eq : splitChild? row27997Orientation.signs box27997_8_gram0_right 0 0 1 11 (82906197983937) false = box27997_8_gram6_left := by decide +kernel

private def box27997_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram0_right 0 0 1 11 (82906197983937) true).map Grid.toRows)
private def box27997_8_gram6_right : Option (Grid 12) := box27997_8_gram6_rightRows.map Grid.ofRows
private theorem box27997_8_gram6_right_eq : splitChild? row27997Orientation.signs box27997_8_gram0_right 0 0 1 11 (82906197983937) true = box27997_8_gram6_right := by decide +kernel

private def box27997_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram6_left.bind (run row27997Orientation.signs 11 0xb841b431b430b130b410b498b398b093908398b1b091))).map Grid.toRows)
private def box27997_8_gram7_run0 : Option (Grid 12) := box27997_8_gram7_run0Rows.map Grid.ofRows
private theorem box27997_8_gram7_run0_eq : (box27997_8_gram6_left.bind (run row27997Orientation.signs 11 0xb841b431b430b130b410b498b398b093908398b1b091)) = box27997_8_gram7_run0 := by decide +kernel

private theorem box27997_8_gram7_run : box27997_8_gram6_left.bind (run row27997Orientation.signs 11 0xb841b431b430b130b410b498b398b093908398b1b091) = box27997_8_gram7_run0 :=
  box27997_8_gram7_run0_eq

def box27997_8_gram7 : Tree 12 := .close 11 0xb841b431b430b130b410b498b398b093908398b1b091
private theorem box27997_8_gram7_checked : box27997_8_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_8_gram7_run (by decide +kernel)

private def box27997_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81))).map Grid.toRows)
private def box27997_8_gram8_run0 : Option (Grid 12) := box27997_8_gram8_run0Rows.map Grid.ofRows
private theorem box27997_8_gram8_run0_eq : (box27997_8_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81)) = box27997_8_gram8_run0 := by decide +kernel

private theorem box27997_8_gram8_run : box27997_8_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81) = box27997_8_gram8_run0 :=
  box27997_8_gram8_run0_eq

private def box27997_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram8_run0 0 0 3 11 (-68451477373796) false).map Grid.toRows)
private def box27997_8_gram8_left : Option (Grid 12) := box27997_8_gram8_leftRows.map Grid.ofRows
private theorem box27997_8_gram8_left_eq : splitChild? row27997Orientation.signs box27997_8_gram8_run0 0 0 3 11 (-68451477373796) false = box27997_8_gram8_left := by decide +kernel

private def box27997_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram8_run0 0 0 3 11 (-68451477373796) true).map Grid.toRows)
private def box27997_8_gram8_right : Option (Grid 12) := box27997_8_gram8_rightRows.map Grid.ofRows
private theorem box27997_8_gram8_right_eq : splitChild? row27997Orientation.signs box27997_8_gram8_run0 0 0 3 11 (-68451477373796) true = box27997_8_gram8_right := by decide +kernel

private def box27997_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram8_left.bind (run row27997Orientation.signs 3 0x978387a3a3b8))).map Grid.toRows)
private def box27997_8_gram9_run0 : Option (Grid 12) := box27997_8_gram9_run0Rows.map Grid.ofRows
private theorem box27997_8_gram9_run0_eq : (box27997_8_gram8_left.bind (run row27997Orientation.signs 3 0x978387a3a3b8)) = box27997_8_gram9_run0 := by decide +kernel

private theorem box27997_8_gram9_run : box27997_8_gram8_left.bind (run row27997Orientation.signs 3 0x978387a3a3b8) = box27997_8_gram9_run0 :=
  box27997_8_gram9_run0_eq

private def box27997_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram9_run0 0 0 1 11 (109958926351526) false).map Grid.toRows)
private def box27997_8_gram9_left : Option (Grid 12) := box27997_8_gram9_leftRows.map Grid.ofRows
private theorem box27997_8_gram9_left_eq : splitChild? row27997Orientation.signs box27997_8_gram9_run0 0 0 1 11 (109958926351526) false = box27997_8_gram9_left := by decide +kernel

private def box27997_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram9_run0 0 0 1 11 (109958926351526) true).map Grid.toRows)
private def box27997_8_gram9_right : Option (Grid 12) := box27997_8_gram9_rightRows.map Grid.ofRows
private theorem box27997_8_gram9_right_eq : splitChild? row27997Orientation.signs box27997_8_gram9_run0 0 0 1 11 (109958926351526) true = box27997_8_gram9_right := by decide +kernel

private def box27997_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091))).map Grid.toRows)
private def box27997_8_gram10_run0 : Option (Grid 12) := box27997_8_gram10_run0Rows.map Grid.ofRows
private theorem box27997_8_gram10_run0_eq : (box27997_8_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091)) = box27997_8_gram10_run0 := by decide +kernel

private theorem box27997_8_gram10_run : box27997_8_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091) = box27997_8_gram10_run0 :=
  box27997_8_gram10_run0_eq

private def box27997_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram10_run0 0 0 3 11 (-91561698861648) false).map Grid.toRows)
private def box27997_8_gram10_left : Option (Grid 12) := box27997_8_gram10_leftRows.map Grid.ofRows
private theorem box27997_8_gram10_left_eq : splitChild? row27997Orientation.signs box27997_8_gram10_run0 0 0 3 11 (-91561698861648) false = box27997_8_gram10_left := by decide +kernel

private def box27997_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_8_gram10_run0 0 0 3 11 (-91561698861648) true).map Grid.toRows)
private def box27997_8_gram10_right : Option (Grid 12) := box27997_8_gram10_rightRows.map Grid.ofRows
private theorem box27997_8_gram10_right_eq : splitChild? row27997Orientation.signs box27997_8_gram10_run0 0 0 3 11 (-91561698861648) true = box27997_8_gram10_right := by decide +kernel

private def box27997_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram10_left.bind (run row27997Orientation.signs 32 0xb75075a885a787a575b3b793879397537032509195b075903270b7a875a887a597648793978376537053509195b0759075a86574976487a387937653509195b075906340a3b875a8976476b387939783ba53b091609185415341504195b09430b7a8b784976487a3879384939783908354b154b07640a3b863b460b498b3b493b083ba53))).map Grid.toRows)
private def box27997_8_gram11_run0 : Option (Grid 12) := box27997_8_gram11_run0Rows.map Grid.ofRows
private theorem box27997_8_gram11_run0_eq : (box27997_8_gram10_left.bind (run row27997Orientation.signs 32 0xb75075a885a787a575b3b793879397537032509195b075903270b7a875a887a597648793978376537053509195b0759075a86574976487a387937653509195b075906340a3b875a8976476b387939783ba53b091609185415341504195b09430b7a8b784976487a3879384939783908354b154b07640a3b863b460b498b3b493b083ba53)) = box27997_8_gram11_run0 := by decide +kernel

private def box27997_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram11_run0.bind (run row27997Orientation.signs 32 0xb75075a885a787a575b3b793879397537032509195b075903270b7a875a887a597648793978376537053509195b0759075a86574976487a387937653509195b075906340))).map Grid.toRows)
private def box27997_8_gram11_run32 : Option (Grid 12) := box27997_8_gram11_run32Rows.map Grid.ofRows
private theorem box27997_8_gram11_run32_eq : (box27997_8_gram11_run0.bind (run row27997Orientation.signs 32 0xb75075a885a787a575b3b793879397537032509195b075903270b7a875a887a597648793978376537053509195b0759075a86574976487a387937653509195b075906340)) = box27997_8_gram11_run32 := by decide +kernel

private def box27997_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram11_run32.bind (run row27997Orientation.signs 2 0xb75075a8))).map Grid.toRows)
private def box27997_8_gram11_run64 : Option (Grid 12) := box27997_8_gram11_run64Rows.map Grid.ofRows
private theorem box27997_8_gram11_run64_eq : (box27997_8_gram11_run32.bind (run row27997Orientation.signs 2 0xb75075a8)) = box27997_8_gram11_run64 := by decide +kernel

private theorem box27997_8_gram11_run : box27997_8_gram10_left.bind (run row27997Orientation.signs 66 0xb75075a885a787a575b3b793879397537032509195b075903270b7a875a887a597648793978376537053509195b0759075a86574976487a387937653509195b075906340a3b875a8976476b387939783ba53b091609185415341504195b09430b7a8b784976487a3879384939783908354b154b07640a3b863b460b498b3b493b083ba53) = box27997_8_gram11_run64 :=
  run_from_eq row27997Orientation.signs 32 34 0xb75075a885a787a575b3b793879397537032509195b075903270b7a875a887a597648793978376537053509195b0759075a86574976487a387937653509195b075906340a3b875a8976476b387939783ba53b091609185415341504195b09430b7a8b784976487a3879384939783908354b154b07640a3b863b460b498b3b493b083ba53 box27997_8_gram11_run0_eq (run_from_eq row27997Orientation.signs 32 2 0xb75075a885a787a575b3b793879397537032509195b075903270b7a875a887a597648793978376537053509195b0759075a86574976487a387937653509195b075906340 box27997_8_gram11_run32_eq (box27997_8_gram11_run64_eq))

def box27997_8_gram11 : Tree 12 := .close 66 0xb75075a885a787a575b3b793879397537032509195b075903270b7a875a887a597648793978376537053509195b0759075a86574976487a387937653509195b075906340a3b875a8976476b387939783ba53b091609185415341504195b09430b7a8b784976487a3879384939783908354b154b07640a3b863b460b498b3b493b083ba53
private theorem box27997_8_gram11_checked : box27997_8_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27997_8_gram11_run (by decide +kernel)

private def box27997_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram10_right.bind (run row27997Orientation.signs 32 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b975a887a560b4876476b3b053509195b0759075a8b7a587a563b46184876476b385b3b0537062b69186915091759085b953b9b7a5976476b3706295b0759063b9b7a563b460b4b784618497647653b053b69186916591509195b07590618497647653b05386915091854195b054b0759063b963b4976498b394b3b493b053b043))).map Grid.toRows)
private def box27997_8_gram12_run0 : Option (Grid 12) := box27997_8_gram12_run0Rows.map Grid.ofRows
private theorem box27997_8_gram12_run0_eq : (box27997_8_gram10_right.bind (run row27997Orientation.signs 32 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b975a887a560b4876476b3b053509195b0759075a8b7a587a563b46184876476b385b3b0537062b69186915091759085b953b9b7a5976476b3706295b0759063b9b7a563b460b4b784618497647653b053b69186916591509195b07590618497647653b05386915091854195b054b0759063b963b4976498b394b3b493b053b043)) = box27997_8_gram12_run0 := by decide +kernel

private def box27997_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram12_run0.bind (run row27997Orientation.signs 32 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b975a887a560b4876476b3b053509195b0759075a8b7a587a563b46184876476b385b3b0537062b69186915091759085b953b9b7a5976476b3706295b0759063b9))).map Grid.toRows)
private def box27997_8_gram12_run32 : Option (Grid 12) := box27997_8_gram12_run32Rows.map Grid.ofRows
private theorem box27997_8_gram12_run32_eq : (box27997_8_gram12_run0.bind (run row27997Orientation.signs 32 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b975a887a560b4876476b3b053509195b0759075a8b7a587a563b46184876476b385b3b0537062b69186915091759085b953b9b7a5976476b3706295b0759063b9)) = box27997_8_gram12_run32 := by decide +kernel

private def box27997_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram12_run32.bind (run row27997Orientation.signs 20 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b9))).map Grid.toRows)
private def box27997_8_gram12_run64 : Option (Grid 12) := box27997_8_gram12_run64Rows.map Grid.ofRows
private theorem box27997_8_gram12_run64_eq : (box27997_8_gram12_run32.bind (run row27997Orientation.signs 20 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b9)) = box27997_8_gram12_run64 := by decide +kernel

private theorem box27997_8_gram12_run : box27997_8_gram10_right.bind (run row27997Orientation.signs 84 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b975a887a560b4876476b3b053509195b0759075a8b7a587a563b46184876476b385b3b0537062b69186915091759085b953b9b7a5976476b3706295b0759063b9b7a563b460b4b784618497647653b053b69186916591509195b07590618497647653b05386915091854195b054b0759063b963b4976498b394b3b493b053b043) = box27997_8_gram12_run64 :=
  run_from_eq row27997Orientation.signs 32 52 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b975a887a560b4876476b3b053509195b0759075a8b7a587a563b46184876476b385b3b0537062b69186915091759085b953b9b7a5976476b3706295b0759063b9b7a563b460b4b784618497647653b053b69186916591509195b07590618497647653b05386915091854195b054b0759063b963b4976498b394b3b493b053b043 box27997_8_gram12_run0_eq (run_from_eq row27997Orientation.signs 32 20 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b975a887a560b4876476b3b053509195b0759075a8b7a587a563b46184876476b385b3b0537062b69186915091759085b953b9b7a5976476b3706295b0759063b9 box27997_8_gram12_run32_eq (box27997_8_gram12_run64_eq))

def box27997_8_gram12 : Tree 12 := .close 84 0xb75075a885a787a5876476b385b375b3b793b783b7539753b05370628691509195b0975085b953b975a887a560b4876476b3b053509195b0759075a8b7a587a563b46184876476b385b3b0537062b69186915091759085b953b9b7a5976476b3706295b0759063b9b7a563b460b4b784618497647653b053b69186916591509195b07590618497647653b05386915091854195b054b0759063b963b4976498b394b3b493b053b043
private theorem box27997_8_gram12_checked : box27997_8_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27997_8_gram12_run (by decide +kernel)

def box27997_8_gram10 : Tree 12 := .split 9 0x65b165915091b481b451549395b1b691b091 3 11 (-91561698861648) box27997_8_gram11 box27997_8_gram12
private theorem box27997_8_gram10_checked : box27997_8_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_8_gram10_run box27997_8_gram10_left_eq box27997_8_gram10_right_eq box27997_8_gram11_checked box27997_8_gram12_checked

private def box27997_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a17486a1a6916591a48171a9a6b56184a6749764849395b165b1b69186916591a981a48198319431a9b8a1b591b5b19595b1ba81))).map Grid.toRows)
private def box27997_8_gram13_run0 : Option (Grid 12) := box27997_8_gram13_run0Rows.map Grid.ofRows
private theorem box27997_8_gram13_run0_eq : (box27997_8_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a17486a1a6916591a48171a9a6b56184a6749764849395b165b1b69186916591a981a48198319431a9b8a1b591b5b19595b1ba81)) = box27997_8_gram13_run0 := by decide +kernel

private theorem box27997_8_gram13_run : box27997_8_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a17486a1a6916591a48171a9a6b56184a6749764849395b165b1b69186916591a981a48198319431a9b8a1b591b5b19595b1ba81) = box27997_8_gram13_run0 :=
  box27997_8_gram13_run0_eq

def box27997_8_gram13 : Tree 12 := .close 29 0x61a56184a674a17486a1a6916591a48171a9a6b56184a6749764849395b165b1b69186916591a981a48198319431a9b8a1b591b5b19595b1ba81
private theorem box27997_8_gram13_checked : box27997_8_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_8_gram13_run (by decide +kernel)

def box27997_8_gram9 : Tree 12 := .split 3 0x978387a3a3b8 1 11 (109958926351526) box27997_8_gram10 box27997_8_gram13
private theorem box27997_8_gram9_checked : box27997_8_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_8_gram9_run box27997_8_gram9_left_eq box27997_8_gram9_right_eq box27997_8_gram10_checked box27997_8_gram13_checked

private def box27997_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram8_right.bind (run row27997Orientation.signs 32 0x924042a7a486a672a6918691a291926142902190a9b8a1b5ba81926121907640b19898b3609192612190b398618498b3869192612160a698b3986184608498b38691a9b8b39898b3))).map Grid.toRows)
private def box27997_8_gram14_run0 : Option (Grid 12) := box27997_8_gram14_run0Rows.map Grid.ofRows
private theorem box27997_8_gram14_run0_eq : (box27997_8_gram8_right.bind (run row27997Orientation.signs 32 0x924042a7a486a672a6918691a291926142902190a9b8a1b5ba81926121907640b19898b3609192612190b398618498b3869192612160a698b3986184608498b38691a9b8b39898b3)) = box27997_8_gram14_run0 := by decide +kernel

private def box27997_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_8_gram14_run0.bind (run row27997Orientation.signs 4 0x924042a7a486a672))).map Grid.toRows)
private def box27997_8_gram14_run32 : Option (Grid 12) := box27997_8_gram14_run32Rows.map Grid.ofRows
private theorem box27997_8_gram14_run32_eq : (box27997_8_gram14_run0.bind (run row27997Orientation.signs 4 0x924042a7a486a672)) = box27997_8_gram14_run32 := by decide +kernel

private theorem box27997_8_gram14_run : box27997_8_gram8_right.bind (run row27997Orientation.signs 36 0x924042a7a486a672a6918691a291926142902190a9b8a1b5ba81926121907640b19898b3609192612190b398618498b3869192612160a698b3986184608498b38691a9b8b39898b3) = box27997_8_gram14_run32 :=
  run_from_eq row27997Orientation.signs 32 4 0x924042a7a486a672a6918691a291926142902190a9b8a1b5ba81926121907640b19898b3609192612190b398618498b3869192612160a698b3986184608498b38691a9b8b39898b3 box27997_8_gram14_run0_eq (box27997_8_gram14_run32_eq)

def box27997_8_gram14 : Tree 12 := .close 36 0x924042a7a486a672a6918691a291926142902190a9b8a1b5ba81926121907640b19898b3609192612190b398618498b3869192612160a698b3986184608498b38691a9b8b39898b3
private theorem box27997_8_gram14_checked : box27997_8_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_8_gram14_run (by decide +kernel)

def box27997_8_gram8 : Tree 12 := .split 2 0xb195ba81 3 11 (-68451477373796) box27997_8_gram9 box27997_8_gram14
private theorem box27997_8_gram8_checked : box27997_8_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_8_gram8_run box27997_8_gram8_left_eq box27997_8_gram8_right_eq box27997_8_gram9_checked box27997_8_gram14_checked

def box27997_8_gram6 : Tree 12 := .split 0 0x0 1 11 (82906197983937) box27997_8_gram7 box27997_8_gram8
private theorem box27997_8_gram6_checked : box27997_8_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_8_gram6_run box27997_8_gram6_left_eq box27997_8_gram6_right_eq box27997_8_gram7_checked box27997_8_gram8_checked

def box27997_8_gram0 : Tree 12 := .split 13 0x97647032327076406340a073a953703286916391609132708640 3 11 (-114671920349500) box27997_8_gram1 box27997_8_gram6
private theorem box27997_8_gram0_checked : box27997_8_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_8_start = true :=
  Tree.checkToFrom_split_eq box27997_8_gram0_run box27997_8_gram0_left_eq box27997_8_gram0_right_eq box27997_8_gram1_checked box27997_8_gram6_checked

def box27997_8 : CoherenceTree 12 := .box box27997_8_gram0

theorem box27997_8_checked : box27997_8.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27997_8_gram0)
    box27997_8_start_eq box27997_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
