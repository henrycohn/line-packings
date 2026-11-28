module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27997_9_start : Option (Grid 12) := box27997_9_startRows.map Grid.ofRows
private theorem box27997_9_start_eq : (some (angleStart row27997Pattern row27997Cuts (207112806300908, 207482242207841))) = box27997_9_start := by decide +kernel

private def box27997_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_start.bind (run row27997Orientation.signs 9 0x703232709764703286916391864076406340))).map Grid.toRows)
private def box27997_9_gram0_run0 : Option (Grid 12) := box27997_9_gram0_run0Rows.map Grid.ofRows
private theorem box27997_9_gram0_run0_eq : (box27997_9_start.bind (run row27997Orientation.signs 9 0x703232709764703286916391864076406340)) = box27997_9_gram0_run0 := by decide +kernel

private theorem box27997_9_gram0_run : box27997_9_start.bind (run row27997Orientation.signs 9 0x703232709764703286916391864076406340) = box27997_9_gram0_run0 :=
  box27997_9_gram0_run0_eq

private def box27997_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram0_run0 0 0 3 11 (-115399824534878) false).map Grid.toRows)
private def box27997_9_gram0_left : Option (Grid 12) := box27997_9_gram0_leftRows.map Grid.ofRows
private theorem box27997_9_gram0_left_eq : splitChild? row27997Orientation.signs box27997_9_gram0_run0 0 0 3 11 (-115399824534878) false = box27997_9_gram0_left := by decide +kernel

private def box27997_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram0_run0 0 0 3 11 (-115399824534878) true).map Grid.toRows)
private def box27997_9_gram0_right : Option (Grid 12) := box27997_9_gram0_rightRows.map Grid.ofRows
private theorem box27997_9_gram0_right_eq : splitChild? row27997Orientation.signs box27997_9_gram0_run0 0 0 3 11 (-115399824534878) true = box27997_9_gram0_right := by decide +kernel

private def box27997_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53))).map Grid.toRows)
private def box27997_9_gram1_run0 : Option (Grid 12) := box27997_9_gram1_run0Rows.map Grid.ofRows
private theorem box27997_9_gram1_run0_eq : (box27997_9_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53)) = box27997_9_gram1_run0 := by decide +kernel

private theorem box27997_9_gram1_run : box27997_9_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53) = box27997_9_gram1_run0 :=
  box27997_9_gram1_run0_eq

private def box27997_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram1_run0 0 0 1 11 (79152835125527) false).map Grid.toRows)
private def box27997_9_gram1_left : Option (Grid 12) := box27997_9_gram1_leftRows.map Grid.ofRows
private theorem box27997_9_gram1_left_eq : splitChild? row27997Orientation.signs box27997_9_gram1_run0 0 0 1 11 (79152835125527) false = box27997_9_gram1_left := by decide +kernel

private def box27997_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram1_run0 0 0 1 11 (79152835125527) true).map Grid.toRows)
private def box27997_9_gram1_right : Option (Grid 12) := box27997_9_gram1_rightRows.map Grid.ofRows
private theorem box27997_9_gram1_right_eq : splitChild? row27997Orientation.signs box27997_9_gram1_run0 0 0 1 11 (79152835125527) true = box27997_9_gram1_right := by decide +kernel

private def box27997_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram1_left.bind (run row27997Orientation.signs 25 0x70646072706276b1b6916091b790714070b9b7a8b198b0987186b7846184b0848793849397839183908398b186b1b691b091))).map Grid.toRows)
private def box27997_9_gram2_run0 : Option (Grid 12) := box27997_9_gram2_run0Rows.map Grid.ofRows
private theorem box27997_9_gram2_run0_eq : (box27997_9_gram1_left.bind (run row27997Orientation.signs 25 0x70646072706276b1b6916091b790714070b9b7a8b198b0987186b7846184b0848793849397839183908398b186b1b691b091)) = box27997_9_gram2_run0 := by decide +kernel

private theorem box27997_9_gram2_run : box27997_9_gram1_left.bind (run row27997Orientation.signs 25 0x70646072706276b1b6916091b790714070b9b7a8b198b0987186b7846184b0848793849397839183908398b186b1b691b091) = box27997_9_gram2_run0 :=
  box27997_9_gram2_run0_eq

def box27997_9_gram2 : Tree 12 := .close 25 0x70646072706276b1b6916091b790714070b9b7a8b198b0987186b7846184b0848793849397839183908398b186b1b691b091
private theorem box27997_9_gram2_checked : box27997_9_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_9_gram2_run (by decide +kernel)

private def box27997_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram1_right.bind (run row27997Orientation.signs 3 0x71a575a3a1b5))).map Grid.toRows)
private def box27997_9_gram3_run0 : Option (Grid 12) := box27997_9_gram3_run0Rows.map Grid.ofRows
private theorem box27997_9_gram3_run0_eq : (box27997_9_gram1_right.bind (run row27997Orientation.signs 3 0x71a575a3a1b5)) = box27997_9_gram3_run0 := by decide +kernel

private theorem box27997_9_gram3_run : box27997_9_gram1_right.bind (run row27997Orientation.signs 3 0x71a575a3a1b5) = box27997_9_gram3_run0 :=
  box27997_9_gram3_run0_eq

private def box27997_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram3_run0 0 0 3 11 (-147739945463583) false).map Grid.toRows)
private def box27997_9_gram3_left : Option (Grid 12) := box27997_9_gram3_leftRows.map Grid.ofRows
private theorem box27997_9_gram3_left_eq : splitChild? row27997Orientation.signs box27997_9_gram3_run0 0 0 3 11 (-147739945463583) false = box27997_9_gram3_left := by decide +kernel

private def box27997_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram3_run0 0 0 3 11 (-147739945463583) true).map Grid.toRows)
private def box27997_9_gram3_right : Option (Grid 12) := box27997_9_gram3_rightRows.map Grid.ofRows
private theorem box27997_9_gram3_right_eq : splitChild? row27997Orientation.signs box27997_9_gram3_run0 0 0 3 11 (-147739945463583) true = box27997_9_gram3_right := by decide +kernel

private def box27997_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_9_gram4_run0 : Option (Grid 12) := box27997_9_gram4_run0Rows.map Grid.ofRows
private theorem box27997_9_gram4_run0_eq : (box27997_9_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_9_gram4_run0 := by decide +kernel

private theorem box27997_9_gram4_run : box27997_9_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_9_gram4_run0 :=
  box27997_9_gram4_run0_eq

def box27997_9_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_9_gram4_checked : box27997_9_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_9_gram4_run (by decide +kernel)

private def box27997_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram3_right.bind (run row27997Orientation.signs 16 0xb3979764b7939483769197b09430b7a8b784879397839083b04398b3b493b083))).map Grid.toRows)
private def box27997_9_gram5_run0 : Option (Grid 12) := box27997_9_gram5_run0Rows.map Grid.ofRows
private theorem box27997_9_gram5_run0_eq : (box27997_9_gram3_right.bind (run row27997Orientation.signs 16 0xb3979764b7939483769197b09430b7a8b784879397839083b04398b3b493b083)) = box27997_9_gram5_run0 := by decide +kernel

private theorem box27997_9_gram5_run : box27997_9_gram3_right.bind (run row27997Orientation.signs 16 0xb3979764b7939483769197b09430b7a8b784879397839083b04398b3b493b083) = box27997_9_gram5_run0 :=
  box27997_9_gram5_run0_eq

def box27997_9_gram5 : Tree 12 := .close 16 0xb3979764b7939483769197b09430b7a8b784879397839083b04398b3b493b083
private theorem box27997_9_gram5_checked : box27997_9_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_9_gram5_run (by decide +kernel)

def box27997_9_gram3 : Tree 12 := .split 3 0x71a575a3a1b5 3 11 (-147739945463583) box27997_9_gram4 box27997_9_gram5
private theorem box27997_9_gram3_checked : box27997_9_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_9_gram3_run box27997_9_gram3_left_eq box27997_9_gram3_right_eq box27997_9_gram4_checked box27997_9_gram5_checked

def box27997_9_gram1 : Tree 12 := .split 4 0x87a3a3b8b493ba53 1 11 (79152835125527) box27997_9_gram2 box27997_9_gram3
private theorem box27997_9_gram1_checked : box27997_9_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_9_gram1_run box27997_9_gram1_left_eq box27997_9_gram1_right_eq box27997_9_gram2_checked box27997_9_gram3_checked

private theorem box27997_9_gram6_run : box27997_9_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_9_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_9_gram0_right

private def box27997_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram0_right 0 0 1 11 (83496816938664) false).map Grid.toRows)
private def box27997_9_gram6_left : Option (Grid 12) := box27997_9_gram6_leftRows.map Grid.ofRows
private theorem box27997_9_gram6_left_eq : splitChild? row27997Orientation.signs box27997_9_gram0_right 0 0 1 11 (83496816938664) false = box27997_9_gram6_left := by decide +kernel

private def box27997_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram0_right 0 0 1 11 (83496816938664) true).map Grid.toRows)
private def box27997_9_gram6_right : Option (Grid 12) := box27997_9_gram6_rightRows.map Grid.ofRows
private theorem box27997_9_gram6_right_eq : splitChild? row27997Orientation.signs box27997_9_gram0_right 0 0 1 11 (83496816938664) true = box27997_9_gram6_right := by decide +kernel

private def box27997_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram6_left.bind (run row27997Orientation.signs 12 0xb031b143b043b481b430b410b498b398b093908398b1b091))).map Grid.toRows)
private def box27997_9_gram7_run0 : Option (Grid 12) := box27997_9_gram7_run0Rows.map Grid.ofRows
private theorem box27997_9_gram7_run0_eq : (box27997_9_gram6_left.bind (run row27997Orientation.signs 12 0xb031b143b043b481b430b410b498b398b093908398b1b091)) = box27997_9_gram7_run0 := by decide +kernel

private theorem box27997_9_gram7_run : box27997_9_gram6_left.bind (run row27997Orientation.signs 12 0xb031b143b043b481b430b410b498b398b093908398b1b091) = box27997_9_gram7_run0 :=
  box27997_9_gram7_run0_eq

def box27997_9_gram7 : Tree 12 := .close 12 0xb031b143b043b481b430b410b498b398b093908398b1b091
private theorem box27997_9_gram7_checked : box27997_9_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_9_gram7_run (by decide +kernel)

private def box27997_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram6_right.bind (run row27997Orientation.signs 4 0xb19595b1b195ba81))).map Grid.toRows)
private def box27997_9_gram8_run0 : Option (Grid 12) := box27997_9_gram8_run0Rows.map Grid.ofRows
private theorem box27997_9_gram8_run0_eq : (box27997_9_gram6_right.bind (run row27997Orientation.signs 4 0xb19595b1b195ba81)) = box27997_9_gram8_run0 := by decide +kernel

private theorem box27997_9_gram8_run : box27997_9_gram6_right.bind (run row27997Orientation.signs 4 0xb19595b1b195ba81) = box27997_9_gram8_run0 :=
  box27997_9_gram8_run0_eq

private def box27997_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram8_run0 0 0 3 11 (-69358615698396) false).map Grid.toRows)
private def box27997_9_gram8_left : Option (Grid 12) := box27997_9_gram8_leftRows.map Grid.ofRows
private theorem box27997_9_gram8_left_eq : splitChild? row27997Orientation.signs box27997_9_gram8_run0 0 0 3 11 (-69358615698396) false = box27997_9_gram8_left := by decide +kernel

private def box27997_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram8_run0 0 0 3 11 (-69358615698396) true).map Grid.toRows)
private def box27997_9_gram8_right : Option (Grid 12) := box27997_9_gram8_rightRows.map Grid.ofRows
private theorem box27997_9_gram8_right_eq : splitChild? row27997Orientation.signs box27997_9_gram8_run0 0 0 3 11 (-69358615698396) true = box27997_9_gram8_right := by decide +kernel

private def box27997_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram8_left.bind (run row27997Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27997_9_gram9_run0 : Option (Grid 12) := box27997_9_gram9_run0Rows.map Grid.ofRows
private theorem box27997_9_gram9_run0_eq : (box27997_9_gram8_left.bind (run row27997Orientation.signs 1 0x9783)) = box27997_9_gram9_run0 := by decide +kernel

private theorem box27997_9_gram9_run : box27997_9_gram8_left.bind (run row27997Orientation.signs 1 0x9783) = box27997_9_gram9_run0 :=
  box27997_9_gram9_run0_eq

private def box27997_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram9_run0 0 0 1 11 (110138984608263) false).map Grid.toRows)
private def box27997_9_gram9_left : Option (Grid 12) := box27997_9_gram9_leftRows.map Grid.ofRows
private theorem box27997_9_gram9_left_eq : splitChild? row27997Orientation.signs box27997_9_gram9_run0 0 0 1 11 (110138984608263) false = box27997_9_gram9_left := by decide +kernel

private def box27997_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram9_run0 0 0 1 11 (110138984608263) true).map Grid.toRows)
private def box27997_9_gram9_right : Option (Grid 12) := box27997_9_gram9_rightRows.map Grid.ofRows
private theorem box27997_9_gram9_right_eq : splitChild? row27997Orientation.signs box27997_9_gram9_run0 0 0 1 11 (110138984608263) true = box27997_9_gram9_right := by decide +kernel

private def box27997_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091))).map Grid.toRows)
private def box27997_9_gram10_run0 : Option (Grid 12) := box27997_9_gram10_run0Rows.map Grid.ofRows
private theorem box27997_9_gram10_run0_eq : (box27997_9_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091)) = box27997_9_gram10_run0 := by decide +kernel

private theorem box27997_9_gram10_run : box27997_9_gram9_left.bind (run row27997Orientation.signs 9 0x65b165915091b481b451549395b1b691b091) = box27997_9_gram10_run0 :=
  box27997_9_gram10_run0_eq

private def box27997_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram10_run0 0 0 3 11 (-92379220116637) false).map Grid.toRows)
private def box27997_9_gram10_left : Option (Grid 12) := box27997_9_gram10_leftRows.map Grid.ofRows
private theorem box27997_9_gram10_left_eq : splitChild? row27997Orientation.signs box27997_9_gram10_run0 0 0 3 11 (-92379220116637) false = box27997_9_gram10_left := by decide +kernel

private def box27997_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram10_run0 0 0 3 11 (-92379220116637) true).map Grid.toRows)
private def box27997_9_gram10_right : Option (Grid 12) := box27997_9_gram10_rightRows.map Grid.ofRows
private theorem box27997_9_gram10_right_eq : splitChild? row27997Orientation.signs box27997_9_gram10_run0 0 0 3 11 (-92379220116637) true = box27997_9_gram10_right := by decide +kernel

private def box27997_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram10_left.bind (run row27997Orientation.signs 32 0x75a887a587939783759075a887a5976487937653759075a8b784657497648793765375a86574976487937653759075a8657497648793765375a8657497648793978376536574976487a3765395b07590a9b8a3b875a88793ba5385415341504195b0976454b154b0764063409783b09160915091b481943087a384939083a3b8a1b598b3b493b083ba53))).map Grid.toRows)
private def box27997_9_gram11_run0 : Option (Grid 12) := box27997_9_gram11_run0Rows.map Grid.ofRows
private theorem box27997_9_gram11_run0_eq : (box27997_9_gram10_left.bind (run row27997Orientation.signs 32 0x75a887a587939783759075a887a5976487937653759075a8b784657497648793765375a86574976487937653759075a8657497648793765375a8657497648793978376536574976487a3765395b07590a9b8a3b875a88793ba5385415341504195b0976454b154b0764063409783b09160915091b481943087a384939083a3b8a1b598b3b493b083ba53)) = box27997_9_gram11_run0 := by decide +kernel

private def box27997_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram11_run0.bind (run row27997Orientation.signs 32 0x75a887a587939783759075a887a5976487937653759075a8b784657497648793765375a86574976487937653759075a8657497648793765375a8657497648793978376536574976487a3))).map Grid.toRows)
private def box27997_9_gram11_run32 : Option (Grid 12) := box27997_9_gram11_run32Rows.map Grid.ofRows
private theorem box27997_9_gram11_run32_eq : (box27997_9_gram11_run0.bind (run row27997Orientation.signs 32 0x75a887a587939783759075a887a5976487937653759075a8b784657497648793765375a86574976487937653759075a8657497648793765375a8657497648793978376536574976487a3)) = box27997_9_gram11_run32 := by decide +kernel

private def box27997_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram11_run32.bind (run row27997Orientation.signs 5 0x75a887a5879397837590))).map Grid.toRows)
private def box27997_9_gram11_run64 : Option (Grid 12) := box27997_9_gram11_run64Rows.map Grid.ofRows
private theorem box27997_9_gram11_run64_eq : (box27997_9_gram11_run32.bind (run row27997Orientation.signs 5 0x75a887a5879397837590)) = box27997_9_gram11_run64 := by decide +kernel

private theorem box27997_9_gram11_run : box27997_9_gram10_left.bind (run row27997Orientation.signs 69 0x75a887a587939783759075a887a5976487937653759075a8b784657497648793765375a86574976487937653759075a8657497648793765375a8657497648793978376536574976487a3765395b07590a9b8a3b875a88793ba5385415341504195b0976454b154b0764063409783b09160915091b481943087a384939083a3b8a1b598b3b493b083ba53) = box27997_9_gram11_run64 :=
  run_from_eq row27997Orientation.signs 32 37 0x75a887a587939783759075a887a5976487937653759075a8b784657497648793765375a86574976487937653759075a8657497648793765375a8657497648793978376536574976487a3765395b07590a9b8a3b875a88793ba5385415341504195b0976454b154b0764063409783b09160915091b481943087a384939083a3b8a1b598b3b493b083ba53 box27997_9_gram11_run0_eq (run_from_eq row27997Orientation.signs 32 5 0x75a887a587939783759075a887a5976487937653759075a8b784657497648793765375a86574976487937653759075a8657497648793765375a8657497648793978376536574976487a3 box27997_9_gram11_run32_eq (box27997_9_gram11_run64_eq))

private def box27997_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram11_run64 0 0 1 11 (96817900773463) false).map Grid.toRows)
private def box27997_9_gram11_left : Option (Grid 12) := box27997_9_gram11_leftRows.map Grid.ofRows
private theorem box27997_9_gram11_left_eq : splitChild? row27997Orientation.signs box27997_9_gram11_run64 0 0 1 11 (96817900773463) false = box27997_9_gram11_left := by decide +kernel

private def box27997_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram11_run64 0 0 1 11 (96817900773463) true).map Grid.toRows)
private def box27997_9_gram11_right : Option (Grid 12) := box27997_9_gram11_rightRows.map Grid.ofRows
private theorem box27997_9_gram11_right_eq : splitChild? row27997Orientation.signs box27997_9_gram11_run64 0 0 1 11 (96817900773463) true = box27997_9_gram11_right := by decide +kernel

private def box27997_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram11_left.bind (run row27997Orientation.signs 16 0xb1a7a19771b5b7a571b4b7649764715494b3b7937593975395b154b1b691b481))).map Grid.toRows)
private def box27997_9_gram12_run0 : Option (Grid 12) := box27997_9_gram12_run0Rows.map Grid.ofRows
private theorem box27997_9_gram12_run0_eq : (box27997_9_gram11_left.bind (run row27997Orientation.signs 16 0xb1a7a19771b5b7a571b4b7649764715494b3b7937593975395b154b1b691b481)) = box27997_9_gram12_run0 := by decide +kernel

private theorem box27997_9_gram12_run : box27997_9_gram11_left.bind (run row27997Orientation.signs 16 0xb1a7a19771b5b7a571b4b7649764715494b3b7937593975395b154b1b691b481) = box27997_9_gram12_run0 :=
  box27997_9_gram12_run0_eq

def box27997_9_gram12 : Tree 12 := .close 16 0xb1a7a19771b5b7a571b4b7649764715494b3b7937593975395b154b1b691b481
private theorem box27997_9_gram12_checked : box27997_9_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27997_9_gram12_run (by decide +kernel)

private def box27997_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram11_right.bind (run row27997Orientation.signs 19 0xb753534173b9b7a875a885a787a5976494b3b793879375939753765395b185b154b1ba81b451))).map Grid.toRows)
private def box27997_9_gram13_run0 : Option (Grid 12) := box27997_9_gram13_run0Rows.map Grid.ofRows
private theorem box27997_9_gram13_run0_eq : (box27997_9_gram11_right.bind (run row27997Orientation.signs 19 0xb753534173b9b7a875a885a787a5976494b3b793879375939753765395b185b154b1ba81b451)) = box27997_9_gram13_run0 := by decide +kernel

private theorem box27997_9_gram13_run : box27997_9_gram11_right.bind (run row27997Orientation.signs 19 0xb753534173b9b7a875a885a787a5976494b3b793879375939753765395b185b154b1ba81b451) = box27997_9_gram13_run0 :=
  box27997_9_gram13_run0_eq

def box27997_9_gram13 : Tree 12 := .close 19 0xb753534173b9b7a875a885a787a5976494b3b793879375939753765395b185b154b1ba81b451
private theorem box27997_9_gram13_checked : box27997_9_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27997_9_gram13_run (by decide +kernel)

def box27997_9_gram11 : Tree 12 := .split 69 0x75a887a587939783759075a887a5976487937653759075a8b784657497648793765375a86574976487937653759075a8657497648793765375a8657497648793978376536574976487a3765395b07590a9b8a3b875a88793ba5385415341504195b0976454b154b0764063409783b09160915091b481943087a384939083a3b8a1b598b3b493b083ba53 1 11 (96817900773463) box27997_9_gram12 box27997_9_gram13
private theorem box27997_9_gram11_checked : box27997_9_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27997_9_gram11_run box27997_9_gram11_left_eq box27997_9_gram11_right_eq box27997_9_gram12_checked box27997_9_gram13_checked

private def box27997_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram10_right.bind (run row27997Orientation.signs 8 0x63b461848691854154b098b3b493b043))).map Grid.toRows)
private def box27997_9_gram14_run0 : Option (Grid 12) := box27997_9_gram14_run0Rows.map Grid.ofRows
private theorem box27997_9_gram14_run0_eq : (box27997_9_gram10_right.bind (run row27997Orientation.signs 8 0x63b461848691854154b098b3b493b043)) = box27997_9_gram14_run0 := by decide +kernel

private theorem box27997_9_gram14_run : box27997_9_gram10_right.bind (run row27997Orientation.signs 8 0x63b461848691854154b098b3b493b043) = box27997_9_gram14_run0 :=
  box27997_9_gram14_run0_eq

private def box27997_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram14_run0 0 0 1 11 (96817900773463) false).map Grid.toRows)
private def box27997_9_gram14_left : Option (Grid 12) := box27997_9_gram14_leftRows.map Grid.ofRows
private theorem box27997_9_gram14_left_eq : splitChild? row27997Orientation.signs box27997_9_gram14_run0 0 0 1 11 (96817900773463) false = box27997_9_gram14_left := by decide +kernel

private def box27997_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_9_gram14_run0 0 0 1 11 (96817900773463) true).map Grid.toRows)
private def box27997_9_gram14_right : Option (Grid 12) := box27997_9_gram14_rightRows.map Grid.ofRows
private theorem box27997_9_gram14_right_eq : splitChild? row27997Orientation.signs box27997_9_gram14_run0 0 0 1 11 (96817900773463) true = box27997_9_gram14_right := by decide +kernel

private def box27997_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram14_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_9_gram15_run0 : Option (Grid 12) := box27997_9_gram15_run0Rows.map Grid.ofRows
private theorem box27997_9_gram15_run0_eq : (box27997_9_gram14_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_9_gram15_run0 := by decide +kernel

private theorem box27997_9_gram15_run : box27997_9_gram14_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_9_gram15_run0 :=
  box27997_9_gram15_run0_eq

def box27997_9_gram15 : Tree 12 := .close 1 0xb031
private theorem box27997_9_gram15_checked : box27997_9_gram15.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27997_9_gram15_run (by decide +kernel)

private def box27997_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram14_right.bind (run row27997Orientation.signs 32 0xb07676b470b4b674b074b75370627590b760b430b7a875a887a560b4b7849764876485b375637653b053706295b165b150b1b6918691b09160915341759085b963b991b563b460b4657494b37653b05395b165b154b150b1b691b4517590))).map Grid.toRows)
private def box27997_9_gram16_run0 : Option (Grid 12) := box27997_9_gram16_run0Rows.map Grid.ofRows
private theorem box27997_9_gram16_run0_eq : (box27997_9_gram14_right.bind (run row27997Orientation.signs 32 0xb07676b470b4b674b074b75370627590b760b430b7a875a887a560b4b7849764876485b375637653b053706295b165b150b1b6918691b09160915341759085b963b991b563b460b4657494b37653b05395b165b154b150b1b691b4517590)) = box27997_9_gram16_run0 := by decide +kernel

private def box27997_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram16_run0.bind (run row27997Orientation.signs 15 0xb07676b470b4b674b074b75370627590b760b430b7a875a887a560b4b784))).map Grid.toRows)
private def box27997_9_gram16_run32 : Option (Grid 12) := box27997_9_gram16_run32Rows.map Grid.ofRows
private theorem box27997_9_gram16_run32_eq : (box27997_9_gram16_run0.bind (run row27997Orientation.signs 15 0xb07676b470b4b674b074b75370627590b760b430b7a875a887a560b4b784)) = box27997_9_gram16_run32 := by decide +kernel

private theorem box27997_9_gram16_run : box27997_9_gram14_right.bind (run row27997Orientation.signs 47 0xb07676b470b4b674b074b75370627590b760b430b7a875a887a560b4b7849764876485b375637653b053706295b165b150b1b6918691b09160915341759085b963b991b563b460b4657494b37653b05395b165b154b150b1b691b4517590) = box27997_9_gram16_run32 :=
  run_from_eq row27997Orientation.signs 32 15 0xb07676b470b4b674b074b75370627590b760b430b7a875a887a560b4b7849764876485b375637653b053706295b165b150b1b6918691b09160915341759085b963b991b563b460b4657494b37653b05395b165b154b150b1b691b4517590 box27997_9_gram16_run0_eq (box27997_9_gram16_run32_eq)

def box27997_9_gram16 : Tree 12 := .close 47 0xb07676b470b4b674b074b75370627590b760b430b7a875a887a560b4b7849764876485b375637653b053706295b165b150b1b6918691b09160915341759085b963b991b563b460b4657494b37653b05395b165b154b150b1b691b4517590
private theorem box27997_9_gram16_checked : box27997_9_gram16.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27997_9_gram16_run (by decide +kernel)

def box27997_9_gram14 : Tree 12 := .split 8 0x63b461848691854154b098b3b493b043 1 11 (96817900773463) box27997_9_gram15 box27997_9_gram16
private theorem box27997_9_gram14_checked : box27997_9_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27997_9_gram14_run box27997_9_gram14_left_eq box27997_9_gram14_right_eq box27997_9_gram15_checked box27997_9_gram16_checked

def box27997_9_gram10 : Tree 12 := .split 9 0x65b165915091b481b451549395b1b691b091 3 11 (-92379220116637) box27997_9_gram11 box27997_9_gram14
private theorem box27997_9_gram10_checked : box27997_9_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_9_gram10_run box27997_9_gram10_left_eq box27997_9_gram10_right_eq box27997_9_gram11_checked box27997_9_gram14_checked

private def box27997_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a174a49386a1a6918691a481a96171a9a6b5a6749764849365b1b6916591a981a481a9319431a9b8a3b8a1b591b5b19595b1ba81))).map Grid.toRows)
private def box27997_9_gram17_run0 : Option (Grid 12) := box27997_9_gram17_run0Rows.map Grid.ofRows
private theorem box27997_9_gram17_run0_eq : (box27997_9_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a174a49386a1a6918691a481a96171a9a6b5a6749764849365b1b6916591a981a481a9319431a9b8a3b8a1b591b5b19595b1ba81)) = box27997_9_gram17_run0 := by decide +kernel

private theorem box27997_9_gram17_run : box27997_9_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a174a49386a1a6918691a481a96171a9a6b5a6749764849365b1b6916591a981a481a9319431a9b8a3b8a1b591b5b19595b1ba81) = box27997_9_gram17_run0 :=
  box27997_9_gram17_run0_eq

def box27997_9_gram17 : Tree 12 := .close 29 0x61a56184a674a174a49386a1a6918691a481a96171a9a6b5a6749764849365b1b6916591a981a481a9319431a9b8a3b8a1b591b5b19595b1ba81
private theorem box27997_9_gram17_checked : box27997_9_gram17.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_9_gram17_run (by decide +kernel)

def box27997_9_gram9 : Tree 12 := .split 1 0x9783 1 11 (110138984608263) box27997_9_gram10 box27997_9_gram17
private theorem box27997_9_gram9_checked : box27997_9_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_9_gram9_run box27997_9_gram9_left_eq box27997_9_gram9_right_eq box27997_9_gram10_checked box27997_9_gram17_checked

private def box27997_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram8_right.bind (run row27997Orientation.signs 32 0x9240942042a7a4869083a672a6918691a291926121907640a9b8a1b56184608498b380b3b05350b18691ba8192612190b398b19898b3b08392612190b398618498b3869192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093))).map Grid.toRows)
private def box27997_9_gram18_run0 : Option (Grid 12) := box27997_9_gram18_run0Rows.map Grid.ofRows
private theorem box27997_9_gram18_run0_eq : (box27997_9_gram8_right.bind (run row27997Orientation.signs 32 0x9240942042a7a4869083a672a6918691a291926121907640a9b8a1b56184608498b380b3b05350b18691ba8192612190b398b19898b3b08392612190b398618498b3869192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093)) = box27997_9_gram18_run0 := by decide +kernel

private def box27997_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_9_gram18_run0.bind (run row27997Orientation.signs 18 0x9240942042a7a4869083a672a6918691a291926121907640a9b8a1b56184608498b380b3))).map Grid.toRows)
private def box27997_9_gram18_run32 : Option (Grid 12) := box27997_9_gram18_run32Rows.map Grid.ofRows
private theorem box27997_9_gram18_run32_eq : (box27997_9_gram18_run0.bind (run row27997Orientation.signs 18 0x9240942042a7a4869083a672a6918691a291926121907640a9b8a1b56184608498b380b3)) = box27997_9_gram18_run32 := by decide +kernel

private theorem box27997_9_gram18_run : box27997_9_gram8_right.bind (run row27997Orientation.signs 50 0x9240942042a7a4869083a672a6918691a291926121907640a9b8a1b56184608498b380b3b05350b18691ba8192612190b398b19898b3b08392612190b398618498b3869192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093) = box27997_9_gram18_run32 :=
  run_from_eq row27997Orientation.signs 32 18 0x9240942042a7a4869083a672a6918691a291926121907640a9b8a1b56184608498b380b3b05350b18691ba8192612190b398b19898b3b08392612190b398618498b3869192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093 box27997_9_gram18_run0_eq (box27997_9_gram18_run32_eq)

def box27997_9_gram18 : Tree 12 := .close 50 0x9240942042a7a4869083a672a6918691a291926121907640a9b8a1b56184608498b380b3b05350b18691ba8192612190b398b19898b3b08392612190b398618498b3869192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093
private theorem box27997_9_gram18_checked : box27997_9_gram18.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_9_gram18_run (by decide +kernel)

def box27997_9_gram8 : Tree 12 := .split 4 0xb19595b1b195ba81 3 11 (-69358615698396) box27997_9_gram9 box27997_9_gram18
private theorem box27997_9_gram8_checked : box27997_9_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_9_gram8_run box27997_9_gram8_left_eq box27997_9_gram8_right_eq box27997_9_gram9_checked box27997_9_gram18_checked

def box27997_9_gram6 : Tree 12 := .split 0 0x0 1 11 (83496816938664) box27997_9_gram7 box27997_9_gram8
private theorem box27997_9_gram6_checked : box27997_9_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_9_gram6_run box27997_9_gram6_left_eq box27997_9_gram6_right_eq box27997_9_gram7_checked box27997_9_gram8_checked

def box27997_9_gram0 : Tree 12 := .split 9 0x703232709764703286916391864076406340 3 11 (-115399824534878) box27997_9_gram1 box27997_9_gram6
private theorem box27997_9_gram0_checked : box27997_9_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_9_start = true :=
  Tree.checkToFrom_split_eq box27997_9_gram0_run box27997_9_gram0_left_eq box27997_9_gram0_right_eq box27997_9_gram1_checked box27997_9_gram6_checked

def box27997_9 : CoherenceTree 12 := .box box27997_9_gram0

theorem box27997_9_checked : box27997_9.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27997_9_gram0)
    box27997_9_start_eq box27997_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
