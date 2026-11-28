module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box28022_9_start : Option (Grid 12) := box28022_9_startRows.map Grid.ofRows
private theorem box28022_9_start_eq : (some (angleStart row28022Pattern row28022Cuts (207112806300908, 207482242207841))) = box28022_9_start := by decide +kernel

private def box28022_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_start.bind (run row28022Orientation.signs 3 0x6340a153a043))).map Grid.toRows)
private def box28022_9_gram0_run0 : Option (Grid 12) := box28022_9_gram0_run0Rows.map Grid.ofRows
private theorem box28022_9_gram0_run0_eq : (box28022_9_start.bind (run row28022Orientation.signs 3 0x6340a153a043)) = box28022_9_gram0_run0 := by decide +kernel

private theorem box28022_9_gram0_run : box28022_9_start.bind (run row28022Orientation.signs 3 0x6340a153a043) = box28022_9_gram0_run0 :=
  box28022_9_gram0_run0_eq

private def box28022_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram0_run0 0 0 3 11 (-115399824534878) false).map Grid.toRows)
private def box28022_9_gram0_left : Option (Grid 12) := box28022_9_gram0_leftRows.map Grid.ofRows
private theorem box28022_9_gram0_left_eq : splitChild? row28022Orientation.signs box28022_9_gram0_run0 0 0 3 11 (-115399824534878) false = box28022_9_gram0_left := by decide +kernel

private def box28022_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram0_run0 0 0 3 11 (-115399824534878) true).map Grid.toRows)
private def box28022_9_gram0_right : Option (Grid 12) := box28022_9_gram0_rightRows.map Grid.ofRows
private theorem box28022_9_gram0_right_eq : splitChild? row28022Orientation.signs box28022_9_gram0_run0 0 0 3 11 (-115399824534878) true = box28022_9_gram0_right := by decide +kernel

private def box28022_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_9_gram1_run0 : Option (Grid 12) := box28022_9_gram1_run0Rows.map Grid.ofRows
private theorem box28022_9_gram1_run0_eq : (box28022_9_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_9_gram1_run0 := by decide +kernel

private theorem box28022_9_gram1_run : box28022_9_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_9_gram1_run0 :=
  box28022_9_gram1_run0_eq

private def box28022_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram1_run0 0 0 1 11 (79152835125527) false).map Grid.toRows)
private def box28022_9_gram1_left : Option (Grid 12) := box28022_9_gram1_leftRows.map Grid.ofRows
private theorem box28022_9_gram1_left_eq : splitChild? row28022Orientation.signs box28022_9_gram1_run0 0 0 1 11 (79152835125527) false = box28022_9_gram1_left := by decide +kernel

private def box28022_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram1_run0 0 0 1 11 (79152835125527) true).map Grid.toRows)
private def box28022_9_gram1_right : Option (Grid 12) := box28022_9_gram1_rightRows.map Grid.ofRows
private theorem box28022_9_gram1_right_eq : splitChild? row28022Orientation.signs box28022_9_gram1_run0 0 0 1 11 (79152835125527) true = box28022_9_gram1_right := by decide +kernel

private def box28022_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram1_left.bind (run row28022Orientation.signs 23 0x9062928182612190926060b4b0849083b691869180916091b481b490b198b098b084849381939183908398b1b091))).map Grid.toRows)
private def box28022_9_gram2_run0 : Option (Grid 12) := box28022_9_gram2_run0Rows.map Grid.ofRows
private theorem box28022_9_gram2_run0_eq : (box28022_9_gram1_left.bind (run row28022Orientation.signs 23 0x9062928182612190926060b4b0849083b691869180916091b481b490b198b098b084849381939183908398b1b091)) = box28022_9_gram2_run0 := by decide +kernel

private theorem box28022_9_gram2_run : box28022_9_gram1_left.bind (run row28022Orientation.signs 23 0x9062928182612190926060b4b0849083b691869180916091b481b490b198b098b084849381939183908398b1b091) = box28022_9_gram2_run0 :=
  box28022_9_gram2_run0_eq

def box28022_9_gram2 : Tree 12 := .close 23 0x9062928182612190926060b4b0849083b691869180916091b481b490b198b098b084849381939183908398b1b091
private theorem box28022_9_gram2_checked : box28022_9_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_9_gram2_run (by decide +kernel)

private theorem box28022_9_gram3_run : box28022_9_gram1_right.bind (run row28022Orientation.signs 0 0x0) = box28022_9_gram1_right :=
  run_from_zero row28022Orientation.signs 0 box28022_9_gram1_right

private def box28022_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram1_right 0 0 3 11 (-147739945463583) false).map Grid.toRows)
private def box28022_9_gram3_left : Option (Grid 12) := box28022_9_gram3_leftRows.map Grid.ofRows
private theorem box28022_9_gram3_left_eq : splitChild? row28022Orientation.signs box28022_9_gram1_right 0 0 3 11 (-147739945463583) false = box28022_9_gram3_left := by decide +kernel

private def box28022_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram1_right 0 0 3 11 (-147739945463583) true).map Grid.toRows)
private def box28022_9_gram3_right : Option (Grid 12) := box28022_9_gram3_rightRows.map Grid.ofRows
private theorem box28022_9_gram3_right_eq : splitChild? row28022Orientation.signs box28022_9_gram1_right 0 0 3 11 (-147739945463583) true = box28022_9_gram3_right := by decide +kernel

private def box28022_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_9_gram4_run0 : Option (Grid 12) := box28022_9_gram4_run0Rows.map Grid.ofRows
private theorem box28022_9_gram4_run0_eq : (box28022_9_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_9_gram4_run0 := by decide +kernel

private theorem box28022_9_gram4_run : box28022_9_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_9_gram4_run0 :=
  box28022_9_gram4_run0_eq

def box28022_9_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_9_gram4_checked : box28022_9_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_9_gram4_run (by decide +kernel)

private def box28022_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram3_right.bind (run row28022Orientation.signs 32 0xa321a2902190a920321021a9a287a1b5a964a893a65365919261826195b0ba902190a94065a46184a964a653a0538691659163915091926195b054b0219091435091926195b021606394618481939483914350b186916091943061848493b193819391839083b043869198b3b493b083))).map Grid.toRows)
private def box28022_9_gram5_run0 : Option (Grid 12) := box28022_9_gram5_run0Rows.map Grid.ofRows
private theorem box28022_9_gram5_run0_eq : (box28022_9_gram3_right.bind (run row28022Orientation.signs 32 0xa321a2902190a920321021a9a287a1b5a964a893a65365919261826195b0ba902190a94065a46184a964a653a0538691659163915091926195b054b0219091435091926195b021606394618481939483914350b186916091943061848493b193819391839083b043869198b3b493b083)) = box28022_9_gram5_run0 := by decide +kernel

private def box28022_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram5_run0.bind (run row28022Orientation.signs 24 0xa321a2902190a920321021a9a287a1b5a964a893a65365919261826195b0ba902190a94065a46184a964a653a0538691))).map Grid.toRows)
private def box28022_9_gram5_run32 : Option (Grid 12) := box28022_9_gram5_run32Rows.map Grid.ofRows
private theorem box28022_9_gram5_run32_eq : (box28022_9_gram5_run0.bind (run row28022Orientation.signs 24 0xa321a2902190a920321021a9a287a1b5a964a893a65365919261826195b0ba902190a94065a46184a964a653a0538691)) = box28022_9_gram5_run32 := by decide +kernel

private theorem box28022_9_gram5_run : box28022_9_gram3_right.bind (run row28022Orientation.signs 56 0xa321a2902190a920321021a9a287a1b5a964a893a65365919261826195b0ba902190a94065a46184a964a653a0538691659163915091926195b054b0219091435091926195b021606394618481939483914350b186916091943061848493b193819391839083b043869198b3b493b083) = box28022_9_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 24 0xa321a2902190a920321021a9a287a1b5a964a893a65365919261826195b0ba902190a94065a46184a964a653a0538691659163915091926195b054b0219091435091926195b021606394618481939483914350b186916091943061848493b193819391839083b043869198b3b493b083 box28022_9_gram5_run0_eq (box28022_9_gram5_run32_eq)

def box28022_9_gram5 : Tree 12 := .close 56 0xa321a2902190a920321021a9a287a1b5a964a893a65365919261826195b0ba902190a94065a46184a964a653a0538691659163915091926195b054b0219091435091926195b021606394618481939483914350b186916091943061848493b193819391839083b043869198b3b493b083
private theorem box28022_9_gram5_checked : box28022_9_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_9_gram5_run (by decide +kernel)

def box28022_9_gram3 : Tree 12 := .split 0 0x0 3 11 (-147739945463583) box28022_9_gram4 box28022_9_gram5
private theorem box28022_9_gram3_checked : box28022_9_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_9_gram3_run box28022_9_gram3_left_eq box28022_9_gram3_right_eq box28022_9_gram4_checked box28022_9_gram5_checked

def box28022_9_gram1 : Tree 12 := .split 1 0xb493 1 11 (79152835125527) box28022_9_gram2 box28022_9_gram3
private theorem box28022_9_gram1_checked : box28022_9_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_9_gram1_run box28022_9_gram1_left_eq box28022_9_gram1_right_eq box28022_9_gram2_checked box28022_9_gram3_checked

private theorem box28022_9_gram6_run : box28022_9_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_9_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_9_gram0_right

private def box28022_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram0_right 0 0 1 11 (83496816938664) false).map Grid.toRows)
private def box28022_9_gram6_left : Option (Grid 12) := box28022_9_gram6_leftRows.map Grid.ofRows
private theorem box28022_9_gram6_left_eq : splitChild? row28022Orientation.signs box28022_9_gram0_right 0 0 1 11 (83496816938664) false = box28022_9_gram6_left := by decide +kernel

private def box28022_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram0_right 0 0 1 11 (83496816938664) true).map Grid.toRows)
private def box28022_9_gram6_right : Option (Grid 12) := box28022_9_gram6_rightRows.map Grid.ofRows
private theorem box28022_9_gram6_right_eq : splitChild? row28022Orientation.signs box28022_9_gram0_right 0 0 1 11 (83496816938664) true = box28022_9_gram6_right := by decide +kernel

private def box28022_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram6_left.bind (run row28022Orientation.signs 12 0xb031b143b043b481b430b410b498b398b093908398b1b091))).map Grid.toRows)
private def box28022_9_gram7_run0 : Option (Grid 12) := box28022_9_gram7_run0Rows.map Grid.ofRows
private theorem box28022_9_gram7_run0_eq : (box28022_9_gram6_left.bind (run row28022Orientation.signs 12 0xb031b143b043b481b430b410b498b398b093908398b1b091)) = box28022_9_gram7_run0 := by decide +kernel

private theorem box28022_9_gram7_run : box28022_9_gram6_left.bind (run row28022Orientation.signs 12 0xb031b143b043b481b430b410b498b398b093908398b1b091) = box28022_9_gram7_run0 :=
  box28022_9_gram7_run0_eq

def box28022_9_gram7 : Tree 12 := .close 12 0xb031b143b043b481b430b410b498b398b093908398b1b091
private theorem box28022_9_gram7_checked : box28022_9_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_9_gram7_run (by decide +kernel)

private def box28022_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram6_right.bind (run row28022Orientation.signs 3 0xb19595b1b195))).map Grid.toRows)
private def box28022_9_gram8_run0 : Option (Grid 12) := box28022_9_gram8_run0Rows.map Grid.ofRows
private theorem box28022_9_gram8_run0_eq : (box28022_9_gram6_right.bind (run row28022Orientation.signs 3 0xb19595b1b195)) = box28022_9_gram8_run0 := by decide +kernel

private theorem box28022_9_gram8_run : box28022_9_gram6_right.bind (run row28022Orientation.signs 3 0xb19595b1b195) = box28022_9_gram8_run0 :=
  box28022_9_gram8_run0_eq

private def box28022_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram8_run0 0 0 3 11 (-69358615698396) false).map Grid.toRows)
private def box28022_9_gram8_left : Option (Grid 12) := box28022_9_gram8_leftRows.map Grid.ofRows
private theorem box28022_9_gram8_left_eq : splitChild? row28022Orientation.signs box28022_9_gram8_run0 0 0 3 11 (-69358615698396) false = box28022_9_gram8_left := by decide +kernel

private def box28022_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram8_run0 0 0 3 11 (-69358615698396) true).map Grid.toRows)
private def box28022_9_gram8_right : Option (Grid 12) := box28022_9_gram8_rightRows.map Grid.ofRows
private theorem box28022_9_gram8_right_eq : splitChild? row28022Orientation.signs box28022_9_gram8_run0 0 0 3 11 (-69358615698396) true = box28022_9_gram8_right := by decide +kernel

private theorem box28022_9_gram9_run : box28022_9_gram8_left.bind (run row28022Orientation.signs 0 0x0) = box28022_9_gram8_left :=
  run_from_zero row28022Orientation.signs 0 box28022_9_gram8_left

private def box28022_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram8_left 0 0 1 11 (110138984608263) false).map Grid.toRows)
private def box28022_9_gram9_left : Option (Grid 12) := box28022_9_gram9_leftRows.map Grid.ofRows
private theorem box28022_9_gram9_left_eq : splitChild? row28022Orientation.signs box28022_9_gram8_left 0 0 1 11 (110138984608263) false = box28022_9_gram9_left := by decide +kernel

private def box28022_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram8_left 0 0 1 11 (110138984608263) true).map Grid.toRows)
private def box28022_9_gram9_right : Option (Grid 12) := box28022_9_gram9_rightRows.map Grid.ofRows
private theorem box28022_9_gram9_right_eq : splitChild? row28022Orientation.signs box28022_9_gram8_left 0 0 1 11 (110138984608263) true = box28022_9_gram9_right := by decide +kernel

private def box28022_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram9_left.bind (run row28022Orientation.signs 8 0xa05365915091b481b451549395b1b091))).map Grid.toRows)
private def box28022_9_gram10_run0 : Option (Grid 12) := box28022_9_gram10_run0Rows.map Grid.ofRows
private theorem box28022_9_gram10_run0_eq : (box28022_9_gram9_left.bind (run row28022Orientation.signs 8 0xa05365915091b481b451549395b1b091)) = box28022_9_gram10_run0 := by decide +kernel

private theorem box28022_9_gram10_run : box28022_9_gram9_left.bind (run row28022Orientation.signs 8 0xa05365915091b481b451549395b1b091) = box28022_9_gram10_run0 :=
  box28022_9_gram10_run0_eq

private def box28022_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram10_run0 0 0 3 11 (-92379220116637) false).map Grid.toRows)
private def box28022_9_gram10_left : Option (Grid 12) := box28022_9_gram10_leftRows.map Grid.ofRows
private theorem box28022_9_gram10_left_eq : splitChild? row28022Orientation.signs box28022_9_gram10_run0 0 0 3 11 (-92379220116637) false = box28022_9_gram10_left := by decide +kernel

private def box28022_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram10_run0 0 0 3 11 (-92379220116637) true).map Grid.toRows)
private def box28022_9_gram10_right : Option (Grid 12) := box28022_9_gram10_rightRows.map Grid.ofRows
private theorem box28022_9_gram10_right_eq : splitChild? row28022Orientation.signs box28022_9_gram10_run0 0 0 3 11 (-92379220116637) true = box28022_9_gram10_right := by decide +kernel

private def box28022_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram10_left.bind (run row28022Orientation.signs 9 0x65a46340609154b0a640908398b3b493b083))).map Grid.toRows)
private def box28022_9_gram11_run0 : Option (Grid 12) := box28022_9_gram11_run0Rows.map Grid.ofRows
private theorem box28022_9_gram11_run0_eq : (box28022_9_gram10_left.bind (run row28022Orientation.signs 9 0x65a46340609154b0a640908398b3b493b083)) = box28022_9_gram11_run0 := by decide +kernel

private theorem box28022_9_gram11_run : box28022_9_gram10_left.bind (run row28022Orientation.signs 9 0x65a46340609154b0a640908398b3b493b083) = box28022_9_gram11_run0 :=
  box28022_9_gram11_run0_eq

private def box28022_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram11_run0 0 0 1 11 (96817900773463) false).map Grid.toRows)
private def box28022_9_gram11_left : Option (Grid 12) := box28022_9_gram11_leftRows.map Grid.ofRows
private theorem box28022_9_gram11_left_eq : splitChild? row28022Orientation.signs box28022_9_gram11_run0 0 0 1 11 (96817900773463) false = box28022_9_gram11_left := by decide +kernel

private def box28022_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram11_run0 0 0 1 11 (96817900773463) true).map Grid.toRows)
private def box28022_9_gram11_right : Option (Grid 12) := box28022_9_gram11_rightRows.map Grid.ofRows
private theorem box28022_9_gram11_right_eq : splitChild? row28022Orientation.signs box28022_9_gram11_run0 0 0 1 11 (96817900773463) true = box28022_9_gram11_right := by decide +kernel

private def box28022_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram11_left.bind (run row28022Orientation.signs 32 0x9062928182a760b4a893a953b691a29195b092602160a1b560b4ba64a964a953a6539143b4815341504195b0a96494b384939083a65398b165b154b150b1b691b091b481))).map Grid.toRows)
private def box28022_9_gram12_run0 : Option (Grid 12) := box28022_9_gram12_run0Rows.map Grid.ofRows
private theorem box28022_9_gram12_run0_eq : (box28022_9_gram11_left.bind (run row28022Orientation.signs 32 0x9062928182a760b4a893a953b691a29195b092602160a1b560b4ba64a964a953a6539143b4815341504195b0a96494b384939083a65398b165b154b150b1b691b091b481)) = box28022_9_gram12_run0 := by decide +kernel

private def box28022_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram12_run0.bind (run row28022Orientation.signs 2 0x90629281))).map Grid.toRows)
private def box28022_9_gram12_run32 : Option (Grid 12) := box28022_9_gram12_run32Rows.map Grid.ofRows
private theorem box28022_9_gram12_run32_eq : (box28022_9_gram12_run0.bind (run row28022Orientation.signs 2 0x90629281)) = box28022_9_gram12_run32 := by decide +kernel

private theorem box28022_9_gram12_run : box28022_9_gram11_left.bind (run row28022Orientation.signs 34 0x9062928182a760b4a893a953b691a29195b092602160a1b560b4ba64a964a953a6539143b4815341504195b0a96494b384939083a65398b165b154b150b1b691b091b481) = box28022_9_gram12_run32 :=
  run_from_eq row28022Orientation.signs 32 2 0x9062928182a760b4a893a953b691a29195b092602160a1b560b4ba64a964a953a6539143b4815341504195b0a96494b384939083a65398b165b154b150b1b691b091b481 box28022_9_gram12_run0_eq (box28022_9_gram12_run32_eq)

def box28022_9_gram12 : Tree 12 := .close 34 0x9062928182a760b4a893a953b691a29195b092602160a1b560b4ba64a964a953a6539143b4815341504195b0a96494b384939083a65398b165b154b150b1b691b091b481
private theorem box28022_9_gram12_checked : box28022_9_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box28022_9_gram12_run (by decide +kernel)

private def box28022_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram11_right.bind (run row28022Orientation.signs 21 0xa65363b9a1b5ba64a964a653a15395b165b1b691b091b651534191b565a494b3a65365b154b1b691b451))).map Grid.toRows)
private def box28022_9_gram13_run0 : Option (Grid 12) := box28022_9_gram13_run0Rows.map Grid.ofRows
private theorem box28022_9_gram13_run0_eq : (box28022_9_gram11_right.bind (run row28022Orientation.signs 21 0xa65363b9a1b5ba64a964a653a15395b165b1b691b091b651534191b565a494b3a65365b154b1b691b451)) = box28022_9_gram13_run0 := by decide +kernel

private theorem box28022_9_gram13_run : box28022_9_gram11_right.bind (run row28022Orientation.signs 21 0xa65363b9a1b5ba64a964a653a15395b165b1b691b091b651534191b565a494b3a65365b154b1b691b451) = box28022_9_gram13_run0 :=
  box28022_9_gram13_run0_eq

private def box28022_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram13_run0 0 0 3 11 (-103889522325758) false).map Grid.toRows)
private def box28022_9_gram13_left : Option (Grid 12) := box28022_9_gram13_leftRows.map Grid.ofRows
private theorem box28022_9_gram13_left_eq : splitChild? row28022Orientation.signs box28022_9_gram13_run0 0 0 3 11 (-103889522325758) false = box28022_9_gram13_left := by decide +kernel

private def box28022_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram13_run0 0 0 3 11 (-103889522325758) true).map Grid.toRows)
private def box28022_9_gram13_right : Option (Grid 12) := box28022_9_gram13_rightRows.map Grid.ofRows
private theorem box28022_9_gram13_right_eq : splitChild? row28022Orientation.signs box28022_9_gram13_run0 0 0 3 11 (-103889522325758) true = box28022_9_gram13_right := by decide +kernel

private def box28022_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram13_left.bind (run row28022Orientation.signs 32 0x706260917681712071ba70ba71b8b7a8a0b46184ba93a89384938193b09391839083ba53a0628691a2919261ba512160a1b560b4a96498b394b3ba93b493b083a953))).map Grid.toRows)
private def box28022_9_gram14_run0 : Option (Grid 12) := box28022_9_gram14_run0Rows.map Grid.ofRows
private theorem box28022_9_gram14_run0_eq : (box28022_9_gram13_left.bind (run row28022Orientation.signs 32 0x706260917681712071ba70ba71b8b7a8a0b46184ba93a89384938193b09391839083ba53a0628691a2919261ba512160a1b560b4a96498b394b3ba93b493b083a953)) = box28022_9_gram14_run0 := by decide +kernel

private def box28022_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram14_run0.bind (run row28022Orientation.signs 1 0x7062))).map Grid.toRows)
private def box28022_9_gram14_run32 : Option (Grid 12) := box28022_9_gram14_run32Rows.map Grid.ofRows
private theorem box28022_9_gram14_run32_eq : (box28022_9_gram14_run0.bind (run row28022Orientation.signs 1 0x7062)) = box28022_9_gram14_run32 := by decide +kernel

private theorem box28022_9_gram14_run : box28022_9_gram13_left.bind (run row28022Orientation.signs 33 0x706260917681712071ba70ba71b8b7a8a0b46184ba93a89384938193b09391839083ba53a0628691a2919261ba512160a1b560b4a96498b394b3ba93b493b083a953) = box28022_9_gram14_run32 :=
  run_from_eq row28022Orientation.signs 32 1 0x706260917681712071ba70ba71b8b7a8a0b46184ba93a89384938193b09391839083ba53a0628691a2919261ba512160a1b560b4a96498b394b3ba93b493b083a953 box28022_9_gram14_run0_eq (box28022_9_gram14_run32_eq)

def box28022_9_gram14 : Tree 12 := .close 33 0x706260917681712071ba70ba71b8b7a8a0b46184ba93a89384938193b09391839083ba53a0628691a2919261ba512160a1b560b4a96498b394b3ba93b493b083a953
private theorem box28022_9_gram14_checked : box28022_9_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box28022_9_gram14_run (by decide +kernel)

private def box28022_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram13_right.bind (run row28022Orientation.signs 31 0x706276817190712071ba70ba97b871b8b7a8a1b5ba93a8939083a0628691a29192612160a195a6b4a0b460b4a964a9b398b394b3b493b083ba53a953ba51))).map Grid.toRows)
private def box28022_9_gram15_run0 : Option (Grid 12) := box28022_9_gram15_run0Rows.map Grid.ofRows
private theorem box28022_9_gram15_run0_eq : (box28022_9_gram13_right.bind (run row28022Orientation.signs 31 0x706276817190712071ba70ba97b871b8b7a8a1b5ba93a8939083a0628691a29192612160a195a6b4a0b460b4a964a9b398b394b3b493b083ba53a953ba51)) = box28022_9_gram15_run0 := by decide +kernel

private theorem box28022_9_gram15_run : box28022_9_gram13_right.bind (run row28022Orientation.signs 31 0x706276817190712071ba70ba97b871b8b7a8a1b5ba93a8939083a0628691a29192612160a195a6b4a0b460b4a964a9b398b394b3b493b083ba53a953ba51) = box28022_9_gram15_run0 :=
  box28022_9_gram15_run0_eq

def box28022_9_gram15 : Tree 12 := .close 31 0x706276817190712071ba70ba97b871b8b7a8a1b5ba93a8939083a0628691a29192612160a195a6b4a0b460b4a964a9b398b394b3b493b083ba53a953ba51
private theorem box28022_9_gram15_checked : box28022_9_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box28022_9_gram15_run (by decide +kernel)

def box28022_9_gram13 : Tree 12 := .split 21 0xa65363b9a1b5ba64a964a653a15395b165b1b691b091b651534191b565a494b3a65365b154b1b691b451 3 11 (-103889522325758) box28022_9_gram14 box28022_9_gram15
private theorem box28022_9_gram13_checked : box28022_9_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box28022_9_gram13_run box28022_9_gram13_left_eq box28022_9_gram13_right_eq box28022_9_gram14_checked box28022_9_gram15_checked

def box28022_9_gram11 : Tree 12 := .split 9 0x65a46340609154b0a640908398b3b493b083 1 11 (96817900773463) box28022_9_gram12 box28022_9_gram13
private theorem box28022_9_gram11_checked : box28022_9_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box28022_9_gram11_run box28022_9_gram11_left_eq box28022_9_gram11_right_eq box28022_9_gram12_checked box28022_9_gram13_checked

private def box28022_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram10_right.bind (run row28022Orientation.signs 12 0x63b46184b691869165a454b154b0a64098b3b493b053b043))).map Grid.toRows)
private def box28022_9_gram16_run0 : Option (Grid 12) := box28022_9_gram16_run0Rows.map Grid.ofRows
private theorem box28022_9_gram16_run0_eq : (box28022_9_gram10_right.bind (run row28022Orientation.signs 12 0x63b46184b691869165a454b154b0a64098b3b493b053b043)) = box28022_9_gram16_run0 := by decide +kernel

private theorem box28022_9_gram16_run : box28022_9_gram10_right.bind (run row28022Orientation.signs 12 0x63b46184b691869165a454b154b0a64098b3b493b053b043) = box28022_9_gram16_run0 :=
  box28022_9_gram16_run0_eq

private def box28022_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram16_run0 0 0 1 11 (96817900773463) false).map Grid.toRows)
private def box28022_9_gram16_left : Option (Grid 12) := box28022_9_gram16_leftRows.map Grid.ofRows
private theorem box28022_9_gram16_left_eq : splitChild? row28022Orientation.signs box28022_9_gram16_run0 0 0 1 11 (96817900773463) false = box28022_9_gram16_left := by decide +kernel

private def box28022_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_9_gram16_run0 0 0 1 11 (96817900773463) true).map Grid.toRows)
private def box28022_9_gram16_right : Option (Grid 12) := box28022_9_gram16_rightRows.map Grid.ofRows
private theorem box28022_9_gram16_right_eq : splitChild? row28022Orientation.signs box28022_9_gram16_run0 0 0 1 11 (96817900773463) true = box28022_9_gram16_right := by decide +kernel

private def box28022_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram16_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_9_gram17_run0 : Option (Grid 12) := box28022_9_gram17_run0Rows.map Grid.ofRows
private theorem box28022_9_gram17_run0_eq : (box28022_9_gram16_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_9_gram17_run0 := by decide +kernel

private theorem box28022_9_gram17_run : box28022_9_gram16_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_9_gram17_run0 :=
  box28022_9_gram17_run0_eq

def box28022_9_gram17 : Tree 12 := .close 1 0xb031
private theorem box28022_9_gram17_checked : box28022_9_gram17.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box28022_9_gram17_run (by decide +kernel)

private def box28022_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram16_right.bind (run row28022Orientation.signs 32 0x10b5b0a450a4ba53a06254b1a29150919261534195b02160a340b430a287a6b4a1b4a0b460b4a864ba53b053a06254b1b6918691a291b091509192618261ba5195b02160b430a19560b46184a953a653b053914395b165b150b1b6918691b0916091534163b991b563b465a4a96494b3a653b05365b154b150b1b691b451))).map Grid.toRows)
private def box28022_9_gram18_run0 : Option (Grid 12) := box28022_9_gram18_run0Rows.map Grid.ofRows
private theorem box28022_9_gram18_run0_eq : (box28022_9_gram16_right.bind (run row28022Orientation.signs 32 0x10b5b0a450a4ba53a06254b1a29150919261534195b02160a340b430a287a6b4a1b4a0b460b4a864ba53b053a06254b1b6918691a291b091509192618261ba5195b02160b430a19560b46184a953a653b053914395b165b150b1b6918691b0916091534163b991b563b465a4a96494b3a653b05365b154b150b1b691b451)) = box28022_9_gram18_run0 := by decide +kernel

private def box28022_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram18_run0.bind (run row28022Orientation.signs 31 0x10b5b0a450a4ba53a06254b1a29150919261534195b02160a340b430a287a6b4a1b4a0b460b4a864ba53b053a06254b1b6918691a291b091509192618261))).map Grid.toRows)
private def box28022_9_gram18_run32 : Option (Grid 12) := box28022_9_gram18_run32Rows.map Grid.ofRows
private theorem box28022_9_gram18_run32_eq : (box28022_9_gram18_run0.bind (run row28022Orientation.signs 31 0x10b5b0a450a4ba53a06254b1a29150919261534195b02160a340b430a287a6b4a1b4a0b460b4a864ba53b053a06254b1b6918691a291b091509192618261)) = box28022_9_gram18_run32 := by decide +kernel

private theorem box28022_9_gram18_run : box28022_9_gram16_right.bind (run row28022Orientation.signs 63 0x10b5b0a450a4ba53a06254b1a29150919261534195b02160a340b430a287a6b4a1b4a0b460b4a864ba53b053a06254b1b6918691a291b091509192618261ba5195b02160b430a19560b46184a953a653b053914395b165b150b1b6918691b0916091534163b991b563b465a4a96494b3a653b05365b154b150b1b691b451) = box28022_9_gram18_run32 :=
  run_from_eq row28022Orientation.signs 32 31 0x10b5b0a450a4ba53a06254b1a29150919261534195b02160a340b430a287a6b4a1b4a0b460b4a864ba53b053a06254b1b6918691a291b091509192618261ba5195b02160b430a19560b46184a953a653b053914395b165b150b1b6918691b0916091534163b991b563b465a4a96494b3a653b05365b154b150b1b691b451 box28022_9_gram18_run0_eq (box28022_9_gram18_run32_eq)

def box28022_9_gram18 : Tree 12 := .close 63 0x10b5b0a450a4ba53a06254b1a29150919261534195b02160a340b430a287a6b4a1b4a0b460b4a864ba53b053a06254b1b6918691a291b091509192618261ba5195b02160b430a19560b46184a953a653b053914395b165b150b1b6918691b0916091534163b991b563b465a4a96494b3a653b05365b154b150b1b691b451
private theorem box28022_9_gram18_checked : box28022_9_gram18.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box28022_9_gram18_run (by decide +kernel)

def box28022_9_gram16 : Tree 12 := .split 12 0x63b46184b691869165a454b154b0a64098b3b493b053b043 1 11 (96817900773463) box28022_9_gram17 box28022_9_gram18
private theorem box28022_9_gram16_checked : box28022_9_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box28022_9_gram16_run box28022_9_gram16_left_eq box28022_9_gram16_right_eq box28022_9_gram17_checked box28022_9_gram18_checked

def box28022_9_gram10 : Tree 12 := .split 8 0xa05365915091b481b451549395b1b091 3 11 (-92379220116637) box28022_9_gram11 box28022_9_gram16
private theorem box28022_9_gram10_checked : box28022_9_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box28022_9_gram10_run box28022_9_gram10_left_eq box28022_9_gram10_right_eq box28022_9_gram11_checked box28022_9_gram16_checked

private def box28022_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a19560b46184a964b493a953a65395b165b1b69186916591b0916091a951b451a640b195639484935493a053904395b1609150919831943191b595b1b051))).map Grid.toRows)
private def box28022_9_gram19_run0 : Option (Grid 12) := box28022_9_gram19_run0Rows.map Grid.ofRows
private theorem box28022_9_gram19_run0_eq : (box28022_9_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a19560b46184a964b493a953a65395b165b1b69186916591b0916091a951b451a640b195639484935493a053904395b1609150919831943191b595b1b051)) = box28022_9_gram19_run0 := by decide +kernel

private def box28022_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram19_run0.bind (run row28022Orientation.signs 6 0xa062a691a291a091a9619261))).map Grid.toRows)
private def box28022_9_gram19_run32 : Option (Grid 12) := box28022_9_gram19_run32Rows.map Grid.ofRows
private theorem box28022_9_gram19_run32_eq : (box28022_9_gram19_run0.bind (run row28022Orientation.signs 6 0xa062a691a291a091a9619261)) = box28022_9_gram19_run32 := by decide +kernel

private theorem box28022_9_gram19_run : box28022_9_gram9_right.bind (run row28022Orientation.signs 38 0xa062a691a291a091a96192612160a19560b46184a964b493a953a65395b165b1b69186916591b0916091a951b451a640b195639484935493a053904395b1609150919831943191b595b1b051) = box28022_9_gram19_run32 :=
  run_from_eq row28022Orientation.signs 32 6 0xa062a691a291a091a96192612160a19560b46184a964b493a953a65395b165b1b69186916591b0916091a951b451a640b195639484935493a053904395b1609150919831943191b595b1b051 box28022_9_gram19_run0_eq (box28022_9_gram19_run32_eq)

def box28022_9_gram19 : Tree 12 := .close 38 0xa062a691a291a091a96192612160a19560b46184a964b493a953a65395b165b1b69186916591b0916091a951b451a640b195639484935493a053904395b1609150919831943191b595b1b051
private theorem box28022_9_gram19_checked : box28022_9_gram19.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_9_gram19_run (by decide +kernel)

def box28022_9_gram9 : Tree 12 := .split 0 0x0 1 11 (110138984608263) box28022_9_gram10 box28022_9_gram19
private theorem box28022_9_gram9_checked : box28022_9_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_9_gram9_run box28022_9_gram9_left_eq box28022_9_gram9_right_eq box28022_9_gram10_checked box28022_9_gram19_checked

private def box28022_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram8_right.bind (run row28022Orientation.signs 32 0x862182a02130321032a921a982a7a287a087a1b4a0b46184a964a864a9b3a8b380b3ba53b053b043a6918691a29192618261b451504154a02160b398a1b5a1b4a0b46184a964a9b398b3ba536092869160919261b45154a02160a640a140a9b8b398a0b461846084a8b398b3b493b083ba5350b18691b39898b3b093b483b083))).map Grid.toRows)
private def box28022_9_gram20_run0 : Option (Grid 12) := box28022_9_gram20_run0Rows.map Grid.ofRows
private theorem box28022_9_gram20_run0_eq : (box28022_9_gram8_right.bind (run row28022Orientation.signs 32 0x862182a02130321032a921a982a7a287a087a1b4a0b46184a964a864a9b3a8b380b3ba53b053b043a6918691a29192618261b451504154a02160b398a1b5a1b4a0b46184a964a9b398b3ba536092869160919261b45154a02160a640a140a9b8b398a0b461846084a8b398b3b493b083ba5350b18691b39898b3b093b483b083)) = box28022_9_gram20_run0 := by decide +kernel

private def box28022_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_9_gram20_run0.bind (run row28022Orientation.signs 32 0x862182a02130321032a921a982a7a287a087a1b4a0b46184a964a864a9b3a8b380b3ba53b053b043a6918691a29192618261b451504154a02160b398a1b5a1b4))).map Grid.toRows)
private def box28022_9_gram20_run32 : Option (Grid 12) := box28022_9_gram20_run32Rows.map Grid.ofRows
private theorem box28022_9_gram20_run32_eq : (box28022_9_gram20_run0.bind (run row28022Orientation.signs 32 0x862182a02130321032a921a982a7a287a087a1b4a0b46184a964a864a9b3a8b380b3ba53b053b043a6918691a29192618261b451504154a02160b398a1b5a1b4)) = box28022_9_gram20_run32 := by decide +kernel

private theorem box28022_9_gram20_run : box28022_9_gram8_right.bind (run row28022Orientation.signs 64 0x862182a02130321032a921a982a7a287a087a1b4a0b46184a964a864a9b3a8b380b3ba53b053b043a6918691a29192618261b451504154a02160b398a1b5a1b4a0b46184a964a9b398b3ba536092869160919261b45154a02160a640a140a9b8b398a0b461846084a8b398b3b493b083ba5350b18691b39898b3b093b483b083) = box28022_9_gram20_run32 :=
  run_from_eq row28022Orientation.signs 32 32 0x862182a02130321032a921a982a7a287a087a1b4a0b46184a964a864a9b3a8b380b3ba53b053b043a6918691a29192618261b451504154a02160b398a1b5a1b4a0b46184a964a9b398b3ba536092869160919261b45154a02160a640a140a9b8b398a0b461846084a8b398b3b493b083ba5350b18691b39898b3b093b483b083 box28022_9_gram20_run0_eq (box28022_9_gram20_run32_eq)

def box28022_9_gram20 : Tree 12 := .close 64 0x862182a02130321032a921a982a7a287a087a1b4a0b46184a964a864a9b3a8b380b3ba53b053b043a6918691a29192618261b451504154a02160b398a1b5a1b4a0b46184a964a9b398b3ba536092869160919261b45154a02160a640a140a9b8b398a0b461846084a8b398b3b493b083ba5350b18691b39898b3b093b483b083
private theorem box28022_9_gram20_checked : box28022_9_gram20.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_9_gram20_run (by decide +kernel)

def box28022_9_gram8 : Tree 12 := .split 3 0xb19595b1b195 3 11 (-69358615698396) box28022_9_gram9 box28022_9_gram20
private theorem box28022_9_gram8_checked : box28022_9_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_9_gram8_run box28022_9_gram8_left_eq box28022_9_gram8_right_eq box28022_9_gram9_checked box28022_9_gram20_checked

def box28022_9_gram6 : Tree 12 := .split 0 0x0 1 11 (83496816938664) box28022_9_gram7 box28022_9_gram8
private theorem box28022_9_gram6_checked : box28022_9_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_9_gram6_run box28022_9_gram6_left_eq box28022_9_gram6_right_eq box28022_9_gram7_checked box28022_9_gram8_checked

def box28022_9_gram0 : Tree 12 := .split 3 0x6340a153a043 3 11 (-115399824534878) box28022_9_gram1 box28022_9_gram6
private theorem box28022_9_gram0_checked : box28022_9_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_9_start = true :=
  Tree.checkToFrom_split_eq box28022_9_gram0_run box28022_9_gram0_left_eq box28022_9_gram0_right_eq box28022_9_gram1_checked box28022_9_gram6_checked

def box28022_9 : CoherenceTree 12 := .box box28022_9_gram0

theorem box28022_9_checked : box28022_9.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box28022_9_gram0)
    box28022_9_start_eq box28022_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
