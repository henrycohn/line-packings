module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27997_6_start : Option (Grid 12) := box27997_6_startRows.map Grid.ofRows
private theorem box27997_6_start_eq : (some (angleStart row27997Pattern row27997Cuts (206004498580110, 206373934487043))) = box27997_6_start := by decide +kernel

private def box27997_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_start.bind (run row27997Orientation.signs 8 0x97647032764063409783a08363916091))).map Grid.toRows)
private def box27997_6_gram0_run0 : Option (Grid 12) := box27997_6_gram0_run0Rows.map Grid.ofRows
private theorem box27997_6_gram0_run0_eq : (box27997_6_start.bind (run row27997Orientation.signs 8 0x97647032764063409783a08363916091)) = box27997_6_gram0_run0 := by decide +kernel

private theorem box27997_6_gram0_run : box27997_6_start.bind (run row27997Orientation.signs 8 0x97647032764063409783a08363916091) = box27997_6_gram0_run0 :=
  box27997_6_gram0_run0_eq

private def box27997_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram0_run0 0 0 3 11 (-113219021286511) false).map Grid.toRows)
private def box27997_6_gram0_left : Option (Grid 12) := box27997_6_gram0_leftRows.map Grid.ofRows
private theorem box27997_6_gram0_left_eq : splitChild? row27997Orientation.signs box27997_6_gram0_run0 0 0 3 11 (-113219021286511) false = box27997_6_gram0_left := by decide +kernel

private def box27997_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram0_run0 0 0 3 11 (-113219021286511) true).map Grid.toRows)
private def box27997_6_gram0_right : Option (Grid 12) := box27997_6_gram0_rightRows.map Grid.ofRows
private theorem box27997_6_gram0_right_eq : splitChild? row27997Orientation.signs box27997_6_gram0_run0 0 0 3 11 (-113219021286511) true = box27997_6_gram0_right := by decide +kernel

private def box27997_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram0_left.bind (run row27997Orientation.signs 5 0x87a3a3b8b493b183ba53))).map Grid.toRows)
private def box27997_6_gram1_run0 : Option (Grid 12) := box27997_6_gram1_run0Rows.map Grid.ofRows
private theorem box27997_6_gram1_run0_eq : (box27997_6_gram0_left.bind (run row27997Orientation.signs 5 0x87a3a3b8b493b183ba53)) = box27997_6_gram1_run0 := by decide +kernel

private theorem box27997_6_gram1_run : box27997_6_gram0_left.bind (run row27997Orientation.signs 5 0x87a3a3b8b493b183ba53) = box27997_6_gram1_run0 :=
  box27997_6_gram1_run0_eq

private def box27997_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram1_run0 0 0 1 11 (79435786168854) false).map Grid.toRows)
private def box27997_6_gram1_left : Option (Grid 12) := box27997_6_gram1_leftRows.map Grid.ofRows
private theorem box27997_6_gram1_left_eq : splitChild? row27997Orientation.signs box27997_6_gram1_run0 0 0 1 11 (79435786168854) false = box27997_6_gram1_left := by decide +kernel

private def box27997_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram1_run0 0 0 1 11 (79435786168854) true).map Grid.toRows)
private def box27997_6_gram1_right : Option (Grid 12) := box27997_6_gram1_rightRows.map Grid.ofRows
private theorem box27997_6_gram1_right_eq : splitChild? row27997Orientation.signs box27997_6_gram1_run0 0 0 1 11 (79435786168854) true = box27997_6_gram1_right := by decide +kernel

private def box27997_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram1_left.bind (run row27997Orientation.signs 18 0x706276b1b6916091b790714070b9b7a8b098b784b0848793849397839183908398b1b091))).map Grid.toRows)
private def box27997_6_gram2_run0 : Option (Grid 12) := box27997_6_gram2_run0Rows.map Grid.ofRows
private theorem box27997_6_gram2_run0_eq : (box27997_6_gram1_left.bind (run row27997Orientation.signs 18 0x706276b1b6916091b790714070b9b7a8b098b784b0848793849397839183908398b1b091)) = box27997_6_gram2_run0 := by decide +kernel

private theorem box27997_6_gram2_run : box27997_6_gram1_left.bind (run row27997Orientation.signs 18 0x706276b1b6916091b790714070b9b7a8b098b784b0848793849397839183908398b1b091) = box27997_6_gram2_run0 :=
  box27997_6_gram2_run0_eq

def box27997_6_gram2 : Tree 12 := .close 18 0x706276b1b6916091b790714070b9b7a8b098b784b0848793849397839183908398b1b091
private theorem box27997_6_gram2_checked : box27997_6_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_6_gram2_run (by decide +kernel)

private def box27997_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram1_right.bind (run row27997Orientation.signs 4 0x87a3a3b8a1b5b381))).map Grid.toRows)
private def box27997_6_gram3_run0 : Option (Grid 12) := box27997_6_gram3_run0Rows.map Grid.ofRows
private theorem box27997_6_gram3_run0_eq : (box27997_6_gram1_right.bind (run row27997Orientation.signs 4 0x87a3a3b8a1b5b381)) = box27997_6_gram3_run0 := by decide +kernel

private theorem box27997_6_gram3_run : box27997_6_gram1_right.bind (run row27997Orientation.signs 4 0x87a3a3b8a1b5b381) = box27997_6_gram3_run0 :=
  box27997_6_gram3_run0_eq

private def box27997_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram3_run0 0 0 3 11 (-146684219415723) false).map Grid.toRows)
private def box27997_6_gram3_left : Option (Grid 12) := box27997_6_gram3_leftRows.map Grid.ofRows
private theorem box27997_6_gram3_left_eq : splitChild? row27997Orientation.signs box27997_6_gram3_run0 0 0 3 11 (-146684219415723) false = box27997_6_gram3_left := by decide +kernel

private def box27997_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram3_run0 0 0 3 11 (-146684219415723) true).map Grid.toRows)
private def box27997_6_gram3_right : Option (Grid 12) := box27997_6_gram3_rightRows.map Grid.ofRows
private theorem box27997_6_gram3_right_eq : splitChild? row27997Orientation.signs box27997_6_gram3_run0 0 0 3 11 (-146684219415723) true = box27997_6_gram3_right := by decide +kernel

private def box27997_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_6_gram4_run0 : Option (Grid 12) := box27997_6_gram4_run0Rows.map Grid.ofRows
private theorem box27997_6_gram4_run0_eq : (box27997_6_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_6_gram4_run0 := by decide +kernel

private theorem box27997_6_gram4_run : box27997_6_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_6_gram4_run0 :=
  box27997_6_gram4_run0_eq

def box27997_6_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_6_gram4_checked : box27997_6_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_6_gram4_run (by decide +kernel)

private def box27997_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram3_right.bind (run row27997Orientation.signs 32 0xa09770b49764b793b4939483a07370627691a0916091a98197b09430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083))).map Grid.toRows)
private def box27997_6_gram5_run0 : Option (Grid 12) := box27997_6_gram5_run0Rows.map Grid.ofRows
private theorem box27997_6_gram5_run0_eq : (box27997_6_gram3_right.bind (run row27997Orientation.signs 32 0xa09770b49764b793b4939483a07370627691a0916091a98197b09430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083)) = box27997_6_gram5_run0 := by decide +kernel

private theorem box27997_6_gram5_run : box27997_6_gram3_right.bind (run row27997Orientation.signs 32 0xa09770b49764b793b4939483a07370627691a0916091a98197b09430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083) = box27997_6_gram5_run0 :=
  box27997_6_gram5_run0_eq

def box27997_6_gram5 : Tree 12 := .close 32 0xa09770b49764b793b4939483a07370627691a0916091a98197b09430b7a87186b78461849764879384938193978391839083b04386919481a9b898b3b493b083
private theorem box27997_6_gram5_checked : box27997_6_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_6_gram5_run (by decide +kernel)

def box27997_6_gram3 : Tree 12 := .split 4 0x87a3a3b8a1b5b381 3 11 (-146684219415723) box27997_6_gram4 box27997_6_gram5
private theorem box27997_6_gram3_checked : box27997_6_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_6_gram3_run box27997_6_gram3_left_eq box27997_6_gram3_right_eq box27997_6_gram4_checked box27997_6_gram5_checked

def box27997_6_gram1 : Tree 12 := .split 5 0x87a3a3b8b493b183ba53 1 11 (79435786168854) box27997_6_gram2 box27997_6_gram3
private theorem box27997_6_gram1_checked : box27997_6_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_6_gram1_run box27997_6_gram1_left_eq box27997_6_gram1_right_eq box27997_6_gram2_checked box27997_6_gram3_checked

private theorem box27997_6_gram6_run : box27997_6_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_6_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_6_gram0_right

private def box27997_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram0_right 0 0 1 11 (81714262041156) false).map Grid.toRows)
private def box27997_6_gram6_left : Option (Grid 12) := box27997_6_gram6_leftRows.map Grid.ofRows
private theorem box27997_6_gram6_left_eq : splitChild? row27997Orientation.signs box27997_6_gram0_right 0 0 1 11 (81714262041156) false = box27997_6_gram6_left := by decide +kernel

private def box27997_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram0_right 0 0 1 11 (81714262041156) true).map Grid.toRows)
private def box27997_6_gram6_right : Option (Grid 12) := box27997_6_gram6_rightRows.map Grid.ofRows
private theorem box27997_6_gram6_right_eq : splitChild? row27997Orientation.signs box27997_6_gram0_right 0 0 1 11 (81714262041156) true = box27997_6_gram6_right := by decide +kernel

private def box27997_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box27997_6_gram7_run0 : Option (Grid 12) := box27997_6_gram7_run0Rows.map Grid.ofRows
private theorem box27997_6_gram7_run0_eq : (box27997_6_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1)) = box27997_6_gram7_run0 := by decide +kernel

private theorem box27997_6_gram7_run : box27997_6_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1) = box27997_6_gram7_run0 :=
  box27997_6_gram7_run0_eq

def box27997_6_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box27997_6_gram7_checked : box27997_6_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_6_gram7_run (by decide +kernel)

private def box27997_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram6_right.bind (run row27997Orientation.signs 5 0xb19595b1a1b5b195ba81))).map Grid.toRows)
private def box27997_6_gram8_run0 : Option (Grid 12) := box27997_6_gram8_run0Rows.map Grid.ofRows
private theorem box27997_6_gram8_run0_eq : (box27997_6_gram6_right.bind (run row27997Orientation.signs 5 0xb19595b1a1b5b195ba81)) = box27997_6_gram8_run0 := by decide +kernel

private theorem box27997_6_gram8_run : box27997_6_gram6_right.bind (run row27997Orientation.signs 5 0xb19595b1a1b5b195ba81) = box27997_6_gram8_run0 :=
  box27997_6_gram8_run0_eq

private def box27997_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram8_run0 0 0 3 11 (-66641564686245) false).map Grid.toRows)
private def box27997_6_gram8_left : Option (Grid 12) := box27997_6_gram8_leftRows.map Grid.ofRows
private theorem box27997_6_gram8_left_eq : splitChild? row27997Orientation.signs box27997_6_gram8_run0 0 0 3 11 (-66641564686245) false = box27997_6_gram8_left := by decide +kernel

private def box27997_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram8_run0 0 0 3 11 (-66641564686245) true).map Grid.toRows)
private def box27997_6_gram8_right : Option (Grid 12) := box27997_6_gram8_rightRows.map Grid.ofRows
private theorem box27997_6_gram8_right_eq : splitChild? row27997Orientation.signs box27997_6_gram8_run0 0 0 3 11 (-66641564686245) true = box27997_6_gram8_right := by decide +kernel

private def box27997_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram8_left.bind (run row27997Orientation.signs 1 0xb493))).map Grid.toRows)
private def box27997_6_gram9_run0 : Option (Grid 12) := box27997_6_gram9_run0Rows.map Grid.ofRows
private theorem box27997_6_gram9_run0_eq : (box27997_6_gram8_left.bind (run row27997Orientation.signs 1 0xb493)) = box27997_6_gram9_run0 := by decide +kernel

private theorem box27997_6_gram9_run : box27997_6_gram8_left.bind (run row27997Orientation.signs 1 0xb493) = box27997_6_gram9_run0 :=
  box27997_6_gram9_run0_eq

private def box27997_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram9_run0 0 0 1 11 (109573561417417) false).map Grid.toRows)
private def box27997_6_gram9_left : Option (Grid 12) := box27997_6_gram9_leftRows.map Grid.ofRows
private theorem box27997_6_gram9_left_eq : splitChild? row27997Orientation.signs box27997_6_gram9_run0 0 0 1 11 (109573561417417) false = box27997_6_gram9_left := by decide +kernel

private def box27997_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram9_run0 0 0 1 11 (109573561417417) true).map Grid.toRows)
private def box27997_6_gram9_right : Option (Grid 12) := box27997_6_gram9_rightRows.map Grid.ofRows
private theorem box27997_6_gram9_right_eq : splitChild? row27997Orientation.signs box27997_6_gram9_run0 0 0 1 11 (109573561417417) true = box27997_6_gram9_right := by decide +kernel

private def box27997_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram9_left.bind (run row27997Orientation.signs 12 0x765363b465b165915091b481b451549095b150b1b691b091))).map Grid.toRows)
private def box27997_6_gram10_run0 : Option (Grid 12) := box27997_6_gram10_run0Rows.map Grid.ofRows
private theorem box27997_6_gram10_run0_eq : (box27997_6_gram9_left.bind (run row27997Orientation.signs 12 0x765363b465b165915091b481b451549095b150b1b691b091)) = box27997_6_gram10_run0 := by decide +kernel

private theorem box27997_6_gram10_run : box27997_6_gram9_left.bind (run row27997Orientation.signs 12 0x765363b465b165915091b481b451549095b150b1b691b091) = box27997_6_gram10_run0 :=
  box27997_6_gram10_run0_eq

private def box27997_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram10_run0 0 0 3 11 (-89930292986378) false).map Grid.toRows)
private def box27997_6_gram10_left : Option (Grid 12) := box27997_6_gram10_leftRows.map Grid.ofRows
private theorem box27997_6_gram10_left_eq : splitChild? row27997Orientation.signs box27997_6_gram10_run0 0 0 3 11 (-89930292986378) false = box27997_6_gram10_left := by decide +kernel

private def box27997_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_6_gram10_run0 0 0 3 11 (-89930292986378) true).map Grid.toRows)
private def box27997_6_gram10_right : Option (Grid 12) := box27997_6_gram10_rightRows.map Grid.ofRows
private theorem box27997_6_gram10_right_eq : splitChild? row27997Orientation.signs box27997_6_gram10_run0 0 0 3 11 (-89930292986378) true = box27997_6_gram10_right := by decide +kernel

private def box27997_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram10_left.bind (run row27997Orientation.signs 32 0xb793b7539753b7a875a885a787a5976487939783765385417590943075a86574976487a387938493978390837653706254b15091854195b054b07590a3b863b460b4976498b394b3b493b083ba53))).map Grid.toRows)
private def box27997_6_gram11_run0 : Option (Grid 12) := box27997_6_gram11_run0Rows.map Grid.ofRows
private theorem box27997_6_gram11_run0_eq : (box27997_6_gram10_left.bind (run row27997Orientation.signs 32 0xb793b7539753b7a875a885a787a5976487939783765385417590943075a86574976487a387938493978390837653706254b15091854195b054b07590a3b863b460b4976498b394b3b493b083ba53)) = box27997_6_gram11_run0 := by decide +kernel

private def box27997_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram11_run0.bind (run row27997Orientation.signs 7 0xb793b7539753b7a875a885a787a5))).map Grid.toRows)
private def box27997_6_gram11_run32 : Option (Grid 12) := box27997_6_gram11_run32Rows.map Grid.ofRows
private theorem box27997_6_gram11_run32_eq : (box27997_6_gram11_run0.bind (run row27997Orientation.signs 7 0xb793b7539753b7a875a885a787a5)) = box27997_6_gram11_run32 := by decide +kernel

private theorem box27997_6_gram11_run : box27997_6_gram10_left.bind (run row27997Orientation.signs 39 0xb793b7539753b7a875a885a787a5976487939783765385417590943075a86574976487a387938493978390837653706254b15091854195b054b07590a3b863b460b4976498b394b3b493b083ba53) = box27997_6_gram11_run32 :=
  run_from_eq row27997Orientation.signs 32 7 0xb793b7539753b7a875a885a787a5976487939783765385417590943075a86574976487a387938493978390837653706254b15091854195b054b07590a3b863b460b4976498b394b3b493b083ba53 box27997_6_gram11_run0_eq (box27997_6_gram11_run32_eq)

def box27997_6_gram11 : Tree 12 := .close 39 0xb793b7539753b7a875a885a787a5976487939783765385417590943075a86574976487a387938493978390837653706254b15091854195b054b07590a3b863b460b4976498b394b3b493b083ba53
private theorem box27997_6_gram11_checked : box27997_6_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27997_6_gram11_run (by decide +kernel)

private def box27997_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram10_right.bind (run row27997Orientation.signs 4 0x10b3b031b053b043))).map Grid.toRows)
private def box27997_6_gram12_run0 : Option (Grid 12) := box27997_6_gram12_run0Rows.map Grid.ofRows
private theorem box27997_6_gram12_run0_eq : (box27997_6_gram10_right.bind (run row27997Orientation.signs 4 0x10b3b031b053b043)) = box27997_6_gram12_run0 := by decide +kernel

private theorem box27997_6_gram12_run : box27997_6_gram10_right.bind (run row27997Orientation.signs 4 0x10b3b031b053b043) = box27997_6_gram12_run0 :=
  box27997_6_gram12_run0_eq

def box27997_6_gram12 : Tree 12 := .close 4 0x10b3b031b053b043
private theorem box27997_6_gram12_checked : box27997_6_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27997_6_gram12_run (by decide +kernel)

def box27997_6_gram10 : Tree 12 := .split 12 0x765363b465b165915091b481b451549095b150b1b691b091 3 11 (-89930292986378) box27997_6_gram11 box27997_6_gram12
private theorem box27997_6_gram10_checked : box27997_6_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_6_gram10_run box27997_6_gram10_left_eq box27997_6_gram10_right_eq box27997_6_gram11_checked box27997_6_gram12_checked

private def box27997_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a17486a1a6916591a48171a9a6b56184a6749764849395b165b1b69186916591a981a48198319431a9b8a1b591b5b19595b1ba81))).map Grid.toRows)
private def box27997_6_gram13_run0 : Option (Grid 12) := box27997_6_gram13_run0Rows.map Grid.ofRows
private theorem box27997_6_gram13_run0_eq : (box27997_6_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a17486a1a6916591a48171a9a6b56184a6749764849395b165b1b69186916591a981a48198319431a9b8a1b591b5b19595b1ba81)) = box27997_6_gram13_run0 := by decide +kernel

private theorem box27997_6_gram13_run : box27997_6_gram9_right.bind (run row27997Orientation.signs 29 0x61a56184a674a17486a1a6916591a48171a9a6b56184a6749764849395b165b1b69186916591a981a48198319431a9b8a1b591b5b19595b1ba81) = box27997_6_gram13_run0 :=
  box27997_6_gram13_run0_eq

def box27997_6_gram13 : Tree 12 := .close 29 0x61a56184a674a17486a1a6916591a48171a9a6b56184a6749764849395b165b1b69186916591a981a48198319431a9b8a1b591b5b19595b1ba81
private theorem box27997_6_gram13_checked : box27997_6_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_6_gram13_run (by decide +kernel)

def box27997_6_gram9 : Tree 12 := .split 1 0xb493 1 11 (109573561417417) box27997_6_gram10 box27997_6_gram13
private theorem box27997_6_gram9_checked : box27997_6_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_6_gram9_run box27997_6_gram9_left_eq box27997_6_gram9_right_eq box27997_6_gram10_checked box27997_6_gram13_checked

private def box27997_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram8_right.bind (run row27997Orientation.signs 32 0x61a8a19595b3a672a291a961926195b021907640a9b8b398a1b56184608498b380b3b053a67250b1a6918691a291ba8192612190b398b198618498b3b083869192612160a698b3986184608498b38691a9b8b39898b3b093))).map Grid.toRows)
private def box27997_6_gram14_run0 : Option (Grid 12) := box27997_6_gram14_run0Rows.map Grid.ofRows
private theorem box27997_6_gram14_run0_eq : (box27997_6_gram8_right.bind (run row27997Orientation.signs 32 0x61a8a19595b3a672a291a961926195b021907640a9b8b398a1b56184608498b380b3b053a67250b1a6918691a291ba8192612190b398b198618498b3b083869192612160a698b3986184608498b38691a9b8b39898b3b093)) = box27997_6_gram14_run0 := by decide +kernel

private def box27997_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_6_gram14_run0.bind (run row27997Orientation.signs 12 0x61a8a19595b3a672a291a961926195b021907640a9b8b398))).map Grid.toRows)
private def box27997_6_gram14_run32 : Option (Grid 12) := box27997_6_gram14_run32Rows.map Grid.ofRows
private theorem box27997_6_gram14_run32_eq : (box27997_6_gram14_run0.bind (run row27997Orientation.signs 12 0x61a8a19595b3a672a291a961926195b021907640a9b8b398)) = box27997_6_gram14_run32 := by decide +kernel

private theorem box27997_6_gram14_run : box27997_6_gram8_right.bind (run row27997Orientation.signs 44 0x61a8a19595b3a672a291a961926195b021907640a9b8b398a1b56184608498b380b3b053a67250b1a6918691a291ba8192612190b398b198618498b3b083869192612160a698b3986184608498b38691a9b8b39898b3b093) = box27997_6_gram14_run32 :=
  run_from_eq row27997Orientation.signs 32 12 0x61a8a19595b3a672a291a961926195b021907640a9b8b398a1b56184608498b380b3b053a67250b1a6918691a291ba8192612190b398b198618498b3b083869192612160a698b3986184608498b38691a9b8b39898b3b093 box27997_6_gram14_run0_eq (box27997_6_gram14_run32_eq)

def box27997_6_gram14 : Tree 12 := .close 44 0x61a8a19595b3a672a291a961926195b021907640a9b8b398a1b56184608498b380b3b053a67250b1a6918691a291ba8192612190b398b198618498b3b083869192612160a698b3986184608498b38691a9b8b39898b3b093
private theorem box27997_6_gram14_checked : box27997_6_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_6_gram14_run (by decide +kernel)

def box27997_6_gram8 : Tree 12 := .split 5 0xb19595b1a1b5b195ba81 3 11 (-66641564686245) box27997_6_gram9 box27997_6_gram14
private theorem box27997_6_gram8_checked : box27997_6_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_6_gram8_run box27997_6_gram8_left_eq box27997_6_gram8_right_eq box27997_6_gram9_checked box27997_6_gram14_checked

def box27997_6_gram6 : Tree 12 := .split 0 0x0 1 11 (81714262041156) box27997_6_gram7 box27997_6_gram8
private theorem box27997_6_gram6_checked : box27997_6_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_6_gram6_run box27997_6_gram6_left_eq box27997_6_gram6_right_eq box27997_6_gram7_checked box27997_6_gram8_checked

def box27997_6_gram0 : Tree 12 := .split 8 0x97647032764063409783a08363916091 3 11 (-113219021286511) box27997_6_gram1 box27997_6_gram6
private theorem box27997_6_gram0_checked : box27997_6_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_6_start = true :=
  Tree.checkToFrom_split_eq box27997_6_gram0_run box27997_6_gram0_left_eq box27997_6_gram0_right_eq box27997_6_gram1_checked box27997_6_gram6_checked

def box27997_6 : CoherenceTree 12 := .box box27997_6_gram0

theorem box27997_6_checked : box27997_6.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27997_6_gram0)
    box27997_6_start_eq box27997_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
