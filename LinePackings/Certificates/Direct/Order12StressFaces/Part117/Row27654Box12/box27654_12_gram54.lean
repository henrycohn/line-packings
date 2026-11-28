module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds

/-! # Gram checks for row 27654 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram34_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_12_gram54_run0 : Option (Grid 12) := box27654_12_gram54_run0Rows.map Grid.ofRows
private theorem box27654_12_gram54_run0_eq : (box27654_12_gram34_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_12_gram54_run0 := by decide +kernel

private theorem box27654_12_gram54_run : box27654_12_gram34_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_12_gram54_run0 :=
  box27654_12_gram54_run0_eq

private def box27654_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram54_run0 0 0 0 7 (108250116031866) false).map Grid.toRows)
private def box27654_12_gram54_left : Option (Grid 12) := box27654_12_gram54_leftRows.map Grid.ofRows
private theorem box27654_12_gram54_left_eq : splitChild? row27654Orientation.signs box27654_12_gram54_run0 0 0 0 7 (108250116031866) false = box27654_12_gram54_left := by decide +kernel

private def box27654_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram54_run0 0 0 0 7 (108250116031866) true).map Grid.toRows)
private def box27654_12_gram54_right : Option (Grid 12) := box27654_12_gram54_rightRows.map Grid.ofRows
private theorem box27654_12_gram54_right_eq : splitChild? row27654Orientation.signs box27654_12_gram54_run0 0 0 0 7 (108250116031866) true = box27654_12_gram54_right := by decide +kernel

private def box27654_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram54_left.bind (run row27654Orientation.signs 2 0x42b7b287))).map Grid.toRows)
private def box27654_12_gram55_run0 : Option (Grid 12) := box27654_12_gram55_run0Rows.map Grid.ofRows
private theorem box27654_12_gram55_run0_eq : (box27654_12_gram54_left.bind (run row27654Orientation.signs 2 0x42b7b287)) = box27654_12_gram55_run0 := by decide +kernel

private theorem box27654_12_gram55_run : box27654_12_gram54_left.bind (run row27654Orientation.signs 2 0x42b7b287) = box27654_12_gram55_run0 :=
  box27654_12_gram55_run0_eq

private def box27654_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram55_run0 0 0 1 7 (-70971604988718) false).map Grid.toRows)
private def box27654_12_gram55_left : Option (Grid 12) := box27654_12_gram55_leftRows.map Grid.ofRows
private theorem box27654_12_gram55_left_eq : splitChild? row27654Orientation.signs box27654_12_gram55_run0 0 0 1 7 (-70971604988718) false = box27654_12_gram55_left := by decide +kernel

private def box27654_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram55_run0 0 0 1 7 (-70971604988718) true).map Grid.toRows)
private def box27654_12_gram55_right : Option (Grid 12) := box27654_12_gram55_rightRows.map Grid.ofRows
private theorem box27654_12_gram55_right_eq : splitChild? row27654Orientation.signs box27654_12_gram55_run0 0 0 1 7 (-70971604988718) true = box27654_12_gram55_right := by decide +kernel

private def box27654_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram55_left.bind (run row27654Orientation.signs 32 0xa095a0b490b4b084b9748493b98380739053843287b198714371a4518721b3703270b1709740954073105310b0a5a0952174a05250719741734142704350954091404310b0745074547150714071))).map Grid.toRows)
private def box27654_12_gram56_run0 : Option (Grid 12) := box27654_12_gram56_run0Rows.map Grid.ofRows
private theorem box27654_12_gram56_run0_eq : (box27654_12_gram55_left.bind (run row27654Orientation.signs 32 0xa095a0b490b4b084b9748493b98380739053843287b198714371a4518721b3703270b1709740954073105310b0a5a0952174a05250719741734142704350954091404310b0745074547150714071)) = box27654_12_gram56_run0 := by decide +kernel

private def box27654_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram56_run0.bind (run row27654Orientation.signs 7 0xa095a0b490b4b084b9748493b983))).map Grid.toRows)
private def box27654_12_gram56_run32 : Option (Grid 12) := box27654_12_gram56_run32Rows.map Grid.ofRows
private theorem box27654_12_gram56_run32_eq : (box27654_12_gram56_run0.bind (run row27654Orientation.signs 7 0xa095a0b490b4b084b9748493b983)) = box27654_12_gram56_run32 := by decide +kernel

private theorem box27654_12_gram56_run : box27654_12_gram55_left.bind (run row27654Orientation.signs 39 0xa095a0b490b4b084b9748493b98380739053843287b198714371a4518721b3703270b1709740954073105310b0a5a0952174a05250719741734142704350954091404310b0745074547150714071) = box27654_12_gram56_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0xa095a0b490b4b084b9748493b98380739053843287b198714371a4518721b3703270b1709740954073105310b0a5a0952174a05250719741734142704350954091404310b0745074547150714071 box27654_12_gram56_run0_eq (box27654_12_gram56_run32_eq)

def box27654_12_gram56 : Tree 12 := .close 39 0xa095a0b490b4b084b9748493b98380739053843287b198714371a4518721b3703270b1709740954073105310b0a5a0952174a05250719741734142704350954091404310b0745074547150714071
private theorem box27654_12_gram56_checked : box27654_12_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram56_run (by decide +kernel)

private def box27654_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram55_right.bind (run row27654Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27654_12_gram57_run0 : Option (Grid 12) := box27654_12_gram57_run0Rows.map Grid.ofRows
private theorem box27654_12_gram57_run0_eq : (box27654_12_gram55_right.bind (run row27654Orientation.signs 2 0x51745471)) = box27654_12_gram57_run0 := by decide +kernel

private theorem box27654_12_gram57_run : box27654_12_gram55_right.bind (run row27654Orientation.signs 2 0x51745471) = box27654_12_gram57_run0 :=
  box27654_12_gram57_run0_eq

def box27654_12_gram57 : Tree 12 := .close 2 0x51745471
private theorem box27654_12_gram57_checked : box27654_12_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram57_run (by decide +kernel)

def box27654_12_gram55 : Tree 12 := .split 2 0x42b7b287 1 7 (-70971604988718) box27654_12_gram56 box27654_12_gram57
private theorem box27654_12_gram55_checked : box27654_12_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram55_run box27654_12_gram55_left_eq box27654_12_gram55_right_eq box27654_12_gram56_checked box27654_12_gram57_checked

private theorem box27654_12_gram58_run : box27654_12_gram54_right.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram54_right :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram54_right

private def box27654_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram54_right 0 0 1 7 (-70971604988718) false).map Grid.toRows)
private def box27654_12_gram58_left : Option (Grid 12) := box27654_12_gram58_leftRows.map Grid.ofRows
private theorem box27654_12_gram58_left_eq : splitChild? row27654Orientation.signs box27654_12_gram54_right 0 0 1 7 (-70971604988718) false = box27654_12_gram58_left := by decide +kernel

private def box27654_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram54_right 0 0 1 7 (-70971604988718) true).map Grid.toRows)
private def box27654_12_gram58_right : Option (Grid 12) := box27654_12_gram58_rightRows.map Grid.ofRows
private theorem box27654_12_gram58_right_eq : splitChild? row27654Orientation.signs box27654_12_gram54_right 0 0 1 7 (-70971604988718) true = box27654_12_gram58_right := by decide +kernel

private def box27654_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram58_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_12_gram59_run0 : Option (Grid 12) := box27654_12_gram59_run0Rows.map Grid.ofRows
private theorem box27654_12_gram59_run0_eq : (box27654_12_gram58_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_12_gram59_run0 := by decide +kernel

private theorem box27654_12_gram59_run : box27654_12_gram58_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_12_gram59_run0 :=
  box27654_12_gram59_run0_eq

private def box27654_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram59_run0 0 0 0 7 (113394543344565) false).map Grid.toRows)
private def box27654_12_gram59_left : Option (Grid 12) := box27654_12_gram59_leftRows.map Grid.ofRows
private theorem box27654_12_gram59_left_eq : splitChild? row27654Orientation.signs box27654_12_gram59_run0 0 0 0 7 (113394543344565) false = box27654_12_gram59_left := by decide +kernel

private def box27654_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram59_run0 0 0 0 7 (113394543344565) true).map Grid.toRows)
private def box27654_12_gram59_right : Option (Grid 12) := box27654_12_gram59_rightRows.map Grid.ofRows
private theorem box27654_12_gram59_right_eq : splitChild? row27654Orientation.signs box27654_12_gram59_run0 0 0 0 7 (113394543344565) true = box27654_12_gram59_right := by decide +kernel

private def box27654_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram59_left.bind (run row27654Orientation.signs 3 0xb170b072b287))).map Grid.toRows)
private def box27654_12_gram60_run0 : Option (Grid 12) := box27654_12_gram60_run0Rows.map Grid.ofRows
private theorem box27654_12_gram60_run0_eq : (box27654_12_gram59_left.bind (run row27654Orientation.signs 3 0xb170b072b287)) = box27654_12_gram60_run0 := by decide +kernel

private theorem box27654_12_gram60_run : box27654_12_gram59_left.bind (run row27654Orientation.signs 3 0xb170b072b287) = box27654_12_gram60_run0 :=
  box27654_12_gram60_run0_eq

private def box27654_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram60_run0 0 0 1 7 (-75409949339144) false).map Grid.toRows)
private def box27654_12_gram60_left : Option (Grid 12) := box27654_12_gram60_leftRows.map Grid.ofRows
private theorem box27654_12_gram60_left_eq : splitChild? row27654Orientation.signs box27654_12_gram60_run0 0 0 1 7 (-75409949339144) false = box27654_12_gram60_left := by decide +kernel

private def box27654_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram60_run0 0 0 1 7 (-75409949339144) true).map Grid.toRows)
private def box27654_12_gram60_right : Option (Grid 12) := box27654_12_gram60_rightRows.map Grid.ofRows
private theorem box27654_12_gram60_right_eq : splitChild? row27654Orientation.signs box27654_12_gram60_run0 0 0 1 7 (-75409949339144) true = box27654_12_gram60_right := by decide +kernel

private def box27654_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram60_left.bind (run row27654Orientation.signs 3 0x734143505071))).map Grid.toRows)
private def box27654_12_gram61_run0 : Option (Grid 12) := box27654_12_gram61_run0Rows.map Grid.ofRows
private theorem box27654_12_gram61_run0_eq : (box27654_12_gram60_left.bind (run row27654Orientation.signs 3 0x734143505071)) = box27654_12_gram61_run0 := by decide +kernel

private theorem box27654_12_gram61_run : box27654_12_gram60_left.bind (run row27654Orientation.signs 3 0x734143505071) = box27654_12_gram61_run0 :=
  box27654_12_gram61_run0_eq

private def box27654_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram61_run0 0 0 0 7 (110822329688215) false).map Grid.toRows)
private def box27654_12_gram61_left : Option (Grid 12) := box27654_12_gram61_leftRows.map Grid.ofRows
private theorem box27654_12_gram61_left_eq : splitChild? row27654Orientation.signs box27654_12_gram61_run0 0 0 0 7 (110822329688215) false = box27654_12_gram61_left := by decide +kernel

private def box27654_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram61_run0 0 0 0 7 (110822329688215) true).map Grid.toRows)
private def box27654_12_gram61_right : Option (Grid 12) := box27654_12_gram61_rightRows.map Grid.ofRows
private theorem box27654_12_gram61_right_eq : splitChild? row27654Orientation.signs box27654_12_gram61_run0 0 0 0 7 (110822329688215) true = box27654_12_gram61_right := by decide +kernel

private def box27654_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram61_left.bind (run row27654Orientation.signs 14 0x80b4b0848493b0738073983287324371407192703270974097307310))).map Grid.toRows)
private def box27654_12_gram62_run0 : Option (Grid 12) := box27654_12_gram62_run0Rows.map Grid.ofRows
private theorem box27654_12_gram62_run0_eq : (box27654_12_gram61_left.bind (run row27654Orientation.signs 14 0x80b4b0848493b0738073983287324371407192703270974097307310)) = box27654_12_gram62_run0 := by decide +kernel

private theorem box27654_12_gram62_run : box27654_12_gram61_left.bind (run row27654Orientation.signs 14 0x80b4b0848493b0738073983287324371407192703270974097307310) = box27654_12_gram62_run0 :=
  box27654_12_gram62_run0_eq

def box27654_12_gram62 : Tree 12 := .close 14 0x80b4b0848493b0738073983287324371407192703270974097307310
private theorem box27654_12_gram62_checked : box27654_12_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram62_run (by decide +kernel)

private def box27654_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram61_right.bind (run row27654Orientation.signs 5 0x73414350954042b75071))).map Grid.toRows)
private def box27654_12_gram63_run0 : Option (Grid 12) := box27654_12_gram63_run0Rows.map Grid.ofRows
private theorem box27654_12_gram63_run0_eq : (box27654_12_gram61_right.bind (run row27654Orientation.signs 5 0x73414350954042b75071)) = box27654_12_gram63_run0 := by decide +kernel

private theorem box27654_12_gram63_run : box27654_12_gram61_right.bind (run row27654Orientation.signs 5 0x73414350954042b75071) = box27654_12_gram63_run0 :=
  box27654_12_gram63_run0_eq

private def box27654_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram63_run0 0 0 1 7 (-77629121514357) false).map Grid.toRows)
private def box27654_12_gram63_left : Option (Grid 12) := box27654_12_gram63_leftRows.map Grid.ofRows
private theorem box27654_12_gram63_left_eq : splitChild? row27654Orientation.signs box27654_12_gram63_run0 0 0 1 7 (-77629121514357) false = box27654_12_gram63_left := by decide +kernel

private def box27654_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram63_run0 0 0 1 7 (-77629121514357) true).map Grid.toRows)
private def box27654_12_gram63_right : Option (Grid 12) := box27654_12_gram63_rightRows.map Grid.ofRows
private theorem box27654_12_gram63_right_eq : splitChild? row27654Orientation.signs box27654_12_gram63_run0 0 0 1 7 (-77629121514357) true = box27654_12_gram63_right := by decide +kernel

private def box27654_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram63_left.bind (run row27654Orientation.signs 18 0xa095a0b4b08484939053985295404310507492539053853284325471b071407132707310))).map Grid.toRows)
private def box27654_12_gram64_run0 : Option (Grid 12) := box27654_12_gram64_run0Rows.map Grid.ofRows
private theorem box27654_12_gram64_run0_eq : (box27654_12_gram63_left.bind (run row27654Orientation.signs 18 0xa095a0b4b08484939053985295404310507492539053853284325471b071407132707310)) = box27654_12_gram64_run0 := by decide +kernel

private theorem box27654_12_gram64_run : box27654_12_gram63_left.bind (run row27654Orientation.signs 18 0xa095a0b4b08484939053985295404310507492539053853284325471b071407132707310) = box27654_12_gram64_run0 :=
  box27654_12_gram64_run0_eq

def box27654_12_gram64 : Tree 12 := .close 18 0xa095a0b4b08484939053985295404310507492539053853284325471b071407132707310
private theorem box27654_12_gram64_checked : box27654_12_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram64_run (by decide +kernel)

private def box27654_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram63_right.bind (run row27654Orientation.signs 16 0xb0848493b0738073985287328532843243714071b37092703270974097307310))).map Grid.toRows)
private def box27654_12_gram65_run0 : Option (Grid 12) := box27654_12_gram65_run0Rows.map Grid.ofRows
private theorem box27654_12_gram65_run0_eq : (box27654_12_gram63_right.bind (run row27654Orientation.signs 16 0xb0848493b0738073985287328532843243714071b37092703270974097307310)) = box27654_12_gram65_run0 := by decide +kernel

private theorem box27654_12_gram65_run : box27654_12_gram63_right.bind (run row27654Orientation.signs 16 0xb0848493b0738073985287328532843243714071b37092703270974097307310) = box27654_12_gram65_run0 :=
  box27654_12_gram65_run0_eq

def box27654_12_gram65 : Tree 12 := .close 16 0xb0848493b0738073985287328532843243714071b37092703270974097307310
private theorem box27654_12_gram65_checked : box27654_12_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram65_run (by decide +kernel)

def box27654_12_gram63 : Tree 12 := .split 5 0x73414350954042b75071 1 7 (-77629121514357) box27654_12_gram64 box27654_12_gram65
private theorem box27654_12_gram63_checked : box27654_12_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram63_run box27654_12_gram63_left_eq box27654_12_gram63_right_eq box27654_12_gram64_checked box27654_12_gram65_checked

def box27654_12_gram61 : Tree 12 := .split 3 0x734143505071 0 7 (110822329688215) box27654_12_gram62 box27654_12_gram63
private theorem box27654_12_gram61_checked : box27654_12_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram61_run box27654_12_gram61_left_eq box27654_12_gram61_right_eq box27654_12_gram62_checked box27654_12_gram63_checked

private def box27654_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram60_right.bind (run row27654Orientation.signs 25 0xb0848493b0738073b372985285328432b2814371427192318721327021704350425021509540731050745471507140717351))).map Grid.toRows)
private def box27654_12_gram66_run0 : Option (Grid 12) := box27654_12_gram66_run0Rows.map Grid.ofRows
private theorem box27654_12_gram66_run0_eq : (box27654_12_gram60_right.bind (run row27654Orientation.signs 25 0xb0848493b0738073b372985285328432b2814371427192318721327021704350425021509540731050745471507140717351)) = box27654_12_gram66_run0 := by decide +kernel

private theorem box27654_12_gram66_run : box27654_12_gram60_right.bind (run row27654Orientation.signs 25 0xb0848493b0738073b372985285328432b2814371427192318721327021704350425021509540731050745471507140717351) = box27654_12_gram66_run0 :=
  box27654_12_gram66_run0_eq

def box27654_12_gram66 : Tree 12 := .close 25 0xb0848493b0738073b372985285328432b2814371427192318721327021704350425021509540731050745471507140717351
private theorem box27654_12_gram66_checked : box27654_12_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram66_run (by decide +kernel)

def box27654_12_gram60 : Tree 12 := .split 3 0xb170b072b287 1 7 (-75409949339144) box27654_12_gram61 box27654_12_gram66
private theorem box27654_12_gram60_checked : box27654_12_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram60_run box27654_12_gram60_left_eq box27654_12_gram60_right_eq box27654_12_gram61_checked box27654_12_gram66_checked

private def box27654_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram59_right.bind (run row27654Orientation.signs 2 0x95405071))).map Grid.toRows)
private def box27654_12_gram67_run0 : Option (Grid 12) := box27654_12_gram67_run0Rows.map Grid.ofRows
private theorem box27654_12_gram67_run0_eq : (box27654_12_gram59_right.bind (run row27654Orientation.signs 2 0x95405071)) = box27654_12_gram67_run0 := by decide +kernel

private theorem box27654_12_gram67_run : box27654_12_gram59_right.bind (run row27654Orientation.signs 2 0x95405071) = box27654_12_gram67_run0 :=
  box27654_12_gram67_run0_eq

private def box27654_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram67_run0 0 0 1 7 (-75409949339144) false).map Grid.toRows)
private def box27654_12_gram67_left : Option (Grid 12) := box27654_12_gram67_leftRows.map Grid.ofRows
private theorem box27654_12_gram67_left_eq : splitChild? row27654Orientation.signs box27654_12_gram67_run0 0 0 1 7 (-75409949339144) false = box27654_12_gram67_left := by decide +kernel

private def box27654_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram67_run0 0 0 1 7 (-75409949339144) true).map Grid.toRows)
private def box27654_12_gram67_right : Option (Grid 12) := box27654_12_gram67_rightRows.map Grid.ofRows
private theorem box27654_12_gram67_right_eq : splitChild? row27654Orientation.signs box27654_12_gram67_run0 0 0 1 7 (-75409949339144) true = box27654_12_gram67_right := by decide +kernel

private def box27654_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram67_left.bind (run row27654Orientation.signs 32 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053a8718471a751a451b941b9a0a490b170a1509540b0a950b791a5b0a5a0958475a175a7b4a0b48493b98390539852843287b18571b071b321a490b270b17050b7b0a5a095b175a0b487b1a451b170a150b5409540b0a5a0959053a052a29592533270b54095409053b072734143509540b28790535471b0715071872121707310))).map Grid.toRows)
private def box27654_12_gram68_run0 : Option (Grid 12) := box27654_12_gram68_run0Rows.map Grid.ofRows
private theorem box27654_12_gram68_run0_eq : (box27654_12_gram67_left.bind (run row27654Orientation.signs 32 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053a8718471a751a451b941b9a0a490b170a1509540b0a950b791a5b0a5a0958475a175a7b4a0b48493b98390539852843287b18571b071b321a490b270b17050b7b0a5a095b175a0b487b1a451b170a150b5409540b0a5a0959053a052a29592533270b54095409053b072734143509540b28790535471b0715071872121707310)) = box27654_12_gram68_run0 := by decide +kernel

private def box27654_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram68_run0.bind (run row27654Orientation.signs 32 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053a8718471a751a451b941b9a0a490b170a1509540b0a950b791a5b0a5a0958475a175a7b4a0b48493b98390539852843287b18571b071b321a490b270b17050b7))).map Grid.toRows)
private def box27654_12_gram68_run32 : Option (Grid 12) := box27654_12_gram68_run32Rows.map Grid.ofRows
private theorem box27654_12_gram68_run32_eq : (box27654_12_gram68_run0.bind (run row27654Orientation.signs 32 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053a8718471a751a451b941b9a0a490b170a1509540b0a950b791a5b0a5a0958475a175a7b4a0b48493b98390539852843287b18571b071b321a490b270b17050b7)) = box27654_12_gram68_run32 := by decide +kernel

private def box27654_12_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram68_run32.bind (run row27654Orientation.signs 24 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053))).map Grid.toRows)
private def box27654_12_gram68_run64 : Option (Grid 12) := box27654_12_gram68_run64Rows.map Grid.ofRows
private theorem box27654_12_gram68_run64_eq : (box27654_12_gram68_run32.bind (run row27654Orientation.signs 24 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053)) = box27654_12_gram68_run64 := by decide +kernel

private theorem box27654_12_gram68_run : box27654_12_gram67_left.bind (run row27654Orientation.signs 88 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053a8718471a751a451b941b9a0a490b170a1509540b0a950b791a5b0a5a0958475a175a7b4a0b48493b98390539852843287b18571b071b321a490b270b17050b7b0a5a095b175a0b487b1a451b170a150b5409540b0a5a0959053a052a29592533270b54095409053b072734143509540b28790535471b0715071872121707310) = box27654_12_gram68_run64 :=
  run_from_eq row27654Orientation.signs 32 56 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053a8718471a751a451b941b9a0a490b170a1509540b0a950b791a5b0a5a0958475a175a7b4a0b48493b98390539852843287b18571b071b321a490b270b17050b7b0a5a095b175a0b487b1a451b170a150b5409540b0a5a0959053a052a29592533270b54095409053b072734143509540b28790535471b0715071872121707310 box27654_12_gram68_run0_eq (run_from_eq row27654Orientation.signs 32 24 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053a8718471a751a451b941b9a0a490b170a1509540b0a950b791a5b0a5a0958475a175a7b4a0b48493b98390539852843287b18571b071b321a490b270b17050b7 box27654_12_gram68_run32_eq (box27654_12_gram68_run64_eq))

def box27654_12_gram68 : Tree 12 := .close 88 0xb0a4a094b084905380535071a451a4908490a1709840954095ba85ba40a950b7a095a475a175a7b4a0b4b0a480949053a8718471a751a451b941b9a0a490b170a1509540b0a950b791a5b0a5a0958475a175a7b4a0b48493b98390539852843287b18571b071b321a490b270b17050b7b0a5a095b175a0b487b1a451b170a150b5409540b0a5a0959053a052a29592533270b54095409053b072734143509540b28790535471b0715071872121707310
private theorem box27654_12_gram68_checked : box27654_12_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram68_run (by decide +kernel)

private def box27654_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram67_right.bind (run row27654Orientation.signs 8 0x954090539540a475b174547150717351))).map Grid.toRows)
private def box27654_12_gram69_run0 : Option (Grid 12) := box27654_12_gram69_run0Rows.map Grid.ofRows
private theorem box27654_12_gram69_run0_eq : (box27654_12_gram67_right.bind (run row27654Orientation.signs 8 0x954090539540a475b174547150717351)) = box27654_12_gram69_run0 := by decide +kernel

private theorem box27654_12_gram69_run : box27654_12_gram67_right.bind (run row27654Orientation.signs 8 0x954090539540a475b174547150717351) = box27654_12_gram69_run0 :=
  box27654_12_gram69_run0_eq

private def box27654_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram69_run0 0 0 0 7 (115966757000914) false).map Grid.toRows)
private def box27654_12_gram69_left : Option (Grid 12) := box27654_12_gram69_leftRows.map Grid.ofRows
private theorem box27654_12_gram69_left_eq : splitChild? row27654Orientation.signs box27654_12_gram69_run0 0 0 0 7 (115966757000914) false = box27654_12_gram69_left := by decide +kernel

private def box27654_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram69_run0 0 0 0 7 (115966757000914) true).map Grid.toRows)
private def box27654_12_gram69_right : Option (Grid 12) := box27654_12_gram69_rightRows.map Grid.ofRows
private theorem box27654_12_gram69_right_eq : splitChild? row27654Orientation.signs box27654_12_gram69_run0 0 0 0 7 (115966757000914) true = box27654_12_gram69_right := by decide +kernel

private theorem box27654_12_gram70_run : box27654_12_gram69_left.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram69_left :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram69_left

private def box27654_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram69_left 0 0 1 7 (-73190777163931) false).map Grid.toRows)
private def box27654_12_gram70_left : Option (Grid 12) := box27654_12_gram70_leftRows.map Grid.ofRows
private theorem box27654_12_gram70_left_eq : splitChild? row27654Orientation.signs box27654_12_gram69_left 0 0 1 7 (-73190777163931) false = box27654_12_gram70_left := by decide +kernel

private def box27654_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram69_left 0 0 1 7 (-73190777163931) true).map Grid.toRows)
private def box27654_12_gram70_right : Option (Grid 12) := box27654_12_gram70_rightRows.map Grid.ofRows
private theorem box27654_12_gram70_right_eq : splitChild? row27654Orientation.signs box27654_12_gram69_left 0 0 1 7 (-73190777163931) true = box27654_12_gram70_right := by decide +kernel

private def box27654_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram70_left.bind (run row27654Orientation.signs 15 0xa095a0b4b0848493987143509740954091405074b0715071407187212170))).map Grid.toRows)
private def box27654_12_gram71_run0 : Option (Grid 12) := box27654_12_gram71_run0Rows.map Grid.ofRows
private theorem box27654_12_gram71_run0_eq : (box27654_12_gram70_left.bind (run row27654Orientation.signs 15 0xa095a0b4b0848493987143509740954091405074b0715071407187212170)) = box27654_12_gram71_run0 := by decide +kernel

private theorem box27654_12_gram71_run : box27654_12_gram70_left.bind (run row27654Orientation.signs 15 0xa095a0b4b0848493987143509740954091405074b0715071407187212170) = box27654_12_gram71_run0 :=
  box27654_12_gram71_run0_eq

def box27654_12_gram71 : Tree 12 := .close 15 0xa095a0b4b0848493987143509740954091405074b0715071407187212170
private theorem box27654_12_gram71_checked : box27654_12_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram71_run (by decide +kernel)

private def box27654_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram70_right.bind (run row27654Orientation.signs 15 0xb084b0748493b07380739852873285328432437140719270327097307310))).map Grid.toRows)
private def box27654_12_gram72_run0 : Option (Grid 12) := box27654_12_gram72_run0Rows.map Grid.ofRows
private theorem box27654_12_gram72_run0_eq : (box27654_12_gram70_right.bind (run row27654Orientation.signs 15 0xb084b0748493b07380739852873285328432437140719270327097307310)) = box27654_12_gram72_run0 := by decide +kernel

private theorem box27654_12_gram72_run : box27654_12_gram70_right.bind (run row27654Orientation.signs 15 0xb084b0748493b07380739852873285328432437140719270327097307310) = box27654_12_gram72_run0 :=
  box27654_12_gram72_run0_eq

def box27654_12_gram72 : Tree 12 := .close 15 0xb084b0748493b07380739852873285328432437140719270327097307310
private theorem box27654_12_gram72_checked : box27654_12_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram72_run (by decide +kernel)

def box27654_12_gram70 : Tree 12 := .split 0 0x0 1 7 (-73190777163931) box27654_12_gram71 box27654_12_gram72
private theorem box27654_12_gram70_checked : box27654_12_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram70_run box27654_12_gram70_left_eq box27654_12_gram70_right_eq box27654_12_gram71_checked box27654_12_gram72_checked

private def box27654_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram69_right.bind (run row27654Orientation.signs 32 0xb980b94080b9b0a940a990b8b9a5b0a5a095a475a7b4a0b4b983b571b071a751a451b32198b0a490b270b170a150b940b5409540b0a950b7b0a5a095b175a175a7b4a0b4b983905398528532a451b321b9a0a490b2703270b170a150b5409540b0a5a09592539053a052734143509540a29592539053b0715071327021707310))).map Grid.toRows)
private def box27654_12_gram73_run0 : Option (Grid 12) := box27654_12_gram73_run0Rows.map Grid.ofRows
private theorem box27654_12_gram73_run0_eq : (box27654_12_gram69_right.bind (run row27654Orientation.signs 32 0xb980b94080b9b0a940a990b8b9a5b0a5a095a475a7b4a0b4b983b571b071a751a451b32198b0a490b270b170a150b940b5409540b0a950b7b0a5a095b175a175a7b4a0b4b983905398528532a451b321b9a0a490b2703270b170a150b5409540b0a5a09592539053a052734143509540a29592539053b0715071327021707310)) = box27654_12_gram73_run0 := by decide +kernel

private def box27654_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram73_run0.bind (run row27654Orientation.signs 32 0xb980b94080b9b0a940a990b8b9a5b0a5a095a475a7b4a0b4b983b571b071a751a451b32198b0a490b270b170a150b940b5409540b0a950b7b0a5a095b175a175))).map Grid.toRows)
private def box27654_12_gram73_run32 : Option (Grid 12) := box27654_12_gram73_run32Rows.map Grid.ofRows
private theorem box27654_12_gram73_run32_eq : (box27654_12_gram73_run0.bind (run row27654Orientation.signs 32 0xb980b94080b9b0a940a990b8b9a5b0a5a095a475a7b4a0b4b983b571b071a751a451b32198b0a490b270b170a150b940b5409540b0a950b7b0a5a095b175a175)) = box27654_12_gram73_run32 := by decide +kernel

private theorem box27654_12_gram73_run : box27654_12_gram69_right.bind (run row27654Orientation.signs 64 0xb980b94080b9b0a940a990b8b9a5b0a5a095a475a7b4a0b4b983b571b071a751a451b32198b0a490b270b170a150b940b5409540b0a950b7b0a5a095b175a175a7b4a0b4b983905398528532a451b321b9a0a490b2703270b170a150b5409540b0a5a09592539053a052734143509540a29592539053b0715071327021707310) = box27654_12_gram73_run32 :=
  run_from_eq row27654Orientation.signs 32 32 0xb980b94080b9b0a940a990b8b9a5b0a5a095a475a7b4a0b4b983b571b071a751a451b32198b0a490b270b170a150b940b5409540b0a950b7b0a5a095b175a175a7b4a0b4b983905398528532a451b321b9a0a490b2703270b170a150b5409540b0a5a09592539053a052734143509540a29592539053b0715071327021707310 box27654_12_gram73_run0_eq (box27654_12_gram73_run32_eq)

def box27654_12_gram73 : Tree 12 := .close 64 0xb980b94080b9b0a940a990b8b9a5b0a5a095a475a7b4a0b4b983b571b071a751a451b32198b0a490b270b170a150b940b5409540b0a950b7b0a5a095b175a175a7b4a0b4b983905398528532a451b321b9a0a490b2703270b170a150b5409540b0a5a09592539053a052734143509540a29592539053b0715071327021707310
private theorem box27654_12_gram73_checked : box27654_12_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram73_run (by decide +kernel)

def box27654_12_gram69 : Tree 12 := .split 8 0x954090539540a475b174547150717351 0 7 (115966757000914) box27654_12_gram70 box27654_12_gram73
private theorem box27654_12_gram69_checked : box27654_12_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram69_run box27654_12_gram69_left_eq box27654_12_gram69_right_eq box27654_12_gram70_checked box27654_12_gram73_checked

def box27654_12_gram67 : Tree 12 := .split 2 0x95405071 1 7 (-75409949339144) box27654_12_gram68 box27654_12_gram69
private theorem box27654_12_gram67_checked : box27654_12_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram67_run box27654_12_gram67_left_eq box27654_12_gram67_right_eq box27654_12_gram68_checked box27654_12_gram69_checked

def box27654_12_gram59 : Tree 12 := .split 1 0x5471 0 7 (113394543344565) box27654_12_gram60 box27654_12_gram67
private theorem box27654_12_gram59_checked : box27654_12_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram59_run box27654_12_gram59_left_eq box27654_12_gram59_right_eq box27654_12_gram60_checked box27654_12_gram67_checked

private def box27654_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram58_right.bind (run row27654Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27654_12_gram74_run0 : Option (Grid 12) := box27654_12_gram74_run0Rows.map Grid.ofRows
private theorem box27654_12_gram74_run0_eq : (box27654_12_gram58_right.bind (run row27654Orientation.signs 2 0x51745471)) = box27654_12_gram74_run0 := by decide +kernel

private theorem box27654_12_gram74_run : box27654_12_gram58_right.bind (run row27654Orientation.signs 2 0x51745471) = box27654_12_gram74_run0 :=
  box27654_12_gram74_run0_eq

def box27654_12_gram74 : Tree 12 := .close 2 0x51745471
private theorem box27654_12_gram74_checked : box27654_12_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram74_run (by decide +kernel)

def box27654_12_gram58 : Tree 12 := .split 0 0x0 1 7 (-70971604988718) box27654_12_gram59 box27654_12_gram74
private theorem box27654_12_gram58_checked : box27654_12_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram58_run box27654_12_gram58_left_eq box27654_12_gram58_right_eq box27654_12_gram59_checked box27654_12_gram74_checked

def box27654_12_gram54 : Tree 12 := .split 1 0xb174 0 7 (108250116031866) box27654_12_gram55 box27654_12_gram58
theorem box27654_12_gram54_checked : box27654_12_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram54_run box27654_12_gram54_left_eq box27654_12_gram54_right_eq box27654_12_gram55_checked box27654_12_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
