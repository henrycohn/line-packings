module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram106_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27658_4_gram128_run0 : Option (Grid 12) := box27658_4_gram128_run0Rows.map Grid.ofRows
private theorem box27658_4_gram128_run0_eq : (box27658_4_gram106_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_4_gram128_run0 := by decide +kernel

private theorem box27658_4_gram128_run : box27658_4_gram106_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_4_gram128_run0 :=
  box27658_4_gram128_run0_eq

private def box27658_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram128_run0 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27658_4_gram128_left : Option (Grid 12) := box27658_4_gram128_leftRows.map Grid.ofRows
private theorem box27658_4_gram128_left_eq : splitChild? row27658Orientation.signs box27658_4_gram128_run0 0 0 0 7 (158702531986860) false = box27658_4_gram128_left := by decide +kernel

private def box27658_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram128_run0 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27658_4_gram128_right : Option (Grid 12) := box27658_4_gram128_rightRows.map Grid.ofRows
private theorem box27658_4_gram128_right_eq : splitChild? row27658Orientation.signs box27658_4_gram128_run0 0 0 0 7 (158702531986860) true = box27658_4_gram128_right := by decide +kernel

private theorem box27658_4_gram129_run : box27658_4_gram128_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram128_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram128_left

private def box27658_4_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram128_left 0 0 1 7 (-50915450213825) false).map Grid.toRows)
private def box27658_4_gram129_left : Option (Grid 12) := box27658_4_gram129_leftRows.map Grid.ofRows
private theorem box27658_4_gram129_left_eq : splitChild? row27658Orientation.signs box27658_4_gram128_left 0 0 1 7 (-50915450213825) false = box27658_4_gram129_left := by decide +kernel

private def box27658_4_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram128_left 0 0 1 7 (-50915450213825) true).map Grid.toRows)
private def box27658_4_gram129_right : Option (Grid 12) := box27658_4_gram129_rightRows.map Grid.ofRows
private theorem box27658_4_gram129_right_eq : splitChild? row27658Orientation.signs box27658_4_gram128_left 0 0 1 7 (-50915450213825) true = box27658_4_gram129_right := by decide +kernel

private theorem box27658_4_gram130_run : box27658_4_gram129_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram129_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram129_left

private def box27658_4_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram129_left 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27658_4_gram130_left : Option (Grid 12) := box27658_4_gram130_leftRows.map Grid.ofRows
private theorem box27658_4_gram130_left_eq : splitChild? row27658Orientation.signs box27658_4_gram129_left 0 0 0 7 (135236266643701) false = box27658_4_gram130_left := by decide +kernel

private def box27658_4_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram129_left 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27658_4_gram130_right : Option (Grid 12) := box27658_4_gram130_rightRows.map Grid.ofRows
private theorem box27658_4_gram130_right_eq : splitChild? row27658Orientation.signs box27658_4_gram129_left 0 0 0 7 (135236266643701) true = box27658_4_gram130_right := by decide +kernel

private theorem box27658_4_gram131_run : box27658_4_gram130_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram130_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram130_left

private def box27658_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram130_left 0 0 1 7 (-63975794646183) false).map Grid.toRows)
private def box27658_4_gram131_left : Option (Grid 12) := box27658_4_gram131_leftRows.map Grid.ofRows
private theorem box27658_4_gram131_left_eq : splitChild? row27658Orientation.signs box27658_4_gram130_left 0 0 1 7 (-63975794646183) false = box27658_4_gram131_left := by decide +kernel

private def box27658_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram130_left 0 0 1 7 (-63975794646183) true).map Grid.toRows)
private def box27658_4_gram131_right : Option (Grid 12) := box27658_4_gram131_rightRows.map Grid.ofRows
private theorem box27658_4_gram131_right_eq : splitChild? row27658Orientation.signs box27658_4_gram130_left 0 0 1 7 (-63975794646183) true = box27658_4_gram131_right := by decide +kernel

private def box27658_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram131_left.bind (run row27658Orientation.signs 4 0xb384435095405071))).map Grid.toRows)
private def box27658_4_gram132_run0 : Option (Grid 12) := box27658_4_gram132_run0Rows.map Grid.ofRows
private theorem box27658_4_gram132_run0_eq : (box27658_4_gram131_left.bind (run row27658Orientation.signs 4 0xb384435095405071)) = box27658_4_gram132_run0 := by decide +kernel

private theorem box27658_4_gram132_run : box27658_4_gram131_left.bind (run row27658Orientation.signs 4 0xb384435095405071) = box27658_4_gram132_run0 :=
  box27658_4_gram132_run0_eq

private def box27658_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram132_run0 0 0 0 7 (123503133972122) false).map Grid.toRows)
private def box27658_4_gram132_left : Option (Grid 12) := box27658_4_gram132_leftRows.map Grid.ofRows
private theorem box27658_4_gram132_left_eq : splitChild? row27658Orientation.signs box27658_4_gram132_run0 0 0 0 7 (123503133972122) false = box27658_4_gram132_left := by decide +kernel

private def box27658_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram132_run0 0 0 0 7 (123503133972122) true).map Grid.toRows)
private def box27658_4_gram132_right : Option (Grid 12) := box27658_4_gram132_rightRows.map Grid.ofRows
private theorem box27658_4_gram132_right_eq : splitChild? row27658Orientation.signs box27658_4_gram132_run0 0 0 0 7 (123503133972122) true = box27658_4_gram132_right := by decide +kernel

private def box27658_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram132_left.bind (run row27658Orientation.signs 5 0x21309753765332707310))).map Grid.toRows)
private def box27658_4_gram133_run0 : Option (Grid 12) := box27658_4_gram133_run0Rows.map Grid.ofRows
private theorem box27658_4_gram133_run0_eq : (box27658_4_gram132_left.bind (run row27658Orientation.signs 5 0x21309753765332707310)) = box27658_4_gram133_run0 := by decide +kernel

private theorem box27658_4_gram133_run : box27658_4_gram132_left.bind (run row27658Orientation.signs 5 0x21309753765332707310) = box27658_4_gram133_run0 :=
  box27658_4_gram133_run0_eq

private def box27658_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram133_run0 0 0 1 7 (-70505966862362) false).map Grid.toRows)
private def box27658_4_gram133_left : Option (Grid 12) := box27658_4_gram133_leftRows.map Grid.ofRows
private theorem box27658_4_gram133_left_eq : splitChild? row27658Orientation.signs box27658_4_gram133_run0 0 0 1 7 (-70505966862362) false = box27658_4_gram133_left := by decide +kernel

private def box27658_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram133_run0 0 0 1 7 (-70505966862362) true).map Grid.toRows)
private def box27658_4_gram133_right : Option (Grid 12) := box27658_4_gram133_rightRows.map Grid.ofRows
private theorem box27658_4_gram133_right_eq : splitChild? row27658Orientation.signs box27658_4_gram133_run0 0 0 1 7 (-70505966862362) true = box27658_4_gram133_right := by decide +kernel

private def box27658_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram133_left.bind (run row27658Orientation.signs 29 0x21746471b29092704270b1709740b5409540b384b0846132407140312130b0836173807342536152763265328471547143718071507132707310))).map Grid.toRows)
private def box27658_4_gram134_run0 : Option (Grid 12) := box27658_4_gram134_run0Rows.map Grid.ofRows
private theorem box27658_4_gram134_run0_eq : (box27658_4_gram133_left.bind (run row27658Orientation.signs 29 0x21746471b29092704270b1709740b5409540b384b0846132407140312130b0836173807342536152763265328471547143718071507132707310)) = box27658_4_gram134_run0 := by decide +kernel

private theorem box27658_4_gram134_run : box27658_4_gram133_left.bind (run row27658Orientation.signs 29 0x21746471b29092704270b1709740b5409540b384b0846132407140312130b0836173807342536152763265328471547143718071507132707310) = box27658_4_gram134_run0 :=
  box27658_4_gram134_run0_eq

private def box27658_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram134_run0 0 0 0 7 (117636567636332) false).map Grid.toRows)
private def box27658_4_gram134_left : Option (Grid 12) := box27658_4_gram134_leftRows.map Grid.ofRows
private theorem box27658_4_gram134_left_eq : splitChild? row27658Orientation.signs box27658_4_gram134_run0 0 0 0 7 (117636567636332) false = box27658_4_gram134_left := by decide +kernel

private def box27658_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram134_run0 0 0 0 7 (117636567636332) true).map Grid.toRows)
private def box27658_4_gram134_right : Option (Grid 12) := box27658_4_gram134_rightRows.map Grid.ofRows
private theorem box27658_4_gram134_right_eq : splitChild? row27658Orientation.signs box27658_4_gram134_run0 0 0 0 7 (117636567636332) true = box27658_4_gram134_right := by decide +kernel

private def box27658_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram134_left.bind (run row27658Orientation.signs 32 0x21b8b296b6a5b18492536532813284718271b6215321b170b5409540b296b284b08450746573807392539053b64381326132b2814371827152714271407153214270327021707310))).map Grid.toRows)
private def box27658_4_gram135_run0 : Option (Grid 12) := box27658_4_gram135_run0Rows.map Grid.ofRows
private theorem box27658_4_gram135_run0_eq : (box27658_4_gram134_left.bind (run row27658Orientation.signs 32 0x21b8b296b6a5b18492536532813284718271b6215321b170b5409540b296b284b08450746573807392539053b64381326132b2814371827152714271407153214270327021707310)) = box27658_4_gram135_run0 := by decide +kernel

private def box27658_4_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram135_run0.bind (run row27658Orientation.signs 4 0x21b8b296b6a5b184))).map Grid.toRows)
private def box27658_4_gram135_run32 : Option (Grid 12) := box27658_4_gram135_run32Rows.map Grid.ofRows
private theorem box27658_4_gram135_run32_eq : (box27658_4_gram135_run0.bind (run row27658Orientation.signs 4 0x21b8b296b6a5b184)) = box27658_4_gram135_run32 := by decide +kernel

private theorem box27658_4_gram135_run : box27658_4_gram134_left.bind (run row27658Orientation.signs 36 0x21b8b296b6a5b18492536532813284718271b6215321b170b5409540b296b284b08450746573807392539053b64381326132b2814371827152714271407153214270327021707310) = box27658_4_gram135_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x21b8b296b6a5b18492536532813284718271b6215321b170b5409540b296b284b08450746573807392539053b64381326132b2814371827152714271407153214270327021707310 box27658_4_gram135_run0_eq (box27658_4_gram135_run32_eq)

def box27658_4_gram135 : Tree 12 := .close 36 0x21b8b296b6a5b18492536532813284718271b6215321b170b5409540b296b284b08450746573807392539053b64381326132b2814371827152714271407153214270327021707310
private theorem box27658_4_gram135_checked : box27658_4_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram134_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram135_run (by decide +kernel)

private def box27658_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram134_right.bind (run row27658Orientation.signs 32 0xb182b1626152827165bab296b6a5b284b184b673925365328132847182715341b170b740b540954065bab384b0845074b67380739053763281326132b2814371827152714271807150714071532132702170b7407310))).map Grid.toRows)
private def box27658_4_gram136_run0 : Option (Grid 12) := box27658_4_gram136_run0Rows.map Grid.ofRows
private theorem box27658_4_gram136_run0_eq : (box27658_4_gram134_right.bind (run row27658Orientation.signs 32 0xb182b1626152827165bab296b6a5b284b184b673925365328132847182715341b170b740b540954065bab384b0845074b67380739053763281326132b2814371827152714271807150714071532132702170b7407310)) = box27658_4_gram136_run0 := by decide +kernel

private def box27658_4_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram136_run0.bind (run row27658Orientation.signs 11 0xb182b1626152827165bab296b6a5b284b184b6739253))).map Grid.toRows)
private def box27658_4_gram136_run32 : Option (Grid 12) := box27658_4_gram136_run32Rows.map Grid.ofRows
private theorem box27658_4_gram136_run32_eq : (box27658_4_gram136_run0.bind (run row27658Orientation.signs 11 0xb182b1626152827165bab296b6a5b284b184b6739253)) = box27658_4_gram136_run32 := by decide +kernel

private theorem box27658_4_gram136_run : box27658_4_gram134_right.bind (run row27658Orientation.signs 43 0xb182b1626152827165bab296b6a5b284b184b673925365328132847182715341b170b740b540954065bab384b0845074b67380739053763281326132b2814371827152714271807150714071532132702170b7407310) = box27658_4_gram136_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0xb182b1626152827165bab296b6a5b284b184b673925365328132847182715341b170b740b540954065bab384b0845074b67380739053763281326132b2814371827152714271807150714071532132702170b7407310 box27658_4_gram136_run0_eq (box27658_4_gram136_run32_eq)

def box27658_4_gram136 : Tree 12 := .close 43 0xb182b1626152827165bab296b6a5b284b184b673925365328132847182715341b170b740b540954065bab384b0845074b67380739053763281326132b2814371827152714271807150714071532132702170b7407310
private theorem box27658_4_gram136_checked : box27658_4_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram134_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram136_run (by decide +kernel)

def box27658_4_gram134 : Tree 12 := .split 29 0x21746471b29092704270b1709740b5409540b384b0846132407140312130b0836173807342536152763265328471547143718071507132707310 0 7 (117636567636332) box27658_4_gram135 box27658_4_gram136
private theorem box27658_4_gram134_checked : box27658_4_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram133_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram134_run box27658_4_gram134_left_eq box27658_4_gram134_right_eq box27658_4_gram135_checked box27658_4_gram136_checked

private def box27658_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram133_right.bind (run row27658Orientation.signs 32 0xb1a5a165a1b2b18261528271b52165bab5a6b296a26592536532813282715341b6214350954065ba6197b296b284b1849174b6739253905381326132b28182715071b2909270b170b7409740b5409540b0845074b083807380726152763265328132547143718271527142715071407142515321327021707310))).map Grid.toRows)
private def box27658_4_gram137_run0 : Option (Grid 12) := box27658_4_gram137_run0Rows.map Grid.ofRows
private theorem box27658_4_gram137_run0_eq : (box27658_4_gram133_right.bind (run row27658Orientation.signs 32 0xb1a5a165a1b2b18261528271b52165bab5a6b296a26592536532813282715341b6214350954065ba6197b296b284b1849174b6739253905381326132b28182715071b2909270b170b7409740b5409540b0845074b083807380726152763265328132547143718271527142715071407142515321327021707310)) = box27658_4_gram137_run0 := by decide +kernel

private def box27658_4_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram137_run0.bind (run row27658Orientation.signs 29 0xb1a5a165a1b2b18261528271b52165bab5a6b296a26592536532813282715341b6214350954065ba6197b296b284b1849174b673925390538132))).map Grid.toRows)
private def box27658_4_gram137_run32 : Option (Grid 12) := box27658_4_gram137_run32Rows.map Grid.ofRows
private theorem box27658_4_gram137_run32_eq : (box27658_4_gram137_run0.bind (run row27658Orientation.signs 29 0xb1a5a165a1b2b18261528271b52165bab5a6b296a26592536532813282715341b6214350954065ba6197b296b284b1849174b673925390538132)) = box27658_4_gram137_run32 := by decide +kernel

private theorem box27658_4_gram137_run : box27658_4_gram133_right.bind (run row27658Orientation.signs 61 0xb1a5a165a1b2b18261528271b52165bab5a6b296a26592536532813282715341b6214350954065ba6197b296b284b1849174b6739253905381326132b28182715071b2909270b170b7409740b5409540b0845074b083807380726152763265328132547143718271527142715071407142515321327021707310) = box27658_4_gram137_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0xb1a5a165a1b2b18261528271b52165bab5a6b296a26592536532813282715341b6214350954065ba6197b296b284b1849174b6739253905381326132b28182715071b2909270b170b7409740b5409540b0845074b083807380726152763265328132547143718271527142715071407142515321327021707310 box27658_4_gram137_run0_eq (box27658_4_gram137_run32_eq)

def box27658_4_gram137 : Tree 12 := .close 61 0xb1a5a165a1b2b18261528271b52165bab5a6b296a26592536532813282715341b6214350954065ba6197b296b284b1849174b6739253905381326132b28182715071b2909270b170b7409740b5409540b0845074b083807380726152763265328132547143718271527142715071407142515321327021707310
private theorem box27658_4_gram137_checked : box27658_4_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram133_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram137_run (by decide +kernel)

def box27658_4_gram133 : Tree 12 := .split 5 0x21309753765332707310 1 7 (-70505966862362) box27658_4_gram134 box27658_4_gram137
private theorem box27658_4_gram133_checked : box27658_4_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram132_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram133_run box27658_4_gram133_left_eq box27658_4_gram133_right_eq box27658_4_gram134_checked box27658_4_gram137_checked

private def box27658_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram132_right.bind (run row27658Orientation.signs 2 0xb0838071))).map Grid.toRows)
private def box27658_4_gram138_run0 : Option (Grid 12) := box27658_4_gram138_run0Rows.map Grid.ofRows
private theorem box27658_4_gram138_run0_eq : (box27658_4_gram132_right.bind (run row27658Orientation.signs 2 0xb0838071)) = box27658_4_gram138_run0 := by decide +kernel

private theorem box27658_4_gram138_run : box27658_4_gram132_right.bind (run row27658Orientation.signs 2 0xb0838071) = box27658_4_gram138_run0 :=
  box27658_4_gram138_run0_eq

private def box27658_4_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram138_run0 0 0 1 7 (-70505966862362) false).map Grid.toRows)
private def box27658_4_gram138_left : Option (Grid 12) := box27658_4_gram138_leftRows.map Grid.ofRows
private theorem box27658_4_gram138_left_eq : splitChild? row27658Orientation.signs box27658_4_gram138_run0 0 0 1 7 (-70505966862362) false = box27658_4_gram138_left := by decide +kernel

private def box27658_4_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram138_run0 0 0 1 7 (-70505966862362) true).map Grid.toRows)
private def box27658_4_gram138_right : Option (Grid 12) := box27658_4_gram138_rightRows.map Grid.ofRows
private theorem box27658_4_gram138_right_eq : splitChild? row27658Orientation.signs box27658_4_gram138_run0 0 0 1 7 (-70505966862362) true = box27658_4_gram138_right := by decide +kernel

private def box27658_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram138_left.bind (run row27658Orientation.signs 23 0x9540b184b1939053954091409174425097409053534140319540b384867276328571547143718071507132707310))).map Grid.toRows)
private def box27658_4_gram139_run0 : Option (Grid 12) := box27658_4_gram139_run0Rows.map Grid.ofRows
private theorem box27658_4_gram139_run0_eq : (box27658_4_gram138_left.bind (run row27658Orientation.signs 23 0x9540b184b1939053954091409174425097409053534140319540b384867276328571547143718071507132707310)) = box27658_4_gram139_run0 := by decide +kernel

private theorem box27658_4_gram139_run : box27658_4_gram138_left.bind (run row27658Orientation.signs 23 0x9540b184b1939053954091409174425097409053534140319540b384867276328571547143718071507132707310) = box27658_4_gram139_run0 :=
  box27658_4_gram139_run0_eq

private def box27658_4_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram139_run0 0 0 0 7 (129369700307911) false).map Grid.toRows)
private def box27658_4_gram139_left : Option (Grid 12) := box27658_4_gram139_leftRows.map Grid.ofRows
private theorem box27658_4_gram139_left_eq : splitChild? row27658Orientation.signs box27658_4_gram139_run0 0 0 0 7 (129369700307911) false = box27658_4_gram139_left := by decide +kernel

private def box27658_4_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram139_run0 0 0 0 7 (129369700307911) true).map Grid.toRows)
private def box27658_4_gram139_right : Option (Grid 12) := box27658_4_gram139_rightRows.map Grid.ofRows
private theorem box27658_4_gram139_right_eq : splitChild? row27658Orientation.signs box27658_4_gram139_run0 0 0 0 7 (129369700307911) true = box27658_4_gram139_right := by decide +kernel

private def box27658_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram139_left.bind (run row27658Orientation.signs 3 0x403143717310))).map Grid.toRows)
private def box27658_4_gram140_run0 : Option (Grid 12) := box27658_4_gram140_run0Rows.map Grid.ofRows
private theorem box27658_4_gram140_run0_eq : (box27658_4_gram139_left.bind (run row27658Orientation.signs 3 0x403143717310)) = box27658_4_gram140_run0 := by decide +kernel

private theorem box27658_4_gram140_run : box27658_4_gram139_left.bind (run row27658Orientation.signs 3 0x403143717310) = box27658_4_gram140_run0 :=
  box27658_4_gram140_run0_eq

private def box27658_4_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram140_run0 0 0 1 7 (-73771052970452) false).map Grid.toRows)
private def box27658_4_gram140_left : Option (Grid 12) := box27658_4_gram140_leftRows.map Grid.ofRows
private theorem box27658_4_gram140_left_eq : splitChild? row27658Orientation.signs box27658_4_gram140_run0 0 0 1 7 (-73771052970452) false = box27658_4_gram140_left := by decide +kernel

private def box27658_4_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram140_run0 0 0 1 7 (-73771052970452) true).map Grid.toRows)
private def box27658_4_gram140_right : Option (Grid 12) := box27658_4_gram140_rightRows.map Grid.ofRows
private theorem box27658_4_gram140_right_eq : splitChild? row27658Orientation.signs box27658_4_gram140_run0 0 0 1 7 (-73771052970452) true = box27658_4_gram140_right := by decide +kernel

private def box27658_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram140_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175653265ba86b9b6a5b593b673527398536532b781867153419840b7409540b384b184b0846173905376328571847154714371507132707310))).map Grid.toRows)
private def box27658_4_gram141_run0 : Option (Grid 12) := box27658_4_gram141_run0Rows.map Grid.ofRows
private theorem box27658_4_gram141_run0_eq : (box27658_4_gram140_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175653265ba86b9b6a5b593b673527398536532b781867153419840b7409540b384b184b0846173905376328571847154714371507132707310)) = box27658_4_gram141_run0 := by decide +kernel

private def box27658_4_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram141_run0.bind (run row27658Orientation.signs 1 0xb186))).map Grid.toRows)
private def box27658_4_gram141_run32 : Option (Grid 12) := box27658_4_gram141_run32Rows.map Grid.ofRows
private theorem box27658_4_gram141_run32_eq : (box27658_4_gram141_run0.bind (run row27658Orientation.signs 1 0xb186)) = box27658_4_gram141_run32 := by decide +kernel

private theorem box27658_4_gram141_run : box27658_4_gram140_left.bind (run row27658Orientation.signs 33 0xb186b176b6a586756175653265ba86b9b6a5b593b673527398536532b781867153419840b7409540b384b184b0846173905376328571847154714371507132707310) = box27658_4_gram141_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0xb186b176b6a586756175653265ba86b9b6a5b593b673527398536532b781867153419840b7409540b384b184b0846173905376328571847154714371507132707310 box27658_4_gram141_run0_eq (box27658_4_gram141_run32_eq)

def box27658_4_gram141 : Tree 12 := .close 33 0xb186b176b6a586756175653265ba86b9b6a5b593b673527398536532b781867153419840b7409540b384b184b0846173905376328571847154714371507132707310
private theorem box27658_4_gram141_checked : box27658_4_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram140_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram141_run (by decide +kernel)

private def box27658_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram140_right.bind (run row27658Orientation.signs 25 0x65325271217065ba2174b6715341b5904270b7409540b184b084617380739053763284715471537143715071407132707310))).map Grid.toRows)
private def box27658_4_gram142_run0 : Option (Grid 12) := box27658_4_gram142_run0Rows.map Grid.ofRows
private theorem box27658_4_gram142_run0_eq : (box27658_4_gram140_right.bind (run row27658Orientation.signs 25 0x65325271217065ba2174b6715341b5904270b7409540b184b084617380739053763284715471537143715071407132707310)) = box27658_4_gram142_run0 := by decide +kernel

private theorem box27658_4_gram142_run : box27658_4_gram140_right.bind (run row27658Orientation.signs 25 0x65325271217065ba2174b6715341b5904270b7409540b184b084617380739053763284715471537143715071407132707310) = box27658_4_gram142_run0 :=
  box27658_4_gram142_run0_eq

def box27658_4_gram142 : Tree 12 := .close 25 0x65325271217065ba2174b6715341b5904270b7409540b184b084617380739053763284715471537143715071407132707310
private theorem box27658_4_gram142_checked : box27658_4_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram140_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram142_run (by decide +kernel)

def box27658_4_gram140 : Tree 12 := .split 3 0x403143717310 1 7 (-73771052970452) box27658_4_gram141 box27658_4_gram142
private theorem box27658_4_gram140_checked : box27658_4_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram139_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram140_run box27658_4_gram140_left_eq box27658_4_gram140_right_eq box27658_4_gram141_checked box27658_4_gram142_checked

private def box27658_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram139_right.bind (run row27658Orientation.signs 32 0x81b6b176b6a586756175b6736532b781b590b740954065ba86b9b6a5b695b0845273985390536532867153414031b59098409540b084527361739053763243718071507132707310))).map Grid.toRows)
private def box27658_4_gram143_run0 : Option (Grid 12) := box27658_4_gram143_run0Rows.map Grid.ofRows
private theorem box27658_4_gram143_run0_eq : (box27658_4_gram139_right.bind (run row27658Orientation.signs 32 0x81b6b176b6a586756175b6736532b781b590b740954065ba86b9b6a5b695b0845273985390536532867153414031b59098409540b084527361739053763243718071507132707310)) = box27658_4_gram143_run0 := by decide +kernel

private def box27658_4_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram143_run0.bind (run row27658Orientation.signs 4 0x81b6b176b6a58675))).map Grid.toRows)
private def box27658_4_gram143_run32 : Option (Grid 12) := box27658_4_gram143_run32Rows.map Grid.ofRows
private theorem box27658_4_gram143_run32_eq : (box27658_4_gram143_run0.bind (run row27658Orientation.signs 4 0x81b6b176b6a58675)) = box27658_4_gram143_run32 := by decide +kernel

private theorem box27658_4_gram143_run : box27658_4_gram139_right.bind (run row27658Orientation.signs 36 0x81b6b176b6a586756175b6736532b781b590b740954065ba86b9b6a5b695b0845273985390536532867153414031b59098409540b084527361739053763243718071507132707310) = box27658_4_gram143_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x81b6b176b6a586756175b6736532b781b590b740954065ba86b9b6a5b695b0845273985390536532867153414031b59098409540b084527361739053763243718071507132707310 box27658_4_gram143_run0_eq (box27658_4_gram143_run32_eq)

def box27658_4_gram143 : Tree 12 := .close 36 0x81b6b176b6a586756175b6736532b781b590b740954065ba86b9b6a5b695b0845273985390536532867153414031b59098409540b084527361739053763243718071507132707310
private theorem box27658_4_gram143_checked : box27658_4_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram139_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram143_run (by decide +kernel)

def box27658_4_gram139 : Tree 12 := .split 23 0x9540b184b1939053954091409174425097409053534140319540b384867276328571547143718071507132707310 0 7 (129369700307911) box27658_4_gram140 box27658_4_gram143
private theorem box27658_4_gram139_checked : box27658_4_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram138_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram139_run box27658_4_gram139_left_eq box27658_4_gram139_right_eq box27658_4_gram140_checked box27658_4_gram143_checked

private def box27658_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram138_right.bind (run row27658Orientation.signs 13 0x9053403143509540975390535341403143509540547143715071))).map Grid.toRows)
private def box27658_4_gram144_run0 : Option (Grid 12) := box27658_4_gram144_run0Rows.map Grid.ofRows
private theorem box27658_4_gram144_run0_eq : (box27658_4_gram138_right.bind (run row27658Orientation.signs 13 0x9053403143509540975390535341403143509540547143715071)) = box27658_4_gram144_run0 := by decide +kernel

private theorem box27658_4_gram144_run : box27658_4_gram138_right.bind (run row27658Orientation.signs 13 0x9053403143509540975390535341403143509540547143715071) = box27658_4_gram144_run0 :=
  box27658_4_gram144_run0_eq

private def box27658_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram144_run0 0 0 0 7 (129369700307911) false).map Grid.toRows)
private def box27658_4_gram144_left : Option (Grid 12) := box27658_4_gram144_leftRows.map Grid.ofRows
private theorem box27658_4_gram144_left_eq : splitChild? row27658Orientation.signs box27658_4_gram144_run0 0 0 0 7 (129369700307911) false = box27658_4_gram144_left := by decide +kernel

private def box27658_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram144_run0 0 0 0 7 (129369700307911) true).map Grid.toRows)
private def box27658_4_gram144_right : Option (Grid 12) := box27658_4_gram144_rightRows.map Grid.ofRows
private theorem box27658_4_gram144_right_eq : splitChild? row27658Orientation.signs box27658_4_gram144_run0 0 0 0 7 (129369700307911) true = box27658_4_gram144_right := by decide +kernel

private def box27658_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram144_left.bind (run row27658Orientation.signs 32 0xb587b5a6b796b6a5b6848632653285716471827153419740b640b54065ba86b9b0845074b6738132613252714071403186706470827021709840b740b540b384b0846173217380736073867260727632437132707310))).map Grid.toRows)
private def box27658_4_gram145_run0 : Option (Grid 12) := box27658_4_gram145_run0Rows.map Grid.ofRows
private theorem box27658_4_gram145_run0_eq : (box27658_4_gram144_left.bind (run row27658Orientation.signs 32 0xb587b5a6b796b6a5b6848632653285716471827153419740b640b54065ba86b9b0845074b6738132613252714071403186706470827021709840b740b540b384b0846173217380736073867260727632437132707310)) = box27658_4_gram145_run0 := by decide +kernel

private def box27658_4_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram145_run0.bind (run row27658Orientation.signs 11 0xb587b5a6b796b6a5b684863265328571647182715341))).map Grid.toRows)
private def box27658_4_gram145_run32 : Option (Grid 12) := box27658_4_gram145_run32Rows.map Grid.ofRows
private theorem box27658_4_gram145_run32_eq : (box27658_4_gram145_run0.bind (run row27658Orientation.signs 11 0xb587b5a6b796b6a5b684863265328571647182715341)) = box27658_4_gram145_run32 := by decide +kernel

private theorem box27658_4_gram145_run : box27658_4_gram144_left.bind (run row27658Orientation.signs 43 0xb587b5a6b796b6a5b6848632653285716471827153419740b640b54065ba86b9b0845074b6738132613252714071403186706470827021709840b740b540b384b0846173217380736073867260727632437132707310) = box27658_4_gram145_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0xb587b5a6b796b6a5b6848632653285716471827153419740b640b54065ba86b9b0845074b6738132613252714071403186706470827021709840b740b540b384b0846173217380736073867260727632437132707310 box27658_4_gram145_run0_eq (box27658_4_gram145_run32_eq)

def box27658_4_gram145 : Tree 12 := .close 43 0xb587b5a6b796b6a5b6848632653285716471827153419740b640b54065ba86b9b0845074b6738132613252714071403186706470827021709840b740b540b384b0846173217380736073867260727632437132707310
private theorem box27658_4_gram145_checked : box27658_4_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram144_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram145_run (by decide +kernel)

private def box27658_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram144_right.bind (run row27658Orientation.signs 21 0xb781b590b7409540b184b084b1939053534140319540b384917486727632437180715071327097407310))).map Grid.toRows)
private def box27658_4_gram146_run0 : Option (Grid 12) := box27658_4_gram146_run0Rows.map Grid.ofRows
private theorem box27658_4_gram146_run0_eq : (box27658_4_gram144_right.bind (run row27658Orientation.signs 21 0xb781b590b7409540b184b084b1939053534140319540b384917486727632437180715071327097407310)) = box27658_4_gram146_run0 := by decide +kernel

private theorem box27658_4_gram146_run : box27658_4_gram144_right.bind (run row27658Orientation.signs 21 0xb781b590b7409540b184b084b1939053534140319540b384917486727632437180715071327097407310) = box27658_4_gram146_run0 :=
  box27658_4_gram146_run0_eq

private def box27658_4_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram146_run0 0 0 1 7 (-67240880754273) false).map Grid.toRows)
private def box27658_4_gram146_left : Option (Grid 12) := box27658_4_gram146_leftRows.map Grid.ofRows
private theorem box27658_4_gram146_left_eq : splitChild? row27658Orientation.signs box27658_4_gram146_run0 0 0 1 7 (-67240880754273) false = box27658_4_gram146_left := by decide +kernel

private def box27658_4_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram146_run0 0 0 1 7 (-67240880754273) true).map Grid.toRows)
private def box27658_4_gram146_right : Option (Grid 12) := box27658_4_gram146_rightRows.map Grid.ofRows
private theorem box27658_4_gram146_right_eq : splitChild? row27658Orientation.signs box27658_4_gram146_run0 0 0 1 7 (-67240880754273) true = box27658_4_gram146_right := by decide +kernel

private def box27658_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram146_left.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a586756175b5936153954065ba86b9b5a6b376b6a5b6736532b781867153414031b5909840954065bab384b184b084b67361739053763285718471547143718071507132707310))).map Grid.toRows)
private def box27658_4_gram147_run0 : Option (Grid 12) := box27658_4_gram147_run0Rows.map Grid.ofRows
private theorem box27658_4_gram147_run0_eq : (box27658_4_gram146_left.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a586756175b5936153954065ba86b9b5a6b376b6a5b6736532b781867153414031b5909840954065bab384b184b084b67361739053763285718471547143718071507132707310)) = box27658_4_gram147_run0 := by decide +kernel

private def box27658_4_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram147_run0.bind (run row27658Orientation.signs 7 0x81b6b186b176b6a586756175b593))).map Grid.toRows)
private def box27658_4_gram147_run32 : Option (Grid 12) := box27658_4_gram147_run32Rows.map Grid.ofRows
private theorem box27658_4_gram147_run32_eq : (box27658_4_gram147_run0.bind (run row27658Orientation.signs 7 0x81b6b186b176b6a586756175b593)) = box27658_4_gram147_run32 := by decide +kernel

private theorem box27658_4_gram147_run : box27658_4_gram146_left.bind (run row27658Orientation.signs 39 0x81b6b186b176b6a586756175b5936153954065ba86b9b5a6b376b6a5b6736532b781867153414031b5909840954065bab384b184b084b67361739053763285718471547143718071507132707310) = box27658_4_gram147_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x81b6b186b176b6a586756175b5936153954065ba86b9b5a6b376b6a5b6736532b781867153414031b5909840954065bab384b184b084b67361739053763285718471547143718071507132707310 box27658_4_gram147_run0_eq (box27658_4_gram147_run32_eq)

def box27658_4_gram147 : Tree 12 := .close 39 0x81b6b186b176b6a586756175b5936153954065ba86b9b5a6b376b6a5b6736532b781867153414031b5909840954065bab384b184b084b67361739053763285718471547143718071507132707310
private theorem box27658_4_gram147_checked : box27658_4_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram146_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram147_run (by decide +kernel)

private def box27658_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram146_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b2a56175a265b2846532b28142715341b5908270954065bab084b283b673827361732173807390537632b7815371437182715071327021707310))).map Grid.toRows)
private def box27658_4_gram148_run0 : Option (Grid 12) := box27658_4_gram148_run0Rows.map Grid.ofRows
private theorem box27658_4_gram148_run0_eq : (box27658_4_gram146_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b2a56175a265b2846532b28142715341b5908270954065bab084b283b673827361732173807390537632b7815371437182715071327021707310)) = box27658_4_gram148_run0 := by decide +kernel

private theorem box27658_4_gram148_run : box27658_4_gram146_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b2a56175a265b2846532b28142715341b5908270954065bab084b283b673827361732173807390537632b7815371437182715071327021707310) = box27658_4_gram148_run0 :=
  box27658_4_gram148_run0_eq

def box27658_4_gram148 : Tree 12 := .close 32 0x21b6b176b6a5b2a56175a265b2846532b28142715341b5908270954065bab084b283b673827361732173807390537632b7815371437182715071327021707310
private theorem box27658_4_gram148_checked : box27658_4_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram146_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram148_run (by decide +kernel)

def box27658_4_gram146 : Tree 12 := .split 21 0xb781b590b7409540b184b084b1939053534140319540b384917486727632437180715071327097407310 1 7 (-67240880754273) box27658_4_gram147 box27658_4_gram148
private theorem box27658_4_gram146_checked : box27658_4_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram144_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram146_run box27658_4_gram146_left_eq box27658_4_gram146_right_eq box27658_4_gram147_checked box27658_4_gram148_checked

def box27658_4_gram144 : Tree 12 := .split 13 0x9053403143509540975390535341403143509540547143715071 0 7 (129369700307911) box27658_4_gram145 box27658_4_gram146
private theorem box27658_4_gram144_checked : box27658_4_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram138_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram144_run box27658_4_gram144_left_eq box27658_4_gram144_right_eq box27658_4_gram145_checked box27658_4_gram146_checked

def box27658_4_gram138 : Tree 12 := .split 2 0xb0838071 1 7 (-70505966862362) box27658_4_gram139 box27658_4_gram144
private theorem box27658_4_gram138_checked : box27658_4_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram132_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram138_run box27658_4_gram138_left_eq box27658_4_gram138_right_eq box27658_4_gram139_checked box27658_4_gram144_checked

def box27658_4_gram132 : Tree 12 := .split 4 0xb384435095405071 0 7 (123503133972122) box27658_4_gram133 box27658_4_gram138
private theorem box27658_4_gram132_checked : box27658_4_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram131_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram132_run box27658_4_gram132_left_eq box27658_4_gram132_right_eq box27658_4_gram133_checked box27658_4_gram138_checked

private def box27658_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram131_right.bind (run row27658Orientation.signs 5 0x54717154547171545471))).map Grid.toRows)
private def box27658_4_gram149_run0 : Option (Grid 12) := box27658_4_gram149_run0Rows.map Grid.ofRows
private theorem box27658_4_gram149_run0_eq : (box27658_4_gram131_right.bind (run row27658Orientation.signs 5 0x54717154547171545471)) = box27658_4_gram149_run0 := by decide +kernel

private theorem box27658_4_gram149_run : box27658_4_gram131_right.bind (run row27658Orientation.signs 5 0x54717154547171545471) = box27658_4_gram149_run0 :=
  box27658_4_gram149_run0_eq

def box27658_4_gram149 : Tree 12 := .close 5 0x54717154547171545471
private theorem box27658_4_gram149_checked : box27658_4_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram131_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram149_run (by decide +kernel)

def box27658_4_gram131 : Tree 12 := .split 0 0x0 1 7 (-63975794646183) box27658_4_gram132 box27658_4_gram149
private theorem box27658_4_gram131_checked : box27658_4_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram130_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram131_run box27658_4_gram131_left_eq box27658_4_gram131_right_eq box27658_4_gram132_checked box27658_4_gram149_checked

private def box27658_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram130_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071))).map Grid.toRows)
private def box27658_4_gram150_run0 : Option (Grid 12) := box27658_4_gram150_run0Rows.map Grid.ofRows
private theorem box27658_4_gram150_run0_eq : (box27658_4_gram130_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071)) = box27658_4_gram150_run0 := by decide +kernel

private theorem box27658_4_gram150_run : box27658_4_gram130_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071) = box27658_4_gram150_run0 :=
  box27658_4_gram150_run0_eq

private def box27658_4_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram150_run0 0 0 1 7 (-63975794646183) false).map Grid.toRows)
private def box27658_4_gram150_left : Option (Grid 12) := box27658_4_gram150_leftRows.map Grid.ofRows
private theorem box27658_4_gram150_left_eq : splitChild? row27658Orientation.signs box27658_4_gram150_run0 0 0 1 7 (-63975794646183) false = box27658_4_gram150_left := by decide +kernel

private def box27658_4_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram150_run0 0 0 1 7 (-63975794646183) true).map Grid.toRows)
private def box27658_4_gram150_right : Option (Grid 12) := box27658_4_gram150_rightRows.map Grid.ofRows
private theorem box27658_4_gram150_right_eq : splitChild? row27658Orientation.signs box27658_4_gram150_run0 0 0 1 7 (-63975794646183) true = box27658_4_gram150_right := by decide +kernel

private def box27658_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram150_left.bind (run row27658Orientation.signs 18 0xb184b193b384917497409140905386727632534140319540547143718071507132707310))).map Grid.toRows)
private def box27658_4_gram151_run0 : Option (Grid 12) := box27658_4_gram151_run0Rows.map Grid.ofRows
private theorem box27658_4_gram151_run0_eq : (box27658_4_gram150_left.bind (run row27658Orientation.signs 18 0xb184b193b384917497409140905386727632534140319540547143718071507132707310)) = box27658_4_gram151_run0 := by decide +kernel

private theorem box27658_4_gram151_run : box27658_4_gram150_left.bind (run row27658Orientation.signs 18 0xb184b193b384917497409140905386727632534140319540547143718071507132707310) = box27658_4_gram151_run0 :=
  box27658_4_gram151_run0_eq

private def box27658_4_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram151_run0 0 0 0 7 (146969399315280) false).map Grid.toRows)
private def box27658_4_gram151_left : Option (Grid 12) := box27658_4_gram151_leftRows.map Grid.ofRows
private theorem box27658_4_gram151_left_eq : splitChild? row27658Orientation.signs box27658_4_gram151_run0 0 0 0 7 (146969399315280) false = box27658_4_gram151_left := by decide +kernel

private def box27658_4_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram151_run0 0 0 0 7 (146969399315280) true).map Grid.toRows)
private def box27658_4_gram151_right : Option (Grid 12) := box27658_4_gram151_rightRows.map Grid.ofRows
private theorem box27658_4_gram151_right_eq : splitChild? row27658Orientation.signs box27658_4_gram151_run0 0 0 0 7 (146969399315280) true = box27658_4_gram151_right := by decide +kernel

private def box27658_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram151_left.bind (run row27658Orientation.signs 10 0xb590b7409540b0844031b3847632437132707310))).map Grid.toRows)
private def box27658_4_gram152_run0 : Option (Grid 12) := box27658_4_gram152_run0Rows.map Grid.ofRows
private theorem box27658_4_gram152_run0_eq : (box27658_4_gram151_left.bind (run row27658Orientation.signs 10 0xb590b7409540b0844031b3847632437132707310)) = box27658_4_gram152_run0 := by decide +kernel

private theorem box27658_4_gram152_run : box27658_4_gram151_left.bind (run row27658Orientation.signs 10 0xb590b7409540b0844031b3847632437132707310) = box27658_4_gram152_run0 :=
  box27658_4_gram152_run0_eq

private def box27658_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram152_run0 0 0 1 7 (-70505966862362) false).map Grid.toRows)
private def box27658_4_gram152_left : Option (Grid 12) := box27658_4_gram152_leftRows.map Grid.ofRows
private theorem box27658_4_gram152_left_eq : splitChild? row27658Orientation.signs box27658_4_gram152_run0 0 0 1 7 (-70505966862362) false = box27658_4_gram152_left := by decide +kernel

private def box27658_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram152_run0 0 0 1 7 (-70505966862362) true).map Grid.toRows)
private def box27658_4_gram152_right : Option (Grid 12) := box27658_4_gram152_rightRows.map Grid.ofRows
private theorem box27658_4_gram152_right_eq : splitChild? row27658Orientation.signs box27658_4_gram152_run0 0 0 1 7 (-70505966862362) true = box27658_4_gram152_right := by decide +kernel

private def box27658_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram152_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_4_gram153_run0 : Option (Grid 12) := box27658_4_gram153_run0Rows.map Grid.ofRows
private theorem box27658_4_gram153_run0_eq : (box27658_4_gram152_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_4_gram153_run0 := by decide +kernel

private theorem box27658_4_gram153_run : box27658_4_gram152_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_4_gram153_run0 :=
  box27658_4_gram153_run0_eq

def box27658_4_gram153 : Tree 12 := .close 1 0x7210
private theorem box27658_4_gram153_checked : box27658_4_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram152_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram153_run (by decide +kernel)

private def box27658_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram152_right.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a5867561756174b593b6837632653286713250954065ba86b964b961b9b5a6b376b6a5b673653253414031b59098409540914065bab384b67361739053b7818571547143715071))).map Grid.toRows)
private def box27658_4_gram154_run0 : Option (Grid 12) := box27658_4_gram154_run0Rows.map Grid.ofRows
private theorem box27658_4_gram154_run0_eq : (box27658_4_gram152_right.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a5867561756174b593b6837632653286713250954065ba86b964b961b9b5a6b376b6a5b673653253414031b59098409540914065bab384b67361739053b7818571547143715071)) = box27658_4_gram154_run0 := by decide +kernel

private def box27658_4_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram154_run0.bind (run row27658Orientation.signs 7 0x81b6b186b176b6a5867561756174))).map Grid.toRows)
private def box27658_4_gram154_run32 : Option (Grid 12) := box27658_4_gram154_run32Rows.map Grid.ofRows
private theorem box27658_4_gram154_run32_eq : (box27658_4_gram154_run0.bind (run row27658Orientation.signs 7 0x81b6b186b176b6a5867561756174)) = box27658_4_gram154_run32 := by decide +kernel

private theorem box27658_4_gram154_run : box27658_4_gram152_right.bind (run row27658Orientation.signs 39 0x81b6b186b176b6a5867561756174b593b6837632653286713250954065ba86b964b961b9b5a6b376b6a5b673653253414031b59098409540914065bab384b67361739053b7818571547143715071) = box27658_4_gram154_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x81b6b186b176b6a5867561756174b593b6837632653286713250954065ba86b964b961b9b5a6b376b6a5b673653253414031b59098409540914065bab384b67361739053b7818571547143715071 box27658_4_gram154_run0_eq (box27658_4_gram154_run32_eq)

def box27658_4_gram154 : Tree 12 := .close 39 0x81b6b186b176b6a5867561756174b593b6837632653286713250954065ba86b964b961b9b5a6b376b6a5b673653253414031b59098409540914065bab384b67361739053b7818571547143715071
private theorem box27658_4_gram154_checked : box27658_4_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram152_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram154_run (by decide +kernel)

def box27658_4_gram152 : Tree 12 := .split 10 0xb590b7409540b0844031b3847632437132707310 1 7 (-70505966862362) box27658_4_gram153 box27658_4_gram154
private theorem box27658_4_gram152_checked : box27658_4_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram151_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram152_run box27658_4_gram152_left_eq box27658_4_gram152_right_eq box27658_4_gram153_checked box27658_4_gram154_checked

private def box27658_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram151_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_4_gram155_run0 : Option (Grid 12) := box27658_4_gram155_run0Rows.map Grid.ofRows
private theorem box27658_4_gram155_run0_eq : (box27658_4_gram151_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_4_gram155_run0 := by decide +kernel

private theorem box27658_4_gram155_run : box27658_4_gram151_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_4_gram155_run0 :=
  box27658_4_gram155_run0_eq

def box27658_4_gram155 : Tree 12 := .close 1 0x7210
private theorem box27658_4_gram155_checked : box27658_4_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram151_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram155_run (by decide +kernel)

def box27658_4_gram151 : Tree 12 := .split 18 0xb184b193b384917497409140905386727632534140319540547143718071507132707310 0 7 (146969399315280) box27658_4_gram152 box27658_4_gram155
private theorem box27658_4_gram151_checked : box27658_4_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram150_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram151_run box27658_4_gram151_left_eq box27658_4_gram151_right_eq box27658_4_gram152_checked box27658_4_gram155_checked

private def box27658_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram150_right.bind (run row27658Orientation.signs 5 0x54717154547171545471))).map Grid.toRows)
private def box27658_4_gram156_run0 : Option (Grid 12) := box27658_4_gram156_run0Rows.map Grid.ofRows
private theorem box27658_4_gram156_run0_eq : (box27658_4_gram150_right.bind (run row27658Orientation.signs 5 0x54717154547171545471)) = box27658_4_gram156_run0 := by decide +kernel

private theorem box27658_4_gram156_run : box27658_4_gram150_right.bind (run row27658Orientation.signs 5 0x54717154547171545471) = box27658_4_gram156_run0 :=
  box27658_4_gram156_run0_eq

def box27658_4_gram156 : Tree 12 := .close 5 0x54717154547171545471
private theorem box27658_4_gram156_checked : box27658_4_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram150_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram156_run (by decide +kernel)

def box27658_4_gram150 : Tree 12 := .split 5 0xb083b384435080715071 1 7 (-63975794646183) box27658_4_gram151 box27658_4_gram156
private theorem box27658_4_gram150_checked : box27658_4_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram130_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram150_run box27658_4_gram150_left_eq box27658_4_gram150_right_eq box27658_4_gram151_checked box27658_4_gram156_checked

def box27658_4_gram130 : Tree 12 := .split 0 0x0 0 7 (135236266643701) box27658_4_gram131 box27658_4_gram150
private theorem box27658_4_gram130_checked : box27658_4_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram129_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram130_run box27658_4_gram130_left_eq box27658_4_gram130_right_eq box27658_4_gram131_checked box27658_4_gram150_checked

private def box27658_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram129_right.bind (run row27658Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27658_4_gram157_run0 : Option (Grid 12) := box27658_4_gram157_run0Rows.map Grid.ofRows
private theorem box27658_4_gram157_run0_eq : (box27658_4_gram129_right.bind (run row27658Orientation.signs 1 0x7541)) = box27658_4_gram157_run0 := by decide +kernel

private theorem box27658_4_gram157_run : box27658_4_gram129_right.bind (run row27658Orientation.signs 1 0x7541) = box27658_4_gram157_run0 :=
  box27658_4_gram157_run0_eq

def box27658_4_gram157 : Tree 12 := .close 1 0x7541
private theorem box27658_4_gram157_checked : box27658_4_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram129_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram157_run (by decide +kernel)

def box27658_4_gram129 : Tree 12 := .split 0 0x0 1 7 (-50915450213825) box27658_4_gram130 box27658_4_gram157
private theorem box27658_4_gram129_checked : box27658_4_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram128_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram129_run box27658_4_gram129_left_eq box27658_4_gram129_right_eq box27658_4_gram130_checked box27658_4_gram157_checked

private def box27658_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram128_right.bind (run row27658Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27658_4_gram158_run0 : Option (Grid 12) := box27658_4_gram158_run0Rows.map Grid.ofRows
private theorem box27658_4_gram158_run0_eq : (box27658_4_gram128_right.bind (run row27658Orientation.signs 1 0x5470)) = box27658_4_gram158_run0 := by decide +kernel

private theorem box27658_4_gram158_run : box27658_4_gram128_right.bind (run row27658Orientation.signs 1 0x5470) = box27658_4_gram158_run0 :=
  box27658_4_gram158_run0_eq

def box27658_4_gram158 : Tree 12 := .close 1 0x5470
private theorem box27658_4_gram158_checked : box27658_4_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram128_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram158_run (by decide +kernel)

def box27658_4_gram128 : Tree 12 := .split 2 0x85415471 0 7 (158702531986860) box27658_4_gram129 box27658_4_gram158
theorem box27658_4_gram128_checked : box27658_4_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram106_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram128_run box27658_4_gram128_left_eq box27658_4_gram128_right_eq box27658_4_gram129_checked box27658_4_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
