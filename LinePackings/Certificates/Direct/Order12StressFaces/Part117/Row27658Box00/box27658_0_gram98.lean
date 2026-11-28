module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

/-! # Gram checks for row 27658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram76_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27658_0_gram98_run0 : Option (Grid 12) := box27658_0_gram98_run0Rows.map Grid.ofRows
private theorem box27658_0_gram98_run0_eq : (box27658_0_gram76_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_0_gram98_run0 := by decide +kernel

private theorem box27658_0_gram98_run : box27658_0_gram76_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_0_gram98_run0 :=
  box27658_0_gram98_run0_eq

private def box27658_0_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram98_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27658_0_gram98_left : Option (Grid 12) := box27658_0_gram98_leftRows.map Grid.ofRows
private theorem box27658_0_gram98_left_eq : splitChild? row27658Orientation.signs box27658_0_gram98_run0 0 0 0 7 (156520458802562) false = box27658_0_gram98_left := by decide +kernel

private def box27658_0_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram98_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27658_0_gram98_right : Option (Grid 12) := box27658_0_gram98_rightRows.map Grid.ofRows
private theorem box27658_0_gram98_right_eq : splitChild? row27658Orientation.signs box27658_0_gram98_run0 0 0 0 7 (156520458802562) true = box27658_0_gram98_right := by decide +kernel

private theorem box27658_0_gram99_run : box27658_0_gram98_left.bind (run row27658Orientation.signs 0 0x0) = box27658_0_gram98_left :=
  run_from_zero row27658Orientation.signs 0 box27658_0_gram98_left

private def box27658_0_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram98_left 0 0 1 7 (-45635627580518) false).map Grid.toRows)
private def box27658_0_gram99_left : Option (Grid 12) := box27658_0_gram99_leftRows.map Grid.ofRows
private theorem box27658_0_gram99_left_eq : splitChild? row27658Orientation.signs box27658_0_gram98_left 0 0 1 7 (-45635627580518) false = box27658_0_gram99_left := by decide +kernel

private def box27658_0_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram98_left 0 0 1 7 (-45635627580518) true).map Grid.toRows)
private def box27658_0_gram99_right : Option (Grid 12) := box27658_0_gram99_rightRows.map Grid.ofRows
private theorem box27658_0_gram99_right_eq : splitChild? row27658Orientation.signs box27658_0_gram98_left 0 0 1 7 (-45635627580518) true = box27658_0_gram99_right := by decide +kernel

private theorem box27658_0_gram100_run : box27658_0_gram99_left.bind (run row27658Orientation.signs 0 0x0) = box27658_0_gram99_left :=
  run_from_zero row27658Orientation.signs 0 box27658_0_gram99_left

private def box27658_0_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram99_left 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27658_0_gram100_left : Option (Grid 12) := box27658_0_gram100_leftRows.map Grid.ofRows
private theorem box27658_0_gram100_left_eq : splitChild? row27658Orientation.signs box27658_0_gram99_left 0 0 0 7 (132702028681120) false = box27658_0_gram100_left := by decide +kernel

private def box27658_0_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram99_left 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27658_0_gram100_right : Option (Grid 12) := box27658_0_gram100_rightRows.map Grid.ofRows
private theorem box27658_0_gram100_right_eq : splitChild? row27658Orientation.signs box27658_0_gram99_left 0 0 0 7 (132702028681120) true = box27658_0_gram100_right := by decide +kernel

private theorem box27658_0_gram101_run : box27658_0_gram100_left.bind (run row27658Orientation.signs 0 0x0) = box27658_0_gram100_left :=
  run_from_zero row27658Orientation.signs 0 box27658_0_gram100_left

private def box27658_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram100_left 0 0 1 7 (-61648502333822) false).map Grid.toRows)
private def box27658_0_gram101_left : Option (Grid 12) := box27658_0_gram101_leftRows.map Grid.ofRows
private theorem box27658_0_gram101_left_eq : splitChild? row27658Orientation.signs box27658_0_gram100_left 0 0 1 7 (-61648502333822) false = box27658_0_gram101_left := by decide +kernel

private def box27658_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram100_left 0 0 1 7 (-61648502333822) true).map Grid.toRows)
private def box27658_0_gram101_right : Option (Grid 12) := box27658_0_gram101_rightRows.map Grid.ofRows
private theorem box27658_0_gram101_right_eq : splitChild? row27658Orientation.signs box27658_0_gram100_left 0 0 1 7 (-61648502333822) true = box27658_0_gram101_right := by decide +kernel

private def box27658_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram101_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_0_gram102_run0 : Option (Grid 12) := box27658_0_gram102_run0Rows.map Grid.ofRows
private theorem box27658_0_gram102_run0_eq : (box27658_0_gram101_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_0_gram102_run0 := by decide +kernel

private theorem box27658_0_gram102_run : box27658_0_gram101_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_0_gram102_run0 :=
  box27658_0_gram102_run0_eq

private def box27658_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram102_run0 0 0 0 7 (120792813620399) false).map Grid.toRows)
private def box27658_0_gram102_left : Option (Grid 12) := box27658_0_gram102_leftRows.map Grid.ofRows
private theorem box27658_0_gram102_left_eq : splitChild? row27658Orientation.signs box27658_0_gram102_run0 0 0 0 7 (120792813620399) false = box27658_0_gram102_left := by decide +kernel

private def box27658_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram102_run0 0 0 0 7 (120792813620399) true).map Grid.toRows)
private def box27658_0_gram102_right : Option (Grid 12) := box27658_0_gram102_rightRows.map Grid.ofRows
private theorem box27658_0_gram102_right_eq : splitChild? row27658Orientation.signs box27658_0_gram102_run0 0 0 0 7 (120792813620399) true = box27658_0_gram102_right := by decide +kernel

private def box27658_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram102_left.bind (run row27658Orientation.signs 16 0x619761527632b2902130b0849174b08380737653653292703270974097307310))).map Grid.toRows)
private def box27658_0_gram103_run0 : Option (Grid 12) := box27658_0_gram103_run0Rows.map Grid.ofRows
private theorem box27658_0_gram103_run0_eq : (box27658_0_gram102_left.bind (run row27658Orientation.signs 16 0x619761527632b2902130b0849174b08380737653653292703270974097307310)) = box27658_0_gram103_run0 := by decide +kernel

private theorem box27658_0_gram103_run : box27658_0_gram102_left.bind (run row27658Orientation.signs 16 0x619761527632b2902130b0849174b08380737653653292703270974097307310) = box27658_0_gram103_run0 :=
  box27658_0_gram103_run0_eq

private def box27658_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram103_run0 0 0 1 7 (-69654939710474) false).map Grid.toRows)
private def box27658_0_gram103_left : Option (Grid 12) := box27658_0_gram103_leftRows.map Grid.ofRows
private theorem box27658_0_gram103_left_eq : splitChild? row27658Orientation.signs box27658_0_gram103_run0 0 0 1 7 (-69654939710474) false = box27658_0_gram103_left := by decide +kernel

private def box27658_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram103_run0 0 0 1 7 (-69654939710474) true).map Grid.toRows)
private def box27658_0_gram103_right : Option (Grid 12) := box27658_0_gram103_rightRows.map Grid.ofRows
private theorem box27658_0_gram103_right_eq : splitChild? row27658Orientation.signs box27658_0_gram103_run0 0 0 1 7 (-69654939710474) true = box27658_0_gram103_right := by decide +kernel

private def box27658_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram103_left.bind (run row27658Orientation.signs 32 0x8162615265ba86b9b6a5b671827165ba6197b1849174b6736132b1709840b7409740b540b08450748073615276326532547152718071507140715321327021707310))).map Grid.toRows)
private def box27658_0_gram104_run0 : Option (Grid 12) := box27658_0_gram104_run0Rows.map Grid.ofRows
private theorem box27658_0_gram104_run0_eq : (box27658_0_gram103_left.bind (run row27658Orientation.signs 32 0x8162615265ba86b9b6a5b671827165ba6197b1849174b6736132b1709840b7409740b540b08450748073615276326532547152718071507140715321327021707310)) = box27658_0_gram104_run0 := by decide +kernel

private def box27658_0_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram104_run0.bind (run row27658Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27658_0_gram104_run32 : Option (Grid 12) := box27658_0_gram104_run32Rows.map Grid.ofRows
private theorem box27658_0_gram104_run32_eq : (box27658_0_gram104_run0.bind (run row27658Orientation.signs 1 0x8162)) = box27658_0_gram104_run32 := by decide +kernel

private theorem box27658_0_gram104_run : box27658_0_gram103_left.bind (run row27658Orientation.signs 33 0x8162615265ba86b9b6a5b671827165ba6197b1849174b6736132b1709840b7409740b540b08450748073615276326532547152718071507140715321327021707310) = box27658_0_gram104_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x8162615265ba86b9b6a5b671827165ba6197b1849174b6736132b1709840b7409740b540b08450748073615276326532547152718071507140715321327021707310 box27658_0_gram104_run0_eq (box27658_0_gram104_run32_eq)

def box27658_0_gram104 : Tree 12 := .close 33 0x8162615265ba86b9b6a5b671827165ba6197b1849174b6736132b1709840b7409740b540b08450748073615276326532547152718071507140715321327021707310
private theorem box27658_0_gram104_checked : box27658_0_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram103_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram104_run (by decide +kernel)

private def box27658_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram103_right.bind (run row27658Orientation.signs 32 0xb176b6a5b1826182615281328271b721b62186217621b52165ba86b96197b296b1849174b673925365328132532192709840b7409740b5409540b140b397b0845074807376326132b28182715271507140713270b17021707310))).map Grid.toRows)
private def box27658_0_gram105_run0 : Option (Grid 12) := box27658_0_gram105_run0Rows.map Grid.ofRows
private theorem box27658_0_gram105_run0_eq : (box27658_0_gram103_right.bind (run row27658Orientation.signs 32 0xb176b6a5b1826182615281328271b721b62186217621b52165ba86b96197b296b1849174b673925365328132532192709840b7409740b5409540b140b397b0845074807376326132b28182715271507140713270b17021707310)) = box27658_0_gram105_run0 := by decide +kernel

private def box27658_0_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram105_run0.bind (run row27658Orientation.signs 13 0xb176b6a5b1826182615281328271b721b62186217621b52165ba))).map Grid.toRows)
private def box27658_0_gram105_run32 : Option (Grid 12) := box27658_0_gram105_run32Rows.map Grid.ofRows
private theorem box27658_0_gram105_run32_eq : (box27658_0_gram105_run0.bind (run row27658Orientation.signs 13 0xb176b6a5b1826182615281328271b721b62186217621b52165ba)) = box27658_0_gram105_run32 := by decide +kernel

private theorem box27658_0_gram105_run : box27658_0_gram103_right.bind (run row27658Orientation.signs 45 0xb176b6a5b1826182615281328271b721b62186217621b52165ba86b96197b296b1849174b673925365328132532192709840b7409740b5409540b140b397b0845074807376326132b28182715271507140713270b17021707310) = box27658_0_gram105_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0xb176b6a5b1826182615281328271b721b62186217621b52165ba86b96197b296b1849174b673925365328132532192709840b7409740b5409540b140b397b0845074807376326132b28182715271507140713270b17021707310 box27658_0_gram105_run0_eq (box27658_0_gram105_run32_eq)

def box27658_0_gram105 : Tree 12 := .close 45 0xb176b6a5b1826182615281328271b721b62186217621b52165ba86b96197b296b1849174b673925365328132532192709840b7409740b5409540b140b397b0845074807376326132b28182715271507140713270b17021707310
private theorem box27658_0_gram105_checked : box27658_0_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram103_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram105_run (by decide +kernel)

def box27658_0_gram103 : Tree 12 := .split 16 0x619761527632b2902130b0849174b08380737653653292703270974097307310 1 7 (-69654939710474) box27658_0_gram104 box27658_0_gram105
private theorem box27658_0_gram103_checked : box27658_0_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram103_run box27658_0_gram103_left_eq box27658_0_gram103_right_eq box27658_0_gram104_checked box27658_0_gram105_checked

private def box27658_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram102_right.bind (run row27658Orientation.signs 8 0x82704350765365328071507132707310))).map Grid.toRows)
private def box27658_0_gram106_run0 : Option (Grid 12) := box27658_0_gram106_run0Rows.map Grid.ofRows
private theorem box27658_0_gram106_run0_eq : (box27658_0_gram102_right.bind (run row27658Orientation.signs 8 0x82704350765365328071507132707310)) = box27658_0_gram106_run0 := by decide +kernel

private theorem box27658_0_gram106_run : box27658_0_gram102_right.bind (run row27658Orientation.signs 8 0x82704350765365328071507132707310) = box27658_0_gram106_run0 :=
  box27658_0_gram106_run0_eq

private def box27658_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram106_run0 0 0 1 7 (-69654939710474) false).map Grid.toRows)
private def box27658_0_gram106_left : Option (Grid 12) := box27658_0_gram106_leftRows.map Grid.ofRows
private theorem box27658_0_gram106_left_eq : splitChild? row27658Orientation.signs box27658_0_gram106_run0 0 0 1 7 (-69654939710474) false = box27658_0_gram106_left := by decide +kernel

private def box27658_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram106_run0 0 0 1 7 (-69654939710474) true).map Grid.toRows)
private def box27658_0_gram106_right : Option (Grid 12) := box27658_0_gram106_rightRows.map Grid.ofRows
private theorem box27658_0_gram106_right_eq : splitChild? row27658Orientation.signs box27658_0_gram106_run0 0 0 1 7 (-69654939710474) true = box27658_0_gram106_right := by decide +kernel

private def box27658_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram106_left.bind (run row27658Orientation.signs 15 0x90539540b08397539053534140319540b384547143718271807150717310))).map Grid.toRows)
private def box27658_0_gram107_run0 : Option (Grid 12) := box27658_0_gram107_run0Rows.map Grid.ofRows
private theorem box27658_0_gram107_run0_eq : (box27658_0_gram106_left.bind (run row27658Orientation.signs 15 0x90539540b08397539053534140319540b384547143718271807150717310)) = box27658_0_gram107_run0 := by decide +kernel

private theorem box27658_0_gram107_run : box27658_0_gram106_left.bind (run row27658Orientation.signs 15 0x90539540b08397539053534140319540b384547143718271807150717310) = box27658_0_gram107_run0 :=
  box27658_0_gram107_run0_eq

private def box27658_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram107_run0 0 0 0 7 (126747421150759) false).map Grid.toRows)
private def box27658_0_gram107_left : Option (Grid 12) := box27658_0_gram107_leftRows.map Grid.ofRows
private theorem box27658_0_gram107_left_eq : splitChild? row27658Orientation.signs box27658_0_gram107_run0 0 0 0 7 (126747421150759) false = box27658_0_gram107_left := by decide +kernel

private def box27658_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram107_run0 0 0 0 7 (126747421150759) true).map Grid.toRows)
private def box27658_0_gram107_right : Option (Grid 12) := box27658_0_gram107_rightRows.map Grid.ofRows
private theorem box27658_0_gram107_right_eq : splitChild? row27658Orientation.signs box27658_0_gram107_run0 0 0 0 7 (126747421150759) true = box27658_0_gram107_right := by decide +kernel

private def box27658_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram107_left.bind (run row27658Orientation.signs 30 0x32b8b296b376b6a5b740b640b54065bab0845074b67392536532407153414031b29064708270b740b540b08480736073925360727632437132707310))).map Grid.toRows)
private def box27658_0_gram108_run0 : Option (Grid 12) := box27658_0_gram108_run0Rows.map Grid.ofRows
private theorem box27658_0_gram108_run0_eq : (box27658_0_gram107_left.bind (run row27658Orientation.signs 30 0x32b8b296b376b6a5b740b640b54065bab0845074b67392536532407153414031b29064708270b740b540b08480736073925360727632437132707310)) = box27658_0_gram108_run0 := by decide +kernel

private theorem box27658_0_gram108_run : box27658_0_gram107_left.bind (run row27658Orientation.signs 30 0x32b8b296b376b6a5b740b640b54065bab0845074b67392536532407153414031b29064708270b740b540b08480736073925360727632437132707310) = box27658_0_gram108_run0 :=
  box27658_0_gram108_run0_eq

def box27658_0_gram108 : Tree 12 := .close 30 0x32b8b296b376b6a5b740b640b54065bab0845074b67392536532407153414031b29064708270b740b540b08480736073925360727632437132707310
private theorem box27658_0_gram108_checked : box27658_0_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram107_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram108_run (by decide +kernel)

private def box27658_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram107_right.bind (run row27658Orientation.signs 18 0xb59095409053b7409540b184b084b193905353414031b384917443718071507197407310))).map Grid.toRows)
private def box27658_0_gram109_run0 : Option (Grid 12) := box27658_0_gram109_run0Rows.map Grid.ofRows
private theorem box27658_0_gram109_run0_eq : (box27658_0_gram107_right.bind (run row27658Orientation.signs 18 0xb59095409053b7409540b184b084b193905353414031b384917443718071507197407310)) = box27658_0_gram109_run0 := by decide +kernel

private theorem box27658_0_gram109_run : box27658_0_gram107_right.bind (run row27658Orientation.signs 18 0xb59095409053b7409540b184b084b193905353414031b384917443718071507197407310) = box27658_0_gram109_run0 :=
  box27658_0_gram109_run0_eq

private def box27658_0_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram109_run0 0 0 1 7 (-73658158398800) false).map Grid.toRows)
private def box27658_0_gram109_left : Option (Grid 12) := box27658_0_gram109_leftRows.map Grid.ofRows
private theorem box27658_0_gram109_left_eq : splitChild? row27658Orientation.signs box27658_0_gram109_run0 0 0 1 7 (-73658158398800) false = box27658_0_gram109_left := by decide +kernel

private def box27658_0_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram109_run0 0 0 1 7 (-73658158398800) true).map Grid.toRows)
private def box27658_0_gram109_right : Option (Grid 12) := box27658_0_gram109_rightRows.map Grid.ofRows
private theorem box27658_0_gram109_right_eq : splitChild? row27658Orientation.signs box27658_0_gram109_run0 0 0 1 7 (-73658158398800) true = box27658_0_gram109_right := by decide +kernel

private def box27658_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram109_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b6736532b7815341b5909540b384b184b08476328471547143718071507132707310))).map Grid.toRows)
private def box27658_0_gram110_run0 : Option (Grid 12) := box27658_0_gram110_run0Rows.map Grid.ofRows
private theorem box27658_0_gram110_run0_eq : (box27658_0_gram109_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b6736532b7815341b5909540b384b184b08476328471547143718071507132707310)) = box27658_0_gram110_run0 := by decide +kernel

private theorem box27658_0_gram110_run : box27658_0_gram109_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b6736532b7815341b5909540b384b184b08476328471547143718071507132707310) = box27658_0_gram110_run0 :=
  box27658_0_gram110_run0_eq

def box27658_0_gram110 : Tree 12 := .close 20 0x65bab5a6b6a5b6736532b7815341b5909540b384b184b08476328471547143718071507132707310
private theorem box27658_0_gram110_checked : box27658_0_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram109_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram110_run (by decide +kernel)

private def box27658_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram109_right.bind (run row27658Orientation.signs 14 0x9563536263525341954065bab6737632b78154714371507132707310))).map Grid.toRows)
private def box27658_0_gram111_run0 : Option (Grid 12) := box27658_0_gram111_run0Rows.map Grid.ofRows
private theorem box27658_0_gram111_run0_eq : (box27658_0_gram109_right.bind (run row27658Orientation.signs 14 0x9563536263525341954065bab6737632b78154714371507132707310)) = box27658_0_gram111_run0 := by decide +kernel

private theorem box27658_0_gram111_run : box27658_0_gram109_right.bind (run row27658Orientation.signs 14 0x9563536263525341954065bab6737632b78154714371507132707310) = box27658_0_gram111_run0 :=
  box27658_0_gram111_run0_eq

def box27658_0_gram111 : Tree 12 := .close 14 0x9563536263525341954065bab6737632b78154714371507132707310
private theorem box27658_0_gram111_checked : box27658_0_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram109_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram111_run (by decide +kernel)

def box27658_0_gram109 : Tree 12 := .split 18 0xb59095409053b7409540b184b084b193905353414031b384917443718071507197407310 1 7 (-73658158398800) box27658_0_gram110 box27658_0_gram111
private theorem box27658_0_gram109_checked : box27658_0_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram107_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram109_run box27658_0_gram109_left_eq box27658_0_gram109_right_eq box27658_0_gram110_checked box27658_0_gram111_checked

def box27658_0_gram107 : Tree 12 := .split 15 0x90539540b08397539053534140319540b384547143718271807150717310 0 7 (126747421150759) box27658_0_gram108 box27658_0_gram109
private theorem box27658_0_gram107_checked : box27658_0_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram106_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram107_run box27658_0_gram107_left_eq box27658_0_gram107_right_eq box27658_0_gram108_checked box27658_0_gram109_checked

private def box27658_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram106_right.bind (run row27658Orientation.signs 32 0x95406471984090536132954065ba6197b38491742174b6739053534142704350b7409740b5409540b384b08450744253867140714031b08361738073867261527632547143715071973132707310))).map Grid.toRows)
private def box27658_0_gram112_run0 : Option (Grid 12) := box27658_0_gram112_run0Rows.map Grid.ofRows
private theorem box27658_0_gram112_run0_eq : (box27658_0_gram106_right.bind (run row27658Orientation.signs 32 0x95406471984090536132954065ba6197b38491742174b6739053534142704350b7409740b5409540b384b08450744253867140714031b08361738073867261527632547143715071973132707310)) = box27658_0_gram112_run0 := by decide +kernel

private def box27658_0_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram112_run0.bind (run row27658Orientation.signs 7 0x95406471984090536132954065ba))).map Grid.toRows)
private def box27658_0_gram112_run32 : Option (Grid 12) := box27658_0_gram112_run32Rows.map Grid.ofRows
private theorem box27658_0_gram112_run32_eq : (box27658_0_gram112_run0.bind (run row27658Orientation.signs 7 0x95406471984090536132954065ba)) = box27658_0_gram112_run32 := by decide +kernel

private theorem box27658_0_gram112_run : box27658_0_gram106_right.bind (run row27658Orientation.signs 39 0x95406471984090536132954065ba6197b38491742174b6739053534142704350b7409740b5409540b384b08450744253867140714031b08361738073867261527632547143715071973132707310) = box27658_0_gram112_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x95406471984090536132954065ba6197b38491742174b6739053534142704350b7409740b5409540b384b08450744253867140714031b08361738073867261527632547143715071973132707310 box27658_0_gram112_run0_eq (box27658_0_gram112_run32_eq)

private def box27658_0_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram112_run32 0 0 0 7 (126747421150759) false).map Grid.toRows)
private def box27658_0_gram112_left : Option (Grid 12) := box27658_0_gram112_leftRows.map Grid.ofRows
private theorem box27658_0_gram112_left_eq : splitChild? row27658Orientation.signs box27658_0_gram112_run32 0 0 0 7 (126747421150759) false = box27658_0_gram112_left := by decide +kernel

private def box27658_0_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram112_run32 0 0 0 7 (126747421150759) true).map Grid.toRows)
private def box27658_0_gram112_right : Option (Grid 12) := box27658_0_gram112_rightRows.map Grid.ofRows
private theorem box27658_0_gram112_right_eq : splitChild? row27658Orientation.signs box27658_0_gram112_run32 0 0 0 7 (126747421150759) true = box27658_0_gram112_right := by decide +kernel

private def box27658_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram112_left.bind (run row27658Orientation.signs 32 0xb6a5b593b683b36286326532b28182715321b1709540b62065ba86b9b296b6a5b284b08450748073607392539053b643763265328132437182715271427140715321b290927042703270217097407310))).map Grid.toRows)
private def box27658_0_gram113_run0 : Option (Grid 12) := box27658_0_gram113_run0Rows.map Grid.ofRows
private theorem box27658_0_gram113_run0_eq : (box27658_0_gram112_left.bind (run row27658Orientation.signs 32 0xb6a5b593b683b36286326532b28182715321b1709540b62065ba86b9b296b6a5b284b08450748073607392539053b643763265328132437182715271427140715321b290927042703270217097407310)) = box27658_0_gram113_run0 := by decide +kernel

private def box27658_0_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram113_run0.bind (run row27658Orientation.signs 8 0xb6a5b593b683b36286326532b2818271))).map Grid.toRows)
private def box27658_0_gram113_run32 : Option (Grid 12) := box27658_0_gram113_run32Rows.map Grid.ofRows
private theorem box27658_0_gram113_run32_eq : (box27658_0_gram113_run0.bind (run row27658Orientation.signs 8 0xb6a5b593b683b36286326532b2818271)) = box27658_0_gram113_run32 := by decide +kernel

private theorem box27658_0_gram113_run : box27658_0_gram112_left.bind (run row27658Orientation.signs 40 0xb6a5b593b683b36286326532b28182715321b1709540b62065ba86b9b296b6a5b284b08450748073607392539053b643763265328132437182715271427140715321b290927042703270217097407310) = box27658_0_gram113_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb6a5b593b683b36286326532b28182715321b1709540b62065ba86b9b296b6a5b284b08450748073607392539053b643763265328132437182715271427140715321b290927042703270217097407310 box27658_0_gram113_run0_eq (box27658_0_gram113_run32_eq)

def box27658_0_gram113 : Tree 12 := .close 40 0xb6a5b593b683b36286326532b28182715321b1709540b62065ba86b9b296b6a5b284b08450748073607392539053b643763265328132437182715271427140715321b290927042703270217097407310
private theorem box27658_0_gram113_checked : box27658_0_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram112_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram113_run (by decide +kernel)

private def box27658_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram112_right.bind (run row27658Orientation.signs 24 0xb2a5a265b28452636532827142715341b29092702170b540213065bab084b673807376324371807150713270b7407310))).map Grid.toRows)
private def box27658_0_gram114_run0 : Option (Grid 12) := box27658_0_gram114_run0Rows.map Grid.ofRows
private theorem box27658_0_gram114_run0_eq : (box27658_0_gram112_right.bind (run row27658Orientation.signs 24 0xb2a5a265b28452636532827142715341b29092702170b540213065bab084b673807376324371807150713270b7407310)) = box27658_0_gram114_run0 := by decide +kernel

private theorem box27658_0_gram114_run : box27658_0_gram112_right.bind (run row27658Orientation.signs 24 0xb2a5a265b28452636532827142715341b29092702170b540213065bab084b673807376324371807150713270b7407310) = box27658_0_gram114_run0 :=
  box27658_0_gram114_run0_eq

def box27658_0_gram114 : Tree 12 := .close 24 0xb2a5a265b28452636532827142715341b29092702170b540213065bab084b673807376324371807150713270b7407310
private theorem box27658_0_gram114_checked : box27658_0_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram112_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram114_run (by decide +kernel)

def box27658_0_gram112 : Tree 12 := .split 39 0x95406471984090536132954065ba6197b38491742174b6739053534142704350b7409740b5409540b384b08450744253867140714031b08361738073867261527632547143715071973132707310 0 7 (126747421150759) box27658_0_gram113 box27658_0_gram114
private theorem box27658_0_gram112_checked : box27658_0_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram106_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram112_run box27658_0_gram112_left_eq box27658_0_gram112_right_eq box27658_0_gram113_checked box27658_0_gram114_checked

def box27658_0_gram106 : Tree 12 := .split 8 0x82704350765365328071507132707310 1 7 (-69654939710474) box27658_0_gram107 box27658_0_gram112
private theorem box27658_0_gram106_checked : box27658_0_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram102_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram106_run box27658_0_gram106_left_eq box27658_0_gram106_right_eq box27658_0_gram107_checked box27658_0_gram112_checked

def box27658_0_gram102 : Tree 12 := .split 1 0x8071 0 7 (120792813620399) box27658_0_gram103 box27658_0_gram106
private theorem box27658_0_gram102_checked : box27658_0_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram101_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram102_run box27658_0_gram102_left_eq box27658_0_gram102_right_eq box27658_0_gram103_checked box27658_0_gram106_checked

private def box27658_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram101_right.bind (run row27658Orientation.signs 32 0x715476539053547150714071534143509540b08421745074715490535471437150714071427095407154b0838073975342535471507140715341403132704350731071545471437180715071b397715454717310))).map Grid.toRows)
private def box27658_0_gram115_run0 : Option (Grid 12) := box27658_0_gram115_run0Rows.map Grid.ofRows
private theorem box27658_0_gram115_run0_eq : (box27658_0_gram101_right.bind (run row27658Orientation.signs 32 0x715476539053547150714071534143509540b08421745074715490535471437150714071427095407154b0838073975342535471507140715341403132704350731071545471437180715071b397715454717310)) = box27658_0_gram115_run0 := by decide +kernel

private def box27658_0_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram115_run0.bind (run row27658Orientation.signs 10 0x715476539053547150714071534143509540b084))).map Grid.toRows)
private def box27658_0_gram115_run32 : Option (Grid 12) := box27658_0_gram115_run32Rows.map Grid.ofRows
private theorem box27658_0_gram115_run32_eq : (box27658_0_gram115_run0.bind (run row27658Orientation.signs 10 0x715476539053547150714071534143509540b084)) = box27658_0_gram115_run32 := by decide +kernel

private theorem box27658_0_gram115_run : box27658_0_gram101_right.bind (run row27658Orientation.signs 42 0x715476539053547150714071534143509540b08421745074715490535471437150714071427095407154b0838073975342535471507140715341403132704350731071545471437180715071b397715454717310) = box27658_0_gram115_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x715476539053547150714071534143509540b08421745074715490535471437150714071427095407154b0838073975342535471507140715341403132704350731071545471437180715071b397715454717310 box27658_0_gram115_run0_eq (box27658_0_gram115_run32_eq)

private def box27658_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram115_run32 0 0 0 7 (120792813620399) false).map Grid.toRows)
private def box27658_0_gram115_left : Option (Grid 12) := box27658_0_gram115_leftRows.map Grid.ofRows
private theorem box27658_0_gram115_left_eq : splitChild? row27658Orientation.signs box27658_0_gram115_run32 0 0 0 7 (120792813620399) false = box27658_0_gram115_left := by decide +kernel

private def box27658_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram115_run32 0 0 0 7 (120792813620399) true).map Grid.toRows)
private def box27658_0_gram115_right : Option (Grid 12) := box27658_0_gram115_rightRows.map Grid.ofRows
private theorem box27658_0_gram115_right_eq : splitChild? row27658Orientation.signs box27658_0_gram115_run32 0 0 0 7 (120792813620399) true = box27658_0_gram115_right := by decide +kernel

private def box27658_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram115_left.bind (run row27658Orientation.signs 32 0x63b5b6a5657476b364b3b793b5636453b643b3826532827132702170435097407310531065bab397b296b384b284715492539053b6438132b28154714371827152714271507140715321b29092703270b170217043509740b54095407310))).map Grid.toRows)
private def box27658_0_gram116_run0 : Option (Grid 12) := box27658_0_gram116_run0Rows.map Grid.ofRows
private theorem box27658_0_gram116_run0_eq : (box27658_0_gram115_left.bind (run row27658Orientation.signs 32 0x63b5b6a5657476b364b3b793b5636453b643b3826532827132702170435097407310531065bab397b296b384b284715492539053b6438132b28154714371827152714271507140715321b29092703270b170217043509740b54095407310)) = box27658_0_gram116_run0 := by decide +kernel

private def box27658_0_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram116_run0.bind (run row27658Orientation.signs 15 0x63b5b6a5657476b364b3b793b5636453b643b38265328271327021704350))).map Grid.toRows)
private def box27658_0_gram116_run32 : Option (Grid 12) := box27658_0_gram116_run32Rows.map Grid.ofRows
private theorem box27658_0_gram116_run32_eq : (box27658_0_gram116_run0.bind (run row27658Orientation.signs 15 0x63b5b6a5657476b364b3b793b5636453b643b38265328271327021704350)) = box27658_0_gram116_run32 := by decide +kernel

private theorem box27658_0_gram116_run : box27658_0_gram115_left.bind (run row27658Orientation.signs 47 0x63b5b6a5657476b364b3b793b5636453b643b3826532827132702170435097407310531065bab397b296b384b284715492539053b6438132b28154714371827152714271507140715321b29092703270b170217043509740b54095407310) = box27658_0_gram116_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x63b5b6a5657476b364b3b793b5636453b643b3826532827132702170435097407310531065bab397b296b384b284715492539053b6438132b28154714371827152714271507140715321b29092703270b170217043509740b54095407310 box27658_0_gram116_run0_eq (box27658_0_gram116_run32_eq)

def box27658_0_gram116 : Tree 12 := .close 47 0x63b5b6a5657476b364b3b793b5636453b643b3826532827132702170435097407310531065bab397b296b384b284715492539053b6438132b28154714371827152714271507140715321b29092703270b170217043509740b54095407310
private theorem box27658_0_gram116_checked : box27658_0_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram115_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram116_run (by decide +kernel)

private def box27658_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram115_right.bind (run row27658Orientation.signs 32 0x8162615261328271615065ba86b99875b67360737632653281328571827121709840b7409740b54095402130b397b08480739053807150714071327097407310))).map Grid.toRows)
private def box27658_0_gram117_run0 : Option (Grid 12) := box27658_0_gram117_run0Rows.map Grid.ofRows
private theorem box27658_0_gram117_run0_eq : (box27658_0_gram115_right.bind (run row27658Orientation.signs 32 0x8162615261328271615065ba86b99875b67360737632653281328571827121709840b7409740b54095402130b397b08480739053807150714071327097407310)) = box27658_0_gram117_run0 := by decide +kernel

private theorem box27658_0_gram117_run : box27658_0_gram115_right.bind (run row27658Orientation.signs 32 0x8162615261328271615065ba86b99875b67360737632653281328571827121709840b7409740b54095402130b397b08480739053807150714071327097407310) = box27658_0_gram117_run0 :=
  box27658_0_gram117_run0_eq

def box27658_0_gram117 : Tree 12 := .close 32 0x8162615261328271615065ba86b99875b67360737632653281328571827121709840b7409740b54095402130b397b08480739053807150714071327097407310
private theorem box27658_0_gram117_checked : box27658_0_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram115_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram117_run (by decide +kernel)

def box27658_0_gram115 : Tree 12 := .split 42 0x715476539053547150714071534143509540b08421745074715490535471437150714071427095407154b0838073975342535471507140715341403132704350731071545471437180715071b397715454717310 0 7 (120792813620399) box27658_0_gram116 box27658_0_gram117
private theorem box27658_0_gram115_checked : box27658_0_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram101_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram115_run box27658_0_gram115_left_eq box27658_0_gram115_right_eq box27658_0_gram116_checked box27658_0_gram117_checked

def box27658_0_gram101 : Tree 12 := .split 0 0x0 1 7 (-61648502333822) box27658_0_gram102 box27658_0_gram115
private theorem box27658_0_gram101_checked : box27658_0_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram100_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram101_run box27658_0_gram101_left_eq box27658_0_gram101_right_eq box27658_0_gram102_checked box27658_0_gram115_checked

private def box27658_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram100_right.bind (run row27658Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27658_0_gram118_run0 : Option (Grid 12) := box27658_0_gram118_run0Rows.map Grid.ofRows
private theorem box27658_0_gram118_run0_eq : (box27658_0_gram100_right.bind (run row27658Orientation.signs 1 0x6072)) = box27658_0_gram118_run0 := by decide +kernel

private theorem box27658_0_gram118_run : box27658_0_gram100_right.bind (run row27658Orientation.signs 1 0x6072) = box27658_0_gram118_run0 :=
  box27658_0_gram118_run0_eq

private def box27658_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram118_run0 0 0 1 7 (-61648502333822) false).map Grid.toRows)
private def box27658_0_gram118_left : Option (Grid 12) := box27658_0_gram118_leftRows.map Grid.ofRows
private theorem box27658_0_gram118_left_eq : splitChild? row27658Orientation.signs box27658_0_gram118_run0 0 0 1 7 (-61648502333822) false = box27658_0_gram118_left := by decide +kernel

private def box27658_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram118_run0 0 0 1 7 (-61648502333822) true).map Grid.toRows)
private def box27658_0_gram118_right : Option (Grid 12) := box27658_0_gram118_rightRows.map Grid.ofRows
private theorem box27658_0_gram118_right_eq : splitChild? row27658Orientation.signs box27658_0_gram118_run0 0 0 1 7 (-61648502333822) true = box27658_0_gram118_right := by decide +kernel

private def box27658_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram118_left.bind (run row27658Orientation.signs 8 0xb0839540b38461524350765380715071))).map Grid.toRows)
private def box27658_0_gram119_run0 : Option (Grid 12) := box27658_0_gram119_run0Rows.map Grid.ofRows
private theorem box27658_0_gram119_run0_eq : (box27658_0_gram118_left.bind (run row27658Orientation.signs 8 0xb0839540b38461524350765380715071)) = box27658_0_gram119_run0 := by decide +kernel

private theorem box27658_0_gram119_run : box27658_0_gram118_left.bind (run row27658Orientation.signs 8 0xb0839540b38461524350765380715071) = box27658_0_gram119_run0 :=
  box27658_0_gram119_run0_eq

private def box27658_0_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram119_run0 0 0 0 7 (144611243741841) false).map Grid.toRows)
private def box27658_0_gram119_left : Option (Grid 12) := box27658_0_gram119_leftRows.map Grid.ofRows
private theorem box27658_0_gram119_left_eq : splitChild? row27658Orientation.signs box27658_0_gram119_run0 0 0 0 7 (144611243741841) false = box27658_0_gram119_left := by decide +kernel

private def box27658_0_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram119_run0 0 0 0 7 (144611243741841) true).map Grid.toRows)
private def box27658_0_gram119_right : Option (Grid 12) := box27658_0_gram119_rightRows.map Grid.ofRows
private theorem box27658_0_gram119_right_eq : splitChild? row27658Orientation.signs box27658_0_gram119_run0 0 0 0 7 (144611243741841) true = box27658_0_gram119_right := by decide +kernel

private def box27658_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram119_left.bind (run row27658Orientation.signs 5 0x86727632827032707310))).map Grid.toRows)
private def box27658_0_gram120_run0 : Option (Grid 12) := box27658_0_gram120_run0Rows.map Grid.ofRows
private theorem box27658_0_gram120_run0_eq : (box27658_0_gram119_left.bind (run row27658Orientation.signs 5 0x86727632827032707310)) = box27658_0_gram120_run0 := by decide +kernel

private theorem box27658_0_gram120_run : box27658_0_gram119_left.bind (run row27658Orientation.signs 5 0x86727632827032707310) = box27658_0_gram120_run0 :=
  box27658_0_gram120_run0_eq

private def box27658_0_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram120_run0 0 0 1 7 (-69654939710474) false).map Grid.toRows)
private def box27658_0_gram120_left : Option (Grid 12) := box27658_0_gram120_leftRows.map Grid.ofRows
private theorem box27658_0_gram120_left_eq : splitChild? row27658Orientation.signs box27658_0_gram120_run0 0 0 1 7 (-69654939710474) false = box27658_0_gram120_left := by decide +kernel

private def box27658_0_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram120_run0 0 0 1 7 (-69654939710474) true).map Grid.toRows)
private def box27658_0_gram120_right : Option (Grid 12) := box27658_0_gram120_rightRows.map Grid.ofRows
private theorem box27658_0_gram120_right_eq : splitChild? row27658Orientation.signs box27658_0_gram120_run0 0 0 1 7 (-69654939710474) true = box27658_0_gram120_right := by decide +kernel

private def box27658_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram120_left.bind (run row27658Orientation.signs 26 0x65bab5a6b6a56532b590b640954065bab08452739053647153414031b5909540b084617390537632547143718071507132707310))).map Grid.toRows)
private def box27658_0_gram121_run0 : Option (Grid 12) := box27658_0_gram121_run0Rows.map Grid.ofRows
private theorem box27658_0_gram121_run0_eq : (box27658_0_gram120_left.bind (run row27658Orientation.signs 26 0x65bab5a6b6a56532b590b640954065bab08452739053647153414031b5909540b084617390537632547143718071507132707310)) = box27658_0_gram121_run0 := by decide +kernel

private theorem box27658_0_gram121_run : box27658_0_gram120_left.bind (run row27658Orientation.signs 26 0x65bab5a6b6a56532b590b640954065bab08452739053647153414031b5909540b084617390537632547143718071507132707310) = box27658_0_gram121_run0 :=
  box27658_0_gram121_run0_eq

def box27658_0_gram121 : Tree 12 := .close 26 0x65bab5a6b6a56532b590b640954065bab08452739053647153414031b5909540b084617390537632547143718071507132707310
private theorem box27658_0_gram121_checked : box27658_0_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram120_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram121_run (by decide +kernel)

private def box27658_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram120_right.bind (run row27658Orientation.signs 23 0xb590954065bab673b781b184b193b3849174b7409740b540905395409140b0849053534140319540547143715071))).map Grid.toRows)
private def box27658_0_gram122_run0 : Option (Grid 12) := box27658_0_gram122_run0Rows.map Grid.ofRows
private theorem box27658_0_gram122_run0_eq : (box27658_0_gram120_right.bind (run row27658Orientation.signs 23 0xb590954065bab673b781b184b193b3849174b7409740b540905395409140b0849053534140319540547143715071)) = box27658_0_gram122_run0 := by decide +kernel

private theorem box27658_0_gram122_run : box27658_0_gram120_right.bind (run row27658Orientation.signs 23 0xb590954065bab673b781b184b193b3849174b7409740b540905395409140b0849053534140319540547143715071) = box27658_0_gram122_run0 :=
  box27658_0_gram122_run0_eq

private def box27658_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram122_run0 0 0 0 7 (138656636211480) false).map Grid.toRows)
private def box27658_0_gram122_left : Option (Grid 12) := box27658_0_gram122_leftRows.map Grid.ofRows
private theorem box27658_0_gram122_left_eq : splitChild? row27658Orientation.signs box27658_0_gram122_run0 0 0 0 7 (138656636211480) false = box27658_0_gram122_left := by decide +kernel

private def box27658_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram122_run0 0 0 0 7 (138656636211480) true).map Grid.toRows)
private def box27658_0_gram122_right : Option (Grid 12) := box27658_0_gram122_rightRows.map Grid.ofRows
private theorem box27658_0_gram122_right_eq : splitChild? row27658Orientation.signs box27658_0_gram122_run0 0 0 0 7 (138656636211480) true = box27658_0_gram122_right := by decide +kernel

private def box27658_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram122_left.bind (run row27658Orientation.signs 20 0x86b9b6a5867065ba6053b590984090539540b084b673905353414031b38476326532437132707310))).map Grid.toRows)
private def box27658_0_gram123_run0 : Option (Grid 12) := box27658_0_gram123_run0Rows.map Grid.ofRows
private theorem box27658_0_gram123_run0_eq : (box27658_0_gram122_left.bind (run row27658Orientation.signs 20 0x86b9b6a5867065ba6053b590984090539540b084b673905353414031b38476326532437132707310)) = box27658_0_gram123_run0 := by decide +kernel

private theorem box27658_0_gram123_run : box27658_0_gram122_left.bind (run row27658Orientation.signs 20 0x86b9b6a5867065ba6053b590984090539540b084b673905353414031b38476326532437132707310) = box27658_0_gram123_run0 :=
  box27658_0_gram123_run0_eq

private def box27658_0_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram123_run0 0 0 1 7 (-65651721022148) false).map Grid.toRows)
private def box27658_0_gram123_left : Option (Grid 12) := box27658_0_gram123_leftRows.map Grid.ofRows
private theorem box27658_0_gram123_left_eq : splitChild? row27658Orientation.signs box27658_0_gram123_run0 0 0 1 7 (-65651721022148) false = box27658_0_gram123_left := by decide +kernel

private def box27658_0_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram123_run0 0 0 1 7 (-65651721022148) true).map Grid.toRows)
private def box27658_0_gram123_right : Option (Grid 12) := box27658_0_gram123_rightRows.map Grid.ofRows
private theorem box27658_0_gram123_right_eq : splitChild? row27658Orientation.signs box27658_0_gram123_run0 0 0 1 7 (-65651721022148) true = box27658_0_gram123_right := by decide +kernel

private def box27658_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram123_left.bind (run row27658Orientation.signs 22 0xb5a6b6a5b593b683653286715341954065ba86b9b5a6b376b6a56174b6737632653254714371507132707310))).map Grid.toRows)
private def box27658_0_gram124_run0 : Option (Grid 12) := box27658_0_gram124_run0Rows.map Grid.ofRows
private theorem box27658_0_gram124_run0_eq : (box27658_0_gram123_left.bind (run row27658Orientation.signs 22 0xb5a6b6a5b593b683653286715341954065ba86b9b5a6b376b6a56174b6737632653254714371507132707310)) = box27658_0_gram124_run0 := by decide +kernel

private theorem box27658_0_gram124_run : box27658_0_gram123_left.bind (run row27658Orientation.signs 22 0xb5a6b6a5b593b683653286715341954065ba86b9b5a6b376b6a56174b6737632653254714371507132707310) = box27658_0_gram124_run0 :=
  box27658_0_gram124_run0_eq

def box27658_0_gram124 : Tree 12 := .close 22 0xb5a6b6a5b593b683653286715341954065ba86b9b5a6b376b6a56174b6737632653254714371507132707310
private theorem box27658_0_gram124_checked : box27658_0_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram123_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram124_run (by decide +kernel)

private def box27658_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram123_right.bind (run row27658Orientation.signs 19 0x764164b861b8b176b6a561756174b67386736173863276326532b78153718271327021707310))).map Grid.toRows)
private def box27658_0_gram125_run0 : Option (Grid 12) := box27658_0_gram125_run0Rows.map Grid.ofRows
private theorem box27658_0_gram125_run0_eq : (box27658_0_gram123_right.bind (run row27658Orientation.signs 19 0x764164b861b8b176b6a561756174b67386736173863276326532b78153718271327021707310)) = box27658_0_gram125_run0 := by decide +kernel

private theorem box27658_0_gram125_run : box27658_0_gram123_right.bind (run row27658Orientation.signs 19 0x764164b861b8b176b6a561756174b67386736173863276326532b78153718271327021707310) = box27658_0_gram125_run0 :=
  box27658_0_gram125_run0_eq

def box27658_0_gram125 : Tree 12 := .close 19 0x764164b861b8b176b6a561756174b67386736173863276326532b78153718271327021707310
private theorem box27658_0_gram125_checked : box27658_0_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram123_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram125_run (by decide +kernel)

def box27658_0_gram123 : Tree 12 := .split 20 0x86b9b6a5867065ba6053b590984090539540b084b673905353414031b38476326532437132707310 1 7 (-65651721022148) box27658_0_gram124 box27658_0_gram125
private theorem box27658_0_gram123_checked : box27658_0_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram122_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram123_run box27658_0_gram123_left_eq box27658_0_gram123_right_eq box27658_0_gram124_checked box27658_0_gram125_checked

private def box27658_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram122_right.bind (run row27658Orientation.signs 21 0xb176b6a5617565325341b590954065bab5a6b6a5b0846174b67390537632653243718071507132707310))).map Grid.toRows)
private def box27658_0_gram126_run0 : Option (Grid 12) := box27658_0_gram126_run0Rows.map Grid.ofRows
private theorem box27658_0_gram126_run0_eq : (box27658_0_gram122_right.bind (run row27658Orientation.signs 21 0xb176b6a5617565325341b590954065bab5a6b6a5b0846174b67390537632653243718071507132707310)) = box27658_0_gram126_run0 := by decide +kernel

private theorem box27658_0_gram126_run : box27658_0_gram122_right.bind (run row27658Orientation.signs 21 0xb176b6a5617565325341b590954065bab5a6b6a5b0846174b67390537632653243718071507132707310) = box27658_0_gram126_run0 :=
  box27658_0_gram126_run0_eq

def box27658_0_gram126 : Tree 12 := .close 21 0xb176b6a5617565325341b590954065bab5a6b6a5b0846174b67390537632653243718071507132707310
private theorem box27658_0_gram126_checked : box27658_0_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram126_run (by decide +kernel)

def box27658_0_gram122 : Tree 12 := .split 23 0xb590954065bab673b781b184b193b3849174b7409740b540905395409140b0849053534140319540547143715071 0 7 (138656636211480) box27658_0_gram123 box27658_0_gram126
private theorem box27658_0_gram122_checked : box27658_0_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram120_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram122_run box27658_0_gram122_left_eq box27658_0_gram122_right_eq box27658_0_gram123_checked box27658_0_gram126_checked

def box27658_0_gram120 : Tree 12 := .split 5 0x86727632827032707310 1 7 (-69654939710474) box27658_0_gram121 box27658_0_gram122
private theorem box27658_0_gram120_checked : box27658_0_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram119_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram120_run box27658_0_gram120_left_eq box27658_0_gram120_right_eq box27658_0_gram121_checked box27658_0_gram122_checked

private def box27658_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram119_right.bind (run row27658Orientation.signs 25 0xb5a6b6a5b68486326532647182703250b640b540b08486735273617386726472763280715071407142318270327021707310))).map Grid.toRows)
private def box27658_0_gram127_run0 : Option (Grid 12) := box27658_0_gram127_run0Rows.map Grid.ofRows
private theorem box27658_0_gram127_run0_eq : (box27658_0_gram119_right.bind (run row27658Orientation.signs 25 0xb5a6b6a5b68486326532647182703250b640b540b08486735273617386726472763280715071407142318270327021707310)) = box27658_0_gram127_run0 := by decide +kernel

private theorem box27658_0_gram127_run : box27658_0_gram119_right.bind (run row27658Orientation.signs 25 0xb5a6b6a5b68486326532647182703250b640b540b08486735273617386726472763280715071407142318270327021707310) = box27658_0_gram127_run0 :=
  box27658_0_gram127_run0_eq

def box27658_0_gram127 : Tree 12 := .close 25 0xb5a6b6a5b68486326532647182703250b640b540b08486735273617386726472763280715071407142318270327021707310
private theorem box27658_0_gram127_checked : box27658_0_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram119_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram127_run (by decide +kernel)

def box27658_0_gram119 : Tree 12 := .split 8 0xb0839540b38461524350765380715071 0 7 (144611243741841) box27658_0_gram120 box27658_0_gram127
private theorem box27658_0_gram119_checked : box27658_0_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram118_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram119_run box27658_0_gram119_left_eq box27658_0_gram119_right_eq box27658_0_gram120_checked box27658_0_gram127_checked

private def box27658_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram118_right.bind (run row27658Orientation.signs 17 0x7154b08361525471b384715486537653857154714371807150714350715454715071))).map Grid.toRows)
private def box27658_0_gram128_run0 : Option (Grid 12) := box27658_0_gram128_run0Rows.map Grid.ofRows
private theorem box27658_0_gram128_run0_eq : (box27658_0_gram118_right.bind (run row27658Orientation.signs 17 0x7154b08361525471b384715486537653857154714371807150714350715454715071)) = box27658_0_gram128_run0 := by decide +kernel

private theorem box27658_0_gram128_run : box27658_0_gram118_right.bind (run row27658Orientation.signs 17 0x7154b08361525471b384715486537653857154714371807150714350715454715071) = box27658_0_gram128_run0 :=
  box27658_0_gram128_run0_eq

private def box27658_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram128_run0 0 0 0 7 (144611243741841) false).map Grid.toRows)
private def box27658_0_gram128_left : Option (Grid 12) := box27658_0_gram128_leftRows.map Grid.ofRows
private theorem box27658_0_gram128_left_eq : splitChild? row27658Orientation.signs box27658_0_gram128_run0 0 0 0 7 (144611243741841) false = box27658_0_gram128_left := by decide +kernel

private def box27658_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram128_run0 0 0 0 7 (144611243741841) true).map Grid.toRows)
private def box27658_0_gram128_right : Option (Grid 12) := box27658_0_gram128_rightRows.map Grid.ofRows
private theorem box27658_0_gram128_right_eq : splitChild? row27658Orientation.signs box27658_0_gram128_run0 0 0 0 7 (144611243741841) true = box27658_0_gram128_right := by decide +kernel

private def box27658_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram128_left.bind (run row27658Orientation.signs 22 0x7154857154715341403143509540715490535471437150715341403143509540715490535471437150719540))).map Grid.toRows)
private def box27658_0_gram129_run0 : Option (Grid 12) := box27658_0_gram129_run0Rows.map Grid.ofRows
private theorem box27658_0_gram129_run0_eq : (box27658_0_gram128_left.bind (run row27658Orientation.signs 22 0x7154857154715341403143509540715490535471437150715341403143509540715490535471437150719540)) = box27658_0_gram129_run0 := by decide +kernel

private theorem box27658_0_gram129_run : box27658_0_gram128_left.bind (run row27658Orientation.signs 22 0x7154857154715341403143509540715490535471437150715341403143509540715490535471437150719540) = box27658_0_gram129_run0 :=
  box27658_0_gram129_run0_eq

private def box27658_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram129_run0 0 0 0 7 (138656636211480) false).map Grid.toRows)
private def box27658_0_gram129_left : Option (Grid 12) := box27658_0_gram129_leftRows.map Grid.ofRows
private theorem box27658_0_gram129_left_eq : splitChild? row27658Orientation.signs box27658_0_gram129_run0 0 0 0 7 (138656636211480) false = box27658_0_gram129_left := by decide +kernel

private def box27658_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram129_run0 0 0 0 7 (138656636211480) true).map Grid.toRows)
private def box27658_0_gram129_right : Option (Grid 12) := box27658_0_gram129_rightRows.map Grid.ofRows
private theorem box27658_0_gram129_right_eq : splitChild? row27658Orientation.signs box27658_0_gram129_run0 0 0 0 7 (138656636211480) true = box27658_0_gram129_right := by decide +kernel

private def box27658_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram129_left.bind (run row27658Orientation.signs 23 0xb296b6a5b28465325341b29082704270b640b540b084807364539253425365325371437140714031437032707310))).map Grid.toRows)
private def box27658_0_gram130_run0 : Option (Grid 12) := box27658_0_gram130_run0Rows.map Grid.ofRows
private theorem box27658_0_gram130_run0_eq : (box27658_0_gram129_left.bind (run row27658Orientation.signs 23 0xb296b6a5b28465325341b29082704270b640b540b084807364539253425365325371437140714031437032707310)) = box27658_0_gram130_run0 := by decide +kernel

private theorem box27658_0_gram130_run : box27658_0_gram129_left.bind (run row27658Orientation.signs 23 0xb296b6a5b28465325341b29082704270b640b540b084807364539253425365325371437140714031437032707310) = box27658_0_gram130_run0 :=
  box27658_0_gram130_run0_eq

def box27658_0_gram130 : Tree 12 := .close 23 0xb296b6a5b28465325341b29082704270b640b540b084807364539253425365325371437140714031437032707310
private theorem box27658_0_gram130_checked : box27658_0_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram129_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram130_run (by decide +kernel)

private def box27658_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram129_right.bind (run row27658Orientation.signs 32 0x867586b4b6846532867164903250762065ba86b964b961b9b6a5987590536053653264715341b5904350b6409540914065bab695b184b084b193905365326132647153414031b590435095409140b384b0849174617461739053607276324371807150713270217097407310))).map Grid.toRows)
private def box27658_0_gram131_run0 : Option (Grid 12) := box27658_0_gram131_run0Rows.map Grid.ofRows
private theorem box27658_0_gram131_run0_eq : (box27658_0_gram129_right.bind (run row27658Orientation.signs 32 0x867586b4b6846532867164903250762065ba86b964b961b9b6a5987590536053653264715341b5904350b6409540914065bab695b184b084b193905365326132647153414031b590435095409140b384b0849174617461739053607276324371807150713270217097407310)) = box27658_0_gram131_run0 := by decide +kernel

private def box27658_0_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram131_run0.bind (run row27658Orientation.signs 22 0x867586b4b6846532867164903250762065ba86b964b961b9b6a5987590536053653264715341b5904350b640))).map Grid.toRows)
private def box27658_0_gram131_run32 : Option (Grid 12) := box27658_0_gram131_run32Rows.map Grid.ofRows
private theorem box27658_0_gram131_run32_eq : (box27658_0_gram131_run0.bind (run row27658Orientation.signs 22 0x867586b4b6846532867164903250762065ba86b964b961b9b6a5987590536053653264715341b5904350b640)) = box27658_0_gram131_run32 := by decide +kernel

private theorem box27658_0_gram131_run : box27658_0_gram129_right.bind (run row27658Orientation.signs 54 0x867586b4b6846532867164903250762065ba86b964b961b9b6a5987590536053653264715341b5904350b6409540914065bab695b184b084b193905365326132647153414031b590435095409140b384b0849174617461739053607276324371807150713270217097407310) = box27658_0_gram131_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x867586b4b6846532867164903250762065ba86b964b961b9b6a5987590536053653264715341b5904350b6409540914065bab695b184b084b193905365326132647153414031b590435095409140b384b0849174617461739053607276324371807150713270217097407310 box27658_0_gram131_run0_eq (box27658_0_gram131_run32_eq)

def box27658_0_gram131 : Tree 12 := .close 54 0x867586b4b6846532867164903250762065ba86b964b961b9b6a5987590536053653264715341b5904350b6409540914065bab695b184b084b193905365326132647153414031b590435095409140b384b0849174617461739053607276324371807150713270217097407310
private theorem box27658_0_gram131_checked : box27658_0_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram129_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram131_run (by decide +kernel)

def box27658_0_gram129 : Tree 12 := .split 22 0x7154857154715341403143509540715490535471437150715341403143509540715490535471437150719540 0 7 (138656636211480) box27658_0_gram130 box27658_0_gram131
private theorem box27658_0_gram129_checked : box27658_0_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram128_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram129_run box27658_0_gram129_left_eq box27658_0_gram129_right_eq box27658_0_gram130_checked box27658_0_gram131_checked

private def box27658_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram128_right.bind (run row27658Orientation.signs 19 0x65bab5a6b6a5b69565325341b59032509540b084905343718071507153414031435095407310))).map Grid.toRows)
private def box27658_0_gram132_run0 : Option (Grid 12) := box27658_0_gram132_run0Rows.map Grid.ofRows
private theorem box27658_0_gram132_run0_eq : (box27658_0_gram128_right.bind (run row27658Orientation.signs 19 0x65bab5a6b6a5b69565325341b59032509540b084905343718071507153414031435095407310)) = box27658_0_gram132_run0 := by decide +kernel

private theorem box27658_0_gram132_run : box27658_0_gram128_right.bind (run row27658Orientation.signs 19 0x65bab5a6b6a5b69565325341b59032509540b084905343718071507153414031435095407310) = box27658_0_gram132_run0 :=
  box27658_0_gram132_run0_eq

def box27658_0_gram132 : Tree 12 := .close 19 0x65bab5a6b6a5b69565325341b59032509540b084905343718071507153414031435095407310
private theorem box27658_0_gram132_checked : box27658_0_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram128_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram132_run (by decide +kernel)

def box27658_0_gram128 : Tree 12 := .split 17 0x7154b08361525471b384715486537653857154714371807150714350715454715071 0 7 (144611243741841) box27658_0_gram129 box27658_0_gram132
private theorem box27658_0_gram128_checked : box27658_0_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram118_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram128_run box27658_0_gram128_left_eq box27658_0_gram128_right_eq box27658_0_gram129_checked box27658_0_gram132_checked

def box27658_0_gram118 : Tree 12 := .split 1 0x6072 1 7 (-61648502333822) box27658_0_gram119 box27658_0_gram128
private theorem box27658_0_gram118_checked : box27658_0_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram100_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram118_run box27658_0_gram118_left_eq box27658_0_gram118_right_eq box27658_0_gram119_checked box27658_0_gram128_checked

def box27658_0_gram100 : Tree 12 := .split 0 0x0 0 7 (132702028681120) box27658_0_gram101 box27658_0_gram118
private theorem box27658_0_gram100_checked : box27658_0_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram99_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram100_run box27658_0_gram100_left_eq box27658_0_gram100_right_eq box27658_0_gram101_checked box27658_0_gram118_checked

private def box27658_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram99_right.bind (run row27658Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27658_0_gram133_run0 : Option (Grid 12) := box27658_0_gram133_run0Rows.map Grid.ofRows
private theorem box27658_0_gram133_run0_eq : (box27658_0_gram99_right.bind (run row27658Orientation.signs 1 0x7541)) = box27658_0_gram133_run0 := by decide +kernel

private theorem box27658_0_gram133_run : box27658_0_gram99_right.bind (run row27658Orientation.signs 1 0x7541) = box27658_0_gram133_run0 :=
  box27658_0_gram133_run0_eq

def box27658_0_gram133 : Tree 12 := .close 1 0x7541
private theorem box27658_0_gram133_checked : box27658_0_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram99_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram133_run (by decide +kernel)

def box27658_0_gram99 : Tree 12 := .split 0 0x0 1 7 (-45635627580518) box27658_0_gram100 box27658_0_gram133
private theorem box27658_0_gram99_checked : box27658_0_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram98_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram99_run box27658_0_gram99_left_eq box27658_0_gram99_right_eq box27658_0_gram100_checked box27658_0_gram133_checked

private def box27658_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram98_right.bind (run row27658Orientation.signs 2 0x71545470))).map Grid.toRows)
private def box27658_0_gram134_run0 : Option (Grid 12) := box27658_0_gram134_run0Rows.map Grid.ofRows
private theorem box27658_0_gram134_run0_eq : (box27658_0_gram98_right.bind (run row27658Orientation.signs 2 0x71545470)) = box27658_0_gram134_run0 := by decide +kernel

private theorem box27658_0_gram134_run : box27658_0_gram98_right.bind (run row27658Orientation.signs 2 0x71545470) = box27658_0_gram134_run0 :=
  box27658_0_gram134_run0_eq

private def box27658_0_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram134_run0 0 0 1 7 (-56179009010481) false).map Grid.toRows)
private def box27658_0_gram134_left : Option (Grid 12) := box27658_0_gram134_leftRows.map Grid.ofRows
private theorem box27658_0_gram134_left_eq : splitChild? row27658Orientation.signs box27658_0_gram134_run0 0 0 1 7 (-56179009010481) false = box27658_0_gram134_left := by decide +kernel

private def box27658_0_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram134_run0 0 0 1 7 (-56179009010481) true).map Grid.toRows)
private def box27658_0_gram134_right : Option (Grid 12) := box27658_0_gram134_rightRows.map Grid.ofRows
private theorem box27658_0_gram134_right_eq : splitChild? row27658Orientation.signs box27658_0_gram134_run0 0 0 1 7 (-56179009010481) true = box27658_0_gram134_right := by decide +kernel

private def box27658_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram134_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_0_gram135_run0 : Option (Grid 12) := box27658_0_gram135_run0Rows.map Grid.ofRows
private theorem box27658_0_gram135_run0_eq : (box27658_0_gram134_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_0_gram135_run0 := by decide +kernel

private theorem box27658_0_gram135_run : box27658_0_gram134_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_0_gram135_run0 :=
  box27658_0_gram135_run0_eq

def box27658_0_gram135 : Tree 12 := .close 1 0x7210
private theorem box27658_0_gram135_checked : box27658_0_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram134_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram135_run (by decide +kernel)

private def box27658_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram134_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_0_gram136_run0 : Option (Grid 12) := box27658_0_gram136_run0Rows.map Grid.ofRows
private theorem box27658_0_gram136_run0_eq : (box27658_0_gram134_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_0_gram136_run0 := by decide +kernel

private theorem box27658_0_gram136_run : box27658_0_gram134_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_0_gram136_run0 :=
  box27658_0_gram136_run0_eq

def box27658_0_gram136 : Tree 12 := .close 1 0x5471
private theorem box27658_0_gram136_checked : box27658_0_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram134_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram136_run (by decide +kernel)

def box27658_0_gram134 : Tree 12 := .split 2 0x71545470 1 7 (-56179009010481) box27658_0_gram135 box27658_0_gram136
private theorem box27658_0_gram134_checked : box27658_0_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram98_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram134_run box27658_0_gram134_left_eq box27658_0_gram134_right_eq box27658_0_gram135_checked box27658_0_gram136_checked

def box27658_0_gram98 : Tree 12 := .split 2 0x85415471 0 7 (156520458802562) box27658_0_gram99 box27658_0_gram134
theorem box27658_0_gram98_checked : box27658_0_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram76_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram98_run box27658_0_gram98_left_eq box27658_0_gram98_right_eq box27658_0_gram99_checked box27658_0_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
