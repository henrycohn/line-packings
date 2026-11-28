module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram70_left.bind (run row27658Orientation.signs 5 0x97539540807150717310))).map Grid.toRows)
private def box27658_5_gram71_run0 : Option (Grid 12) := box27658_5_gram71_run0Rows.map Grid.ofRows
private theorem box27658_5_gram71_run0_eq : (box27658_5_gram70_left.bind (run row27658Orientation.signs 5 0x97539540807150717310)) = box27658_5_gram71_run0 := by decide +kernel

private theorem box27658_5_gram71_run : box27658_5_gram70_left.bind (run row27658Orientation.signs 5 0x97539540807150717310) = box27658_5_gram71_run0 :=
  box27658_5_gram71_run0_eq

private def box27658_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram71_run0 0 0 0 7 (100805217387496) false).map Grid.toRows)
private def box27658_5_gram71_left : Option (Grid 12) := box27658_5_gram71_leftRows.map Grid.ofRows
private theorem box27658_5_gram71_left_eq : splitChild? row27658Orientation.signs box27658_5_gram71_run0 0 0 0 7 (100805217387496) false = box27658_5_gram71_left := by decide +kernel

private def box27658_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram71_run0 0 0 0 7 (100805217387496) true).map Grid.toRows)
private def box27658_5_gram71_right : Option (Grid 12) := box27658_5_gram71_rightRows.map Grid.ofRows
private theorem box27658_5_gram71_right_eq : splitChild? row27658Orientation.signs box27658_5_gram71_run0 0 0 0 7 (100805217387496) true = box27658_5_gram71_right := by decide +kernel

private theorem box27658_5_gram72_run : box27658_5_gram71_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram71_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram71_left

private def box27658_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram71_left 0 0 1 7 (-92967601078091) false).map Grid.toRows)
private def box27658_5_gram72_left : Option (Grid 12) := box27658_5_gram72_leftRows.map Grid.ofRows
private theorem box27658_5_gram72_left_eq : splitChild? row27658Orientation.signs box27658_5_gram71_left 0 0 1 7 (-92967601078091) false = box27658_5_gram72_left := by decide +kernel

private def box27658_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram71_left 0 0 1 7 (-92967601078091) true).map Grid.toRows)
private def box27658_5_gram72_right : Option (Grid 12) := box27658_5_gram72_rightRows.map Grid.ofRows
private theorem box27658_5_gram72_right_eq : splitChild? row27658Orientation.signs box27658_5_gram71_left 0 0 1 7 (-92967601078091) true = box27658_5_gram72_right := by decide +kernel

private def box27658_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram72_left.bind (run row27658Orientation.signs 4 0x5471807143707310))).map Grid.toRows)
private def box27658_5_gram73_run0 : Option (Grid 12) := box27658_5_gram73_run0Rows.map Grid.ofRows
private theorem box27658_5_gram73_run0_eq : (box27658_5_gram72_left.bind (run row27658Orientation.signs 4 0x5471807143707310)) = box27658_5_gram73_run0 := by decide +kernel

private theorem box27658_5_gram73_run : box27658_5_gram72_left.bind (run row27658Orientation.signs 4 0x5471807143707310) = box27658_5_gram73_run0 :=
  box27658_5_gram73_run0_eq

private def box27658_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram73_run0 0 0 0 7 (94960812876795) false).map Grid.toRows)
private def box27658_5_gram73_left : Option (Grid 12) := box27658_5_gram73_leftRows.map Grid.ofRows
private theorem box27658_5_gram73_left_eq : splitChild? row27658Orientation.signs box27658_5_gram73_run0 0 0 0 7 (94960812876795) false = box27658_5_gram73_left := by decide +kernel

private def box27658_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram73_run0 0 0 0 7 (94960812876795) true).map Grid.toRows)
private def box27658_5_gram73_right : Option (Grid 12) := box27658_5_gram73_rightRows.map Grid.ofRows
private theorem box27658_5_gram73_right_eq : splitChild? row27658Orientation.signs box27658_5_gram73_run0 0 0 0 7 (94960812876795) true = box27658_5_gram73_right := by decide +kernel

private def box27658_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram73_left.bind (run row27658Orientation.signs 18 0x9173b5405071b2909270b17097402130b384b0845074b083807342534371407132707310))).map Grid.toRows)
private def box27658_5_gram74_run0 : Option (Grid 12) := box27658_5_gram74_run0Rows.map Grid.ofRows
private theorem box27658_5_gram74_run0_eq : (box27658_5_gram73_left.bind (run row27658Orientation.signs 18 0x9173b5405071b2909270b17097402130b384b0845074b083807342534371407132707310)) = box27658_5_gram74_run0 := by decide +kernel

private theorem box27658_5_gram74_run : box27658_5_gram73_left.bind (run row27658Orientation.signs 18 0x9173b5405071b2909270b17097402130b384b0845074b083807342534371407132707310) = box27658_5_gram74_run0 :=
  box27658_5_gram74_run0_eq

private def box27658_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram74_run0 0 0 1 7 (-98252175852406) false).map Grid.toRows)
private def box27658_5_gram74_left : Option (Grid 12) := box27658_5_gram74_leftRows.map Grid.ofRows
private theorem box27658_5_gram74_left_eq : splitChild? row27658Orientation.signs box27658_5_gram74_run0 0 0 1 7 (-98252175852406) false = box27658_5_gram74_left := by decide +kernel

private def box27658_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram74_run0 0 0 1 7 (-98252175852406) true).map Grid.toRows)
private def box27658_5_gram74_right : Option (Grid 12) := box27658_5_gram74_rightRows.map Grid.ofRows
private theorem box27658_5_gram74_right_eq : splitChild? row27658Orientation.signs box27658_5_gram74_run0 0 0 1 7 (-98252175852406) true = box27658_5_gram74_right := by decide +kernel

private def box27658_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram74_left.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b59365325341b621b670b74095406097b296b6a5b384b284b184b084b193917392539053763265326132b281847154714371827152714271807150714071534143703270217095407310))).map Grid.toRows)
private def box27658_5_gram75_run0 : Option (Grid 12) := box27658_5_gram75_run0Rows.map Grid.ofRows
private theorem box27658_5_gram75_run0_eq : (box27658_5_gram74_left.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b59365325341b621b670b74095406097b296b6a5b384b284b184b084b193917392539053763265326132b281847154714371827152714271807150714071534143703270217095407310)) = box27658_5_gram75_run0 := by decide +kernel

private def box27658_5_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram75_run0.bind (run row27658Orientation.signs 8 0x65bab5a6b6a5b59365325341b621b670))).map Grid.toRows)
private def box27658_5_gram75_run32 : Option (Grid 12) := box27658_5_gram75_run32Rows.map Grid.ofRows
private theorem box27658_5_gram75_run32_eq : (box27658_5_gram75_run0.bind (run row27658Orientation.signs 8 0x65bab5a6b6a5b59365325341b621b670)) = box27658_5_gram75_run32 := by decide +kernel

private theorem box27658_5_gram75_run : box27658_5_gram74_left.bind (run row27658Orientation.signs 40 0x65bab5a6b6a5b59365325341b621b670b74095406097b296b6a5b384b284b184b084b193917392539053763265326132b281847154714371827152714271807150714071534143703270217095407310) = box27658_5_gram75_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x65bab5a6b6a5b59365325341b621b670b74095406097b296b6a5b384b284b184b084b193917392539053763265326132b281847154714371827152714271807150714071534143703270217095407310 box27658_5_gram75_run0_eq (box27658_5_gram75_run32_eq)

def box27658_5_gram75 : Tree 12 := .close 40 0x65bab5a6b6a5b59365325341b621b670b74095406097b296b6a5b384b284b184b084b193917392539053763265326132b281847154714371827152714271807150714071534143703270217095407310
private theorem box27658_5_gram75_checked : box27658_5_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram74_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram75_run (by decide +kernel)

private def box27658_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram74_right.bind (run row27658Orientation.signs 32 0xb296b6a5b284925365325341b62184708270b5409540b296b284b184b084b193827391738173807392536132b28184715471437182715271427150714071532132709170217095407310))).map Grid.toRows)
private def box27658_5_gram76_run0 : Option (Grid 12) := box27658_5_gram76_run0Rows.map Grid.ofRows
private theorem box27658_5_gram76_run0_eq : (box27658_5_gram74_right.bind (run row27658Orientation.signs 32 0xb296b6a5b284925365325341b62184708270b5409540b296b284b184b084b193827391738173807392536132b28184715471437182715271427150714071532132709170217095407310)) = box27658_5_gram76_run0 := by decide +kernel

private def box27658_5_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram76_run0.bind (run row27658Orientation.signs 5 0xb296b6a5b28492536532))).map Grid.toRows)
private def box27658_5_gram76_run32 : Option (Grid 12) := box27658_5_gram76_run32Rows.map Grid.ofRows
private theorem box27658_5_gram76_run32_eq : (box27658_5_gram76_run0.bind (run row27658Orientation.signs 5 0xb296b6a5b28492536532)) = box27658_5_gram76_run32 := by decide +kernel

private theorem box27658_5_gram76_run : box27658_5_gram74_right.bind (run row27658Orientation.signs 37 0xb296b6a5b284925365325341b62184708270b5409540b296b284b184b084b193827391738173807392536132b28184715471437182715271427150714071532132709170217095407310) = box27658_5_gram76_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb296b6a5b284925365325341b62184708270b5409540b296b284b184b084b193827391738173807392536132b28184715471437182715271427150714071532132709170217095407310 box27658_5_gram76_run0_eq (box27658_5_gram76_run32_eq)

def box27658_5_gram76 : Tree 12 := .close 37 0xb296b6a5b284925365325341b62184708270b5409540b296b284b184b084b193827391738173807392536132b28184715471437182715271427150714071532132709170217095407310
private theorem box27658_5_gram76_checked : box27658_5_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram74_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram76_run (by decide +kernel)

def box27658_5_gram74 : Tree 12 := .split 18 0x9173b5405071b2909270b17097402130b384b0845074b083807342534371407132707310 1 7 (-98252175852406) box27658_5_gram75 box27658_5_gram76
private theorem box27658_5_gram74_checked : box27658_5_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram74_run box27658_5_gram74_left_eq box27658_5_gram74_right_eq box27658_5_gram75_checked box27658_5_gram76_checked

private def box27658_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram73_right.bind (run row27658Orientation.signs 9 0x217442704071403142534371807132707310))).map Grid.toRows)
private def box27658_5_gram77_run0 : Option (Grid 12) := box27658_5_gram77_run0Rows.map Grid.ofRows
private theorem box27658_5_gram77_run0_eq : (box27658_5_gram73_right.bind (run row27658Orientation.signs 9 0x217442704071403142534371807132707310)) = box27658_5_gram77_run0 := by decide +kernel

private theorem box27658_5_gram77_run : box27658_5_gram73_right.bind (run row27658Orientation.signs 9 0x217442704071403142534371807132707310) = box27658_5_gram77_run0 :=
  box27658_5_gram77_run0_eq

private def box27658_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram77_run0 0 0 1 7 (-98252175852406) false).map Grid.toRows)
private def box27658_5_gram77_left : Option (Grid 12) := box27658_5_gram77_leftRows.map Grid.ofRows
private theorem box27658_5_gram77_left_eq : splitChild? row27658Orientation.signs box27658_5_gram77_run0 0 0 1 7 (-98252175852406) false = box27658_5_gram77_left := by decide +kernel

private def box27658_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram77_run0 0 0 1 7 (-98252175852406) true).map Grid.toRows)
private def box27658_5_gram77_right : Option (Grid 12) := box27658_5_gram77_rightRows.map Grid.ofRows
private theorem box27658_5_gram77_right_eq : splitChild? row27658Orientation.signs box27658_5_gram77_run0 0 0 1 7 (-98252175852406) true = box27658_5_gram77_right := by decide +kernel

private def box27658_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram77_left.bind (run row27658Orientation.signs 20 0x52a6a253a3b9a9b6b6a5b5936532954065bab5935273905353419540b38454714371507132707310))).map Grid.toRows)
private def box27658_5_gram78_run0 : Option (Grid 12) := box27658_5_gram78_run0Rows.map Grid.ofRows
private theorem box27658_5_gram78_run0_eq : (box27658_5_gram77_left.bind (run row27658Orientation.signs 20 0x52a6a253a3b9a9b6b6a5b5936532954065bab5935273905353419540b38454714371507132707310)) = box27658_5_gram78_run0 := by decide +kernel

private theorem box27658_5_gram78_run : box27658_5_gram77_left.bind (run row27658Orientation.signs 20 0x52a6a253a3b9a9b6b6a5b5936532954065bab5935273905353419540b38454714371507132707310) = box27658_5_gram78_run0 :=
  box27658_5_gram78_run0_eq

def box27658_5_gram78 : Tree 12 := .close 20 0x52a6a253a3b9a9b6b6a5b5936532954065bab5935273905353419540b38454714371507132707310
private theorem box27658_5_gram78_checked : box27658_5_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram77_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram78_run (by decide +kernel)

private def box27658_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram77_right.bind (run row27658Orientation.signs 31 0x965395626352954065ba92539053653250715341b670b740b54095406097b0845074b0838073607376328471547143715271507140713270217097407310))).map Grid.toRows)
private def box27658_5_gram79_run0 : Option (Grid 12) := box27658_5_gram79_run0Rows.map Grid.ofRows
private theorem box27658_5_gram79_run0_eq : (box27658_5_gram77_right.bind (run row27658Orientation.signs 31 0x965395626352954065ba92539053653250715341b670b740b54095406097b0845074b0838073607376328471547143715271507140713270217097407310)) = box27658_5_gram79_run0 := by decide +kernel

private theorem box27658_5_gram79_run : box27658_5_gram77_right.bind (run row27658Orientation.signs 31 0x965395626352954065ba92539053653250715341b670b740b54095406097b0845074b0838073607376328471547143715271507140713270217097407310) = box27658_5_gram79_run0 :=
  box27658_5_gram79_run0_eq

def box27658_5_gram79 : Tree 12 := .close 31 0x965395626352954065ba92539053653250715341b670b740b54095406097b0845074b0838073607376328471547143715271507140713270217097407310
private theorem box27658_5_gram79_checked : box27658_5_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram77_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram79_run (by decide +kernel)

def box27658_5_gram77 : Tree 12 := .split 9 0x217442704071403142534371807132707310 1 7 (-98252175852406) box27658_5_gram78 box27658_5_gram79
private theorem box27658_5_gram77_checked : box27658_5_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram77_run box27658_5_gram77_left_eq box27658_5_gram77_right_eq box27658_5_gram78_checked box27658_5_gram79_checked

def box27658_5_gram73 : Tree 12 := .split 4 0x5471807143707310 0 7 (94960812876795) box27658_5_gram74 box27658_5_gram77
private theorem box27658_5_gram73_checked : box27658_5_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram73_run box27658_5_gram73_left_eq box27658_5_gram73_right_eq box27658_5_gram74_checked box27658_5_gram77_checked

private def box27658_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram72_right.bind (run row27658Orientation.signs 25 0xb3846152b28182715271b2909270b17021704350974095402130b0845074b083807376534253547143715071407132707310))).map Grid.toRows)
private def box27658_5_gram80_run0 : Option (Grid 12) := box27658_5_gram80_run0Rows.map Grid.ofRows
private theorem box27658_5_gram80_run0_eq : (box27658_5_gram72_right.bind (run row27658Orientation.signs 25 0xb3846152b28182715271b2909270b17021704350974095402130b0845074b083807376534253547143715071407132707310)) = box27658_5_gram80_run0 := by decide +kernel

private theorem box27658_5_gram80_run : box27658_5_gram72_right.bind (run row27658Orientation.signs 25 0xb3846152b28182715271b2909270b17021704350974095402130b0845074b083807376534253547143715071407132707310) = box27658_5_gram80_run0 :=
  box27658_5_gram80_run0_eq

private def box27658_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram80_run0 0 0 0 7 (94960812876795) false).map Grid.toRows)
private def box27658_5_gram80_left : Option (Grid 12) := box27658_5_gram80_leftRows.map Grid.ofRows
private theorem box27658_5_gram80_left_eq : splitChild? row27658Orientation.signs box27658_5_gram80_run0 0 0 0 7 (94960812876795) false = box27658_5_gram80_left := by decide +kernel

private def box27658_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram80_run0 0 0 0 7 (94960812876795) true).map Grid.toRows)
private def box27658_5_gram80_right : Option (Grid 12) := box27658_5_gram80_rightRows.map Grid.ofRows
private theorem box27658_5_gram80_right_eq : splitChild? row27658Orientation.signs box27658_5_gram80_run0 0 0 0 7 (94960812876795) true = box27658_5_gram80_right := by decide +kernel

private def box27658_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram80_left.bind (run row27658Orientation.signs 32 0xb2a5a265b284b521847065bab296b284b1849253653281324051b62153218470927082704270b1709740b540b296b284b084827380739253613252714271507140715321327021707310))).map Grid.toRows)
private def box27658_5_gram81_run0 : Option (Grid 12) := box27658_5_gram81_run0Rows.map Grid.ofRows
private theorem box27658_5_gram81_run0_eq : (box27658_5_gram80_left.bind (run row27658Orientation.signs 32 0xb2a5a265b284b521847065bab296b284b1849253653281324051b62153218470927082704270b1709740b540b296b284b084827380739253613252714271507140715321327021707310)) = box27658_5_gram81_run0 := by decide +kernel

private def box27658_5_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram81_run0.bind (run row27658Orientation.signs 5 0xb2a5a265b284b5218470))).map Grid.toRows)
private def box27658_5_gram81_run32 : Option (Grid 12) := box27658_5_gram81_run32Rows.map Grid.ofRows
private theorem box27658_5_gram81_run32_eq : (box27658_5_gram81_run0.bind (run row27658Orientation.signs 5 0xb2a5a265b284b5218470)) = box27658_5_gram81_run32 := by decide +kernel

private theorem box27658_5_gram81_run : box27658_5_gram80_left.bind (run row27658Orientation.signs 37 0xb2a5a265b284b521847065bab296b284b1849253653281324051b62153218470927082704270b1709740b540b296b284b084827380739253613252714271507140715321327021707310) = box27658_5_gram81_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb2a5a265b284b521847065bab296b284b1849253653281324051b62153218470927082704270b1709740b540b296b284b084827380739253613252714271507140715321327021707310 box27658_5_gram81_run0_eq (box27658_5_gram81_run32_eq)

def box27658_5_gram81 : Tree 12 := .close 37 0xb2a5a265b284b521847065bab296b284b1849253653281324051b62153218470927082704270b1709740b540b296b284b084827380739253613252714271507140715321327021707310
private theorem box27658_5_gram81_checked : box27658_5_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram81_run (by decide +kernel)

private def box27658_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram80_right.bind (run row27658Orientation.signs 32 0x52b885b7b587b5a6b796b296b6a58571b621b7409740b54065bab296b284b184b08492539053853265328132b6215321847082704270b170b5409540b296b284b084b673807392539053763261328271527142718071507140715321427032702170b7407310))).map Grid.toRows)
private def box27658_5_gram82_run0 : Option (Grid 12) := box27658_5_gram82_run0Rows.map Grid.ofRows
private theorem box27658_5_gram82_run0_eq : (box27658_5_gram80_right.bind (run row27658Orientation.signs 32 0x52b885b7b587b5a6b796b296b6a58571b621b7409740b54065bab296b284b184b08492539053853265328132b6215321847082704270b170b5409540b296b284b084b673807392539053763261328271527142718071507140715321427032702170b7407310)) = box27658_5_gram82_run0 := by decide +kernel

private def box27658_5_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram82_run0.bind (run row27658Orientation.signs 19 0x52b885b7b587b5a6b796b296b6a58571b621b7409740b54065bab296b284b184b08492539053))).map Grid.toRows)
private def box27658_5_gram82_run32 : Option (Grid 12) := box27658_5_gram82_run32Rows.map Grid.ofRows
private theorem box27658_5_gram82_run32_eq : (box27658_5_gram82_run0.bind (run row27658Orientation.signs 19 0x52b885b7b587b5a6b796b296b6a58571b621b7409740b54065bab296b284b184b08492539053)) = box27658_5_gram82_run32 := by decide +kernel

private theorem box27658_5_gram82_run : box27658_5_gram80_right.bind (run row27658Orientation.signs 51 0x52b885b7b587b5a6b796b296b6a58571b621b7409740b54065bab296b284b184b08492539053853265328132b6215321847082704270b170b5409540b296b284b084b673807392539053763261328271527142718071507140715321427032702170b7407310) = box27658_5_gram82_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0x52b885b7b587b5a6b796b296b6a58571b621b7409740b54065bab296b284b184b08492539053853265328132b6215321847082704270b170b5409540b296b284b084b673807392539053763261328271527142718071507140715321427032702170b7407310 box27658_5_gram82_run0_eq (box27658_5_gram82_run32_eq)

def box27658_5_gram82 : Tree 12 := .close 51 0x52b885b7b587b5a6b796b296b6a58571b621b7409740b54065bab296b284b184b08492539053853265328132b6215321847082704270b170b5409540b296b284b084b673807392539053763261328271527142718071507140715321427032702170b7407310
private theorem box27658_5_gram82_checked : box27658_5_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram80_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram82_run (by decide +kernel)

def box27658_5_gram80 : Tree 12 := .split 25 0xb3846152b28182715271b2909270b17021704350974095402130b0845074b083807376534253547143715071407132707310 0 7 (94960812876795) box27658_5_gram81 box27658_5_gram82
private theorem box27658_5_gram80_checked : box27658_5_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram72_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram80_run box27658_5_gram80_left_eq box27658_5_gram80_right_eq box27658_5_gram81_checked box27658_5_gram82_checked

def box27658_5_gram72 : Tree 12 := .split 0 0x0 1 7 (-92967601078091) box27658_5_gram73 box27658_5_gram80
private theorem box27658_5_gram72_checked : box27658_5_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram72_run box27658_5_gram72_left_eq box27658_5_gram72_right_eq box27658_5_gram73_checked box27658_5_gram80_checked

private def box27658_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram71_right.bind (run row27658Orientation.signs 4 0xb384435080715071))).map Grid.toRows)
private def box27658_5_gram83_run0 : Option (Grid 12) := box27658_5_gram83_run0Rows.map Grid.ofRows
private theorem box27658_5_gram83_run0_eq : (box27658_5_gram71_right.bind (run row27658Orientation.signs 4 0xb384435080715071)) = box27658_5_gram83_run0 := by decide +kernel

private theorem box27658_5_gram83_run : box27658_5_gram71_right.bind (run row27658Orientation.signs 4 0xb384435080715071) = box27658_5_gram83_run0 :=
  box27658_5_gram83_run0_eq

private def box27658_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram83_run0 0 0 1 7 (-92967601078091) false).map Grid.toRows)
private def box27658_5_gram83_left : Option (Grid 12) := box27658_5_gram83_leftRows.map Grid.ofRows
private theorem box27658_5_gram83_left_eq : splitChild? row27658Orientation.signs box27658_5_gram83_run0 0 0 1 7 (-92967601078091) false = box27658_5_gram83_left := by decide +kernel

private def box27658_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram83_run0 0 0 1 7 (-92967601078091) true).map Grid.toRows)
private def box27658_5_gram83_right : Option (Grid 12) := box27658_5_gram83_rightRows.map Grid.ofRows
private theorem box27658_5_gram83_right_eq : splitChild? row27658Orientation.signs box27658_5_gram83_run0 0 0 1 7 (-92967601078091) true = box27658_5_gram83_right := by decide +kernel

private def box27658_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram83_left.bind (run row27658Orientation.signs 22 0xb19391749740914090539540905386725341403182709540b384b08376325471437180715071437032707310))).map Grid.toRows)
private def box27658_5_gram84_run0 : Option (Grid 12) := box27658_5_gram84_run0Rows.map Grid.ofRows
private theorem box27658_5_gram84_run0_eq : (box27658_5_gram83_left.bind (run row27658Orientation.signs 22 0xb19391749740914090539540905386725341403182709540b384b08376325471437180715071437032707310)) = box27658_5_gram84_run0 := by decide +kernel

private theorem box27658_5_gram84_run : box27658_5_gram83_left.bind (run row27658Orientation.signs 22 0xb19391749740914090539540905386725341403182709540b384b08376325471437180715071437032707310) = box27658_5_gram84_run0 :=
  box27658_5_gram84_run0_eq

private def box27658_5_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram84_run0 0 0 0 7 (106649621898197) false).map Grid.toRows)
private def box27658_5_gram84_left : Option (Grid 12) := box27658_5_gram84_leftRows.map Grid.ofRows
private theorem box27658_5_gram84_left_eq : splitChild? row27658Orientation.signs box27658_5_gram84_run0 0 0 0 7 (106649621898197) false = box27658_5_gram84_left := by decide +kernel

private def box27658_5_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram84_run0 0 0 0 7 (106649621898197) true).map Grid.toRows)
private def box27658_5_gram84_right : Option (Grid 12) := box27658_5_gram84_rightRows.map Grid.ofRows
private theorem box27658_5_gram84_right_eq : splitChild? row27658Orientation.signs box27658_5_gram84_run0 0 0 0 7 (106649621898197) true = box27658_5_gram84_right := by decide +kernel

private def box27658_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram84_left.bind (run row27658Orientation.signs 18 0x65bab59395409053954050739053534140319540b3846173217350737632437132707310))).map Grid.toRows)
private def box27658_5_gram85_run0 : Option (Grid 12) := box27658_5_gram85_run0Rows.map Grid.ofRows
private theorem box27658_5_gram85_run0_eq : (box27658_5_gram84_left.bind (run row27658Orientation.signs 18 0x65bab59395409053954050739053534140319540b3846173217350737632437132707310)) = box27658_5_gram85_run0 := by decide +kernel

private theorem box27658_5_gram85_run : box27658_5_gram84_left.bind (run row27658Orientation.signs 18 0x65bab59395409053954050739053534140319540b3846173217350737632437132707310) = box27658_5_gram85_run0 :=
  box27658_5_gram85_run0_eq

private def box27658_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram85_run0 0 0 1 7 (-98252175852406) false).map Grid.toRows)
private def box27658_5_gram85_left : Option (Grid 12) := box27658_5_gram85_leftRows.map Grid.ofRows
private theorem box27658_5_gram85_left_eq : splitChild? row27658Orientation.signs box27658_5_gram85_run0 0 0 1 7 (-98252175852406) false = box27658_5_gram85_left := by decide +kernel

private def box27658_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram85_run0 0 0 1 7 (-98252175852406) true).map Grid.toRows)
private def box27658_5_gram85_right : Option (Grid 12) := box27658_5_gram85_rightRows.map Grid.ofRows
private theorem box27658_5_gram85_right_eq : splitChild? row27658Orientation.signs box27658_5_gram85_run0 0 0 1 7 (-98252175852406) true = box27658_5_gram85_right := by decide +kernel

private def box27658_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram85_left.bind (run row27658Orientation.signs 32 0xa362a3526352a2b1b28165baa3b9b287b187a9b6a296b176b7a5b6a5b2a5b695a175b5935273a763a26392536532a35153418270b7409540a3b9a9b6b6a5a265a165b384b184b084657352736173217350739053763261328471547143718271807150714071327021707310))).map Grid.toRows)
private def box27658_5_gram86_run0 : Option (Grid 12) := box27658_5_gram86_run0Rows.map Grid.ofRows
private theorem box27658_5_gram86_run0_eq : (box27658_5_gram85_left.bind (run row27658Orientation.signs 32 0xa362a3526352a2b1b28165baa3b9b287b187a9b6a296b176b7a5b6a5b2a5b695a175b5935273a763a26392536532a35153418270b7409540a3b9a9b6b6a5a265a165b384b184b084657352736173217350739053763261328471547143718271807150714071327021707310)) = box27658_5_gram86_run0 := by decide +kernel

private def box27658_5_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram86_run0.bind (run row27658Orientation.signs 22 0xa362a3526352a2b1b28165baa3b9b287b187a9b6a296b176b7a5b6a5b2a5b695a175b5935273a763a2639253))).map Grid.toRows)
private def box27658_5_gram86_run32 : Option (Grid 12) := box27658_5_gram86_run32Rows.map Grid.ofRows
private theorem box27658_5_gram86_run32_eq : (box27658_5_gram86_run0.bind (run row27658Orientation.signs 22 0xa362a3526352a2b1b28165baa3b9b287b187a9b6a296b176b7a5b6a5b2a5b695a175b5935273a763a2639253)) = box27658_5_gram86_run32 := by decide +kernel

private theorem box27658_5_gram86_run : box27658_5_gram85_left.bind (run row27658Orientation.signs 54 0xa362a3526352a2b1b28165baa3b9b287b187a9b6a296b176b7a5b6a5b2a5b695a175b5935273a763a26392536532a35153418270b7409540a3b9a9b6b6a5a265a165b384b184b084657352736173217350739053763261328471547143718271807150714071327021707310) = box27658_5_gram86_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0xa362a3526352a2b1b28165baa3b9b287b187a9b6a296b176b7a5b6a5b2a5b695a175b5935273a763a26392536532a35153418270b7409540a3b9a9b6b6a5a265a165b384b184b084657352736173217350739053763261328471547143718271807150714071327021707310 box27658_5_gram86_run0_eq (box27658_5_gram86_run32_eq)

def box27658_5_gram86 : Tree 12 := .close 54 0xa362a3526352a2b1b28165baa3b9b287b187a9b6a296b176b7a5b6a5b2a5b695a175b5935273a763a26392536532a35153418270b7409540a3b9a9b6b6a5a265a165b384b184b084657352736173217350739053763261328471547143718271807150714071327021707310
private theorem box27658_5_gram86_checked : box27658_5_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram85_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram86_run (by decide +kernel)

private def box27658_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram85_right.bind (run row27658Orientation.signs 32 0xb5a6b6a565a3b593b683b3a2a352b2818671b26186b9a3b961b9b187a9b6b2a6a296b6a5b7638271a351b7909870927098409740954065baa9b6b6a5a16591742174b593905365326132b290927042709740954065bab5935273905353415041423140319540b384b184b08484715471437150714071))).map Grid.toRows)
private def box27658_5_gram87_run0 : Option (Grid 12) := box27658_5_gram87_run0Rows.map Grid.ofRows
private theorem box27658_5_gram87_run0_eq : (box27658_5_gram85_right.bind (run row27658Orientation.signs 32 0xb5a6b6a565a3b593b683b3a2a352b2818671b26186b9a3b961b9b187a9b6b2a6a296b6a5b7638271a351b7909870927098409740954065baa9b6b6a5a16591742174b593905365326132b290927042709740954065bab5935273905353415041423140319540b384b184b08484715471437150714071)) = box27658_5_gram87_run0 := by decide +kernel

private def box27658_5_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram87_run0.bind (run row27658Orientation.signs 27 0xb5a6b6a565a3b593b683b3a2a352b2818671b26186b9a3b961b9b187a9b6b2a6a296b6a5b7638271a351b79098709270984097409540))).map Grid.toRows)
private def box27658_5_gram87_run32 : Option (Grid 12) := box27658_5_gram87_run32Rows.map Grid.ofRows
private theorem box27658_5_gram87_run32_eq : (box27658_5_gram87_run0.bind (run row27658Orientation.signs 27 0xb5a6b6a565a3b593b683b3a2a352b2818671b26186b9a3b961b9b187a9b6b2a6a296b6a5b7638271a351b79098709270984097409540)) = box27658_5_gram87_run32 := by decide +kernel

private theorem box27658_5_gram87_run : box27658_5_gram85_right.bind (run row27658Orientation.signs 59 0xb5a6b6a565a3b593b683b3a2a352b2818671b26186b9a3b961b9b187a9b6b2a6a296b6a5b7638271a351b7909870927098409740954065baa9b6b6a5a16591742174b593905365326132b290927042709740954065bab5935273905353415041423140319540b384b184b08484715471437150714071) = box27658_5_gram87_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0xb5a6b6a565a3b593b683b3a2a352b2818671b26186b9a3b961b9b187a9b6b2a6a296b6a5b7638271a351b7909870927098409740954065baa9b6b6a5a16591742174b593905365326132b290927042709740954065bab5935273905353415041423140319540b384b184b08484715471437150714071 box27658_5_gram87_run0_eq (box27658_5_gram87_run32_eq)

def box27658_5_gram87 : Tree 12 := .close 59 0xb5a6b6a565a3b593b683b3a2a352b2818671b26186b9a3b961b9b187a9b6b2a6a296b6a5b7638271a351b7909870927098409740954065baa9b6b6a5a16591742174b593905365326132b290927042709740954065bab5935273905353415041423140319540b384b184b08484715471437150714071
private theorem box27658_5_gram87_checked : box27658_5_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram85_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram87_run (by decide +kernel)

def box27658_5_gram85 : Tree 12 := .split 18 0x65bab59395409053954050739053534140319540b3846173217350737632437132707310 1 7 (-98252175852406) box27658_5_gram86 box27658_5_gram87
private theorem box27658_5_gram85_checked : box27658_5_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram84_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram85_run box27658_5_gram85_left_eq box27658_5_gram85_right_eq box27658_5_gram86_checked box27658_5_gram87_checked

private def box27658_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram84_right.bind (run row27658Orientation.signs 19 0x52a6a2536532a3b9a9b6b6a5b5935273653253419540b3846573527390534371507132707310))).map Grid.toRows)
private def box27658_5_gram88_run0 : Option (Grid 12) := box27658_5_gram88_run0Rows.map Grid.ofRows
private theorem box27658_5_gram88_run0_eq : (box27658_5_gram84_right.bind (run row27658Orientation.signs 19 0x52a6a2536532a3b9a9b6b6a5b5935273653253419540b3846573527390534371507132707310)) = box27658_5_gram88_run0 := by decide +kernel

private theorem box27658_5_gram88_run : box27658_5_gram84_right.bind (run row27658Orientation.signs 19 0x52a6a2536532a3b9a9b6b6a5b5935273653253419540b3846573527390534371507132707310) = box27658_5_gram88_run0 :=
  box27658_5_gram88_run0_eq

def box27658_5_gram88 : Tree 12 := .close 19 0x52a6a2536532a3b9a9b6b6a5b5935273653253419540b3846573527390534371507132707310
private theorem box27658_5_gram88_checked : box27658_5_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram84_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram88_run (by decide +kernel)

def box27658_5_gram84 : Tree 12 := .split 22 0xb19391749740914090539540905386725341403182709540b384b08376325471437180715071437032707310 0 7 (106649621898197) box27658_5_gram85 box27658_5_gram88
private theorem box27658_5_gram84_checked : box27658_5_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram83_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram84_run box27658_5_gram84_left_eq box27658_5_gram84_right_eq box27658_5_gram85_checked box27658_5_gram88_checked

private def box27658_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram83_right.bind (run row27658Orientation.signs 2 0x43505471))).map Grid.toRows)
private def box27658_5_gram89_run0 : Option (Grid 12) := box27658_5_gram89_run0Rows.map Grid.ofRows
private theorem box27658_5_gram89_run0_eq : (box27658_5_gram83_right.bind (run row27658Orientation.signs 2 0x43505471)) = box27658_5_gram89_run0 := by decide +kernel

private theorem box27658_5_gram89_run : box27658_5_gram83_right.bind (run row27658Orientation.signs 2 0x43505471) = box27658_5_gram89_run0 :=
  box27658_5_gram89_run0_eq

private def box27658_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram89_run0 0 0 0 7 (106649621898197) false).map Grid.toRows)
private def box27658_5_gram89_left : Option (Grid 12) := box27658_5_gram89_leftRows.map Grid.ofRows
private theorem box27658_5_gram89_left_eq : splitChild? row27658Orientation.signs box27658_5_gram89_run0 0 0 0 7 (106649621898197) false = box27658_5_gram89_left := by decide +kernel

private def box27658_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram89_run0 0 0 0 7 (106649621898197) true).map Grid.toRows)
private def box27658_5_gram89_right : Option (Grid 12) := box27658_5_gram89_rightRows.map Grid.ofRows
private theorem box27658_5_gram89_right_eq : splitChild? row27658Orientation.signs box27658_5_gram89_run0 0 0 0 7 (106649621898197) true = box27658_5_gram89_right := by decide +kernel

private def box27658_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram89_left.bind (run row27658Orientation.signs 24 0xb2818271b2909270b1702170b7409740b540954091402130b384b0845074b08380734253617276324371407132707310))).map Grid.toRows)
private def box27658_5_gram90_run0 : Option (Grid 12) := box27658_5_gram90_run0Rows.map Grid.ofRows
private theorem box27658_5_gram90_run0_eq : (box27658_5_gram89_left.bind (run row27658Orientation.signs 24 0xb2818271b2909270b1702170b7409740b540954091402130b384b0845074b08380734253617276324371407132707310)) = box27658_5_gram90_run0 := by decide +kernel

private theorem box27658_5_gram90_run : box27658_5_gram89_left.bind (run row27658Orientation.signs 24 0xb2818271b2909270b1702170b7409740b540954091402130b384b0845074b08380734253617276324371407132707310) = box27658_5_gram90_run0 :=
  box27658_5_gram90_run0_eq

private def box27658_5_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram90_run0 0 0 1 7 (-87683026303777) false).map Grid.toRows)
private def box27658_5_gram90_left : Option (Grid 12) := box27658_5_gram90_leftRows.map Grid.ofRows
private theorem box27658_5_gram90_left_eq : splitChild? row27658Orientation.signs box27658_5_gram90_run0 0 0 1 7 (-87683026303777) false = box27658_5_gram90_left := by decide +kernel

private def box27658_5_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram90_run0 0 0 1 7 (-87683026303777) true).map Grid.toRows)
private def box27658_5_gram90_right : Option (Grid 12) := box27658_5_gram90_rightRows.map Grid.ofRows
private theorem box27658_5_gram90_right_eq : splitChild? row27658Orientation.signs box27658_5_gram90_run0 0 0 1 7 (-87683026303777) true = box27658_5_gram90_right := by decide +kernel

private def box27658_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram90_left.bind (run row27658Orientation.signs 28 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b673917376326132847154714371827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_5_gram91_run0 : Option (Grid 12) := box27658_5_gram91_run0Rows.map Grid.ofRows
private theorem box27658_5_gram91_run0_eq : (box27658_5_gram90_left.bind (run row27658Orientation.signs 28 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b673917376326132847154714371827152714271807150714071327021707310)) = box27658_5_gram91_run0 := by decide +kernel

private theorem box27658_5_gram91_run : box27658_5_gram90_left.bind (run row27658Orientation.signs 28 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b673917376326132847154714371827152714271807150714071327021707310) = box27658_5_gram91_run0 :=
  box27658_5_gram91_run0_eq

def box27658_5_gram91 : Tree 12 := .close 28 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b673917376326132847154714371827152714271807150714071327021707310
private theorem box27658_5_gram91_checked : box27658_5_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram90_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram91_run (by decide +kernel)

private def box27658_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram90_right.bind (run row27658Orientation.signs 32 0xb296b6a5b2849253653284715341b62182704270b170b5409540813065bab296b284b084b67382738073925390537632613284715471437152714271507140715321327021707310))).map Grid.toRows)
private def box27658_5_gram92_run0 : Option (Grid 12) := box27658_5_gram92_run0Rows.map Grid.ofRows
private theorem box27658_5_gram92_run0_eq : (box27658_5_gram90_right.bind (run row27658Orientation.signs 32 0xb296b6a5b2849253653284715341b62182704270b170b5409540813065bab296b284b084b67382738073925390537632613284715471437152714271507140715321327021707310)) = box27658_5_gram92_run0 := by decide +kernel

private def box27658_5_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram92_run0.bind (run row27658Orientation.signs 4 0xb296b6a5b2849253))).map Grid.toRows)
private def box27658_5_gram92_run32 : Option (Grid 12) := box27658_5_gram92_run32Rows.map Grid.ofRows
private theorem box27658_5_gram92_run32_eq : (box27658_5_gram92_run0.bind (run row27658Orientation.signs 4 0xb296b6a5b2849253)) = box27658_5_gram92_run32 := by decide +kernel

private theorem box27658_5_gram92_run : box27658_5_gram90_right.bind (run row27658Orientation.signs 36 0xb296b6a5b2849253653284715341b62182704270b170b5409540813065bab296b284b084b67382738073925390537632613284715471437152714271507140715321327021707310) = box27658_5_gram92_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0xb296b6a5b2849253653284715341b62182704270b170b5409540813065bab296b284b084b67382738073925390537632613284715471437152714271507140715321327021707310 box27658_5_gram92_run0_eq (box27658_5_gram92_run32_eq)

def box27658_5_gram92 : Tree 12 := .close 36 0xb296b6a5b2849253653284715341b62182704270b170b5409540813065bab296b284b084b67382738073925390537632613284715471437152714271507140715321327021707310
private theorem box27658_5_gram92_checked : box27658_5_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram90_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram92_run (by decide +kernel)

def box27658_5_gram90 : Tree 12 := .split 24 0xb2818271b2909270b1702170b7409740b540954091402130b384b0845074b08380734253617276324371407132707310 1 7 (-87683026303777) box27658_5_gram91 box27658_5_gram92
private theorem box27658_5_gram90_checked : box27658_5_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram89_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram90_run box27658_5_gram90_left_eq box27658_5_gram90_right_eq box27658_5_gram91_checked box27658_5_gram92_checked

private def box27658_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram89_right.bind (run row27658Orientation.signs 15 0x917497409053954053414031b384b0838672763243718071507132707310))).map Grid.toRows)
private def box27658_5_gram93_run0 : Option (Grid 12) := box27658_5_gram93_run0Rows.map Grid.ofRows
private theorem box27658_5_gram93_run0_eq : (box27658_5_gram89_right.bind (run row27658Orientation.signs 15 0x917497409053954053414031b384b0838672763243718071507132707310)) = box27658_5_gram93_run0 := by decide +kernel

private theorem box27658_5_gram93_run : box27658_5_gram89_right.bind (run row27658Orientation.signs 15 0x917497409053954053414031b384b0838672763243718071507132707310) = box27658_5_gram93_run0 :=
  box27658_5_gram93_run0_eq

private def box27658_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram93_run0 0 0 1 7 (-87683026303777) false).map Grid.toRows)
private def box27658_5_gram93_left : Option (Grid 12) := box27658_5_gram93_leftRows.map Grid.ofRows
private theorem box27658_5_gram93_left_eq : splitChild? row27658Orientation.signs box27658_5_gram93_run0 0 0 1 7 (-87683026303777) false = box27658_5_gram93_left := by decide +kernel

private def box27658_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram93_run0 0 0 1 7 (-87683026303777) true).map Grid.toRows)
private def box27658_5_gram93_right : Option (Grid 12) := box27658_5_gram93_rightRows.map Grid.ofRows
private theorem box27658_5_gram93_right_eq : splitChild? row27658Orientation.signs box27658_5_gram93_run0 0 0 1 7 (-87683026303777) true = box27658_5_gram93_right := by decide +kernel

private def box27658_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram93_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b683b35265ba86b9b6a5b2a5b6838671b79065ba86b961b9a296b6a5b6959174b5936132927098409740954065baa9b6b6a5b6952174b593905365325031b2909870927042709740954065bab084b5935273905353415041423140319540b384b184b1939173617350739053763284715471437180715071327021707310))).map Grid.toRows)
private def box27658_5_gram94_run0 : Option (Grid 12) := box27658_5_gram94_run0Rows.map Grid.ofRows
private theorem box27658_5_gram94_run0_eq : (box27658_5_gram93_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b683b35265ba86b9b6a5b2a5b6838671b79065ba86b961b9a296b6a5b6959174b5936132927098409740954065baa9b6b6a5b6952174b593905365325031b2909870927042709740954065bab084b5935273905353415041423140319540b384b184b1939173617350739053763284715471437180715071327021707310)) = box27658_5_gram94_run0 := by decide +kernel

private def box27658_5_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram94_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b683b35265ba86b9b6a5b2a5b6838671b79065ba86b961b9a296b6a5b6959174b5936132927098409740954065baa9b6b6a5b6952174b593905365325031))).map Grid.toRows)
private def box27658_5_gram94_run32 : Option (Grid 12) := box27658_5_gram94_run32Rows.map Grid.ofRows
private theorem box27658_5_gram94_run32_eq : (box27658_5_gram94_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b683b35265ba86b9b6a5b2a5b6838671b79065ba86b961b9a296b6a5b6959174b5936132927098409740954065baa9b6b6a5b6952174b593905365325031)) = box27658_5_gram94_run32 := by decide +kernel

private def box27658_5_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram94_run32.bind (run row27658Orientation.signs 4 0xb186b176b6a56175))).map Grid.toRows)
private def box27658_5_gram94_run64 : Option (Grid 12) := box27658_5_gram94_run64Rows.map Grid.ofRows
private theorem box27658_5_gram94_run64_eq : (box27658_5_gram94_run32.bind (run row27658Orientation.signs 4 0xb186b176b6a56175)) = box27658_5_gram94_run64 := by decide +kernel

private theorem box27658_5_gram94_run : box27658_5_gram93_left.bind (run row27658Orientation.signs 68 0xb186b176b6a56175b593b683b35265ba86b9b6a5b2a5b6838671b79065ba86b961b9a296b6a5b6959174b5936132927098409740954065baa9b6b6a5b6952174b593905365325031b2909870927042709740954065bab084b5935273905353415041423140319540b384b184b1939173617350739053763284715471437180715071327021707310) = box27658_5_gram94_run64 :=
  run_from_eq row27658Orientation.signs 32 36 0xb186b176b6a56175b593b683b35265ba86b9b6a5b2a5b6838671b79065ba86b961b9a296b6a5b6959174b5936132927098409740954065baa9b6b6a5b6952174b593905365325031b2909870927042709740954065bab084b5935273905353415041423140319540b384b184b1939173617350739053763284715471437180715071327021707310 box27658_5_gram94_run0_eq (run_from_eq row27658Orientation.signs 32 4 0xb186b176b6a56175b593b683b35265ba86b9b6a5b2a5b6838671b79065ba86b961b9a296b6a5b6959174b5936132927098409740954065baa9b6b6a5b6952174b593905365325031 box27658_5_gram94_run32_eq (box27658_5_gram94_run64_eq))

def box27658_5_gram94 : Tree 12 := .close 68 0xb186b176b6a56175b593b683b35265ba86b9b6a5b2a5b6838671b79065ba86b961b9a296b6a5b6959174b5936132927098409740954065baa9b6b6a5b6952174b593905365325031b2909870927042709740954065bab084b5935273905353415041423140319540b384b184b1939173617350739053763284715471437180715071327021707310
private theorem box27658_5_gram94_checked : box27658_5_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram93_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram94_run (by decide +kernel)

private def box27658_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram93_right.bind (run row27658Orientation.signs 24 0x95636352954065bab6739053527153412170b740b54095402130b384b084807376328471547143715071407132707310))).map Grid.toRows)
private def box27658_5_gram95_run0 : Option (Grid 12) := box27658_5_gram95_run0Rows.map Grid.ofRows
private theorem box27658_5_gram95_run0_eq : (box27658_5_gram93_right.bind (run row27658Orientation.signs 24 0x95636352954065bab6739053527153412170b740b54095402130b384b084807376328471547143715071407132707310)) = box27658_5_gram95_run0 := by decide +kernel

private theorem box27658_5_gram95_run : box27658_5_gram93_right.bind (run row27658Orientation.signs 24 0x95636352954065bab6739053527153412170b740b54095402130b384b084807376328471547143715071407132707310) = box27658_5_gram95_run0 :=
  box27658_5_gram95_run0_eq

def box27658_5_gram95 : Tree 12 := .close 24 0x95636352954065bab6739053527153412170b740b54095402130b384b084807376328471547143715071407132707310
private theorem box27658_5_gram95_checked : box27658_5_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram93_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram95_run (by decide +kernel)

def box27658_5_gram93 : Tree 12 := .split 15 0x917497409053954053414031b384b0838672763243718071507132707310 1 7 (-87683026303777) box27658_5_gram94 box27658_5_gram95
private theorem box27658_5_gram93_checked : box27658_5_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram89_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram93_run box27658_5_gram93_left_eq box27658_5_gram93_right_eq box27658_5_gram94_checked box27658_5_gram95_checked

def box27658_5_gram89 : Tree 12 := .split 2 0x43505471 0 7 (106649621898197) box27658_5_gram90 box27658_5_gram93
private theorem box27658_5_gram89_checked : box27658_5_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram83_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram89_run box27658_5_gram89_left_eq box27658_5_gram89_right_eq box27658_5_gram90_checked box27658_5_gram93_checked

def box27658_5_gram83 : Tree 12 := .split 4 0xb384435080715071 1 7 (-92967601078091) box27658_5_gram84 box27658_5_gram89
private theorem box27658_5_gram83_checked : box27658_5_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram83_run box27658_5_gram83_left_eq box27658_5_gram83_right_eq box27658_5_gram84_checked box27658_5_gram89_checked

def box27658_5_gram71 : Tree 12 := .split 5 0x97539540807150717310 0 7 (100805217387496) box27658_5_gram72 box27658_5_gram83
theorem box27658_5_gram71_checked : box27658_5_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram71_run box27658_5_gram71_left_eq box27658_5_gram71_right_eq box27658_5_gram72_checked box27658_5_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
