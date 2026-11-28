module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram120_right.bind (run row27679Orientation.signs 4 0xb193918398439143))).map Grid.toRows)
private def box27679_11_gram268_run0 : Option (Grid 12) := box27679_11_gram268_run0Rows.map Grid.ofRows
private theorem box27679_11_gram268_run0_eq : (box27679_11_gram120_right.bind (run row27679Orientation.signs 4 0xb193918398439143)) = box27679_11_gram268_run0 := by decide +kernel

private theorem box27679_11_gram268_run : box27679_11_gram120_right.bind (run row27679Orientation.signs 4 0xb193918398439143) = box27679_11_gram268_run0 :=
  box27679_11_gram268_run0_eq

private def box27679_11_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram268_run0 0 0 1 7 (-61815291021351) false).map Grid.toRows)
private def box27679_11_gram268_left : Option (Grid 12) := box27679_11_gram268_leftRows.map Grid.ofRows
private theorem box27679_11_gram268_left_eq : splitChild? row27679Orientation.signs box27679_11_gram268_run0 0 0 1 7 (-61815291021351) false = box27679_11_gram268_left := by decide +kernel

private def box27679_11_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram268_run0 0 0 1 7 (-61815291021351) true).map Grid.toRows)
private def box27679_11_gram268_right : Option (Grid 12) := box27679_11_gram268_rightRows.map Grid.ofRows
private theorem box27679_11_gram268_right_eq : splitChild? row27679Orientation.signs box27679_11_gram268_run0 0 0 1 7 (-61815291021351) true = box27679_11_gram268_right := by decide +kernel

private theorem box27679_11_gram269_run : box27679_11_gram268_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram268_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram268_left

private def box27679_11_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram268_left 0 0 3 4 (184140413623877) false).map Grid.toRows)
private def box27679_11_gram269_left : Option (Grid 12) := box27679_11_gram269_leftRows.map Grid.ofRows
private theorem box27679_11_gram269_left_eq : splitChild? row27679Orientation.signs box27679_11_gram268_left 0 0 3 4 (184140413623877) false = box27679_11_gram269_left := by decide +kernel

private def box27679_11_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram268_left 0 0 3 4 (184140413623877) true).map Grid.toRows)
private def box27679_11_gram269_right : Option (Grid 12) := box27679_11_gram269_rightRows.map Grid.ofRows
private theorem box27679_11_gram269_right_eq : splitChild? row27679Orientation.signs box27679_11_gram268_left 0 0 3 4 (184140413623877) true = box27679_11_gram269_right := by decide +kernel

private theorem box27679_11_gram270_run : box27679_11_gram269_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram269_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram269_left

private def box27679_11_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram269_left 0 0 1 7 (-79974951329477) false).map Grid.toRows)
private def box27679_11_gram270_left : Option (Grid 12) := box27679_11_gram270_leftRows.map Grid.ofRows
private theorem box27679_11_gram270_left_eq : splitChild? row27679Orientation.signs box27679_11_gram269_left 0 0 1 7 (-79974951329477) false = box27679_11_gram270_left := by decide +kernel

private def box27679_11_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram269_left 0 0 1 7 (-79974951329477) true).map Grid.toRows)
private def box27679_11_gram270_right : Option (Grid 12) := box27679_11_gram270_rightRows.map Grid.ofRows
private theorem box27679_11_gram270_right_eq : splitChild? row27679Orientation.signs box27679_11_gram269_left 0 0 1 7 (-79974951329477) true = box27679_11_gram270_right := by decide +kernel

private theorem box27679_11_gram271_run : box27679_11_gram270_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram270_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram270_left

private def box27679_11_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram270_left 0 0 3 4 (174932534818156) false).map Grid.toRows)
private def box27679_11_gram271_left : Option (Grid 12) := box27679_11_gram271_leftRows.map Grid.ofRows
private theorem box27679_11_gram271_left_eq : splitChild? row27679Orientation.signs box27679_11_gram270_left 0 0 3 4 (174932534818156) false = box27679_11_gram271_left := by decide +kernel

private def box27679_11_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram270_left 0 0 3 4 (174932534818156) true).map Grid.toRows)
private def box27679_11_gram271_right : Option (Grid 12) := box27679_11_gram271_rightRows.map Grid.ofRows
private theorem box27679_11_gram271_right_eq : splitChild? row27679Orientation.signs box27679_11_gram270_left 0 0 3 4 (174932534818156) true = box27679_11_gram271_right := by decide +kernel

private def box27679_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram271_left.bind (run row27679Orientation.signs 7 0x9831819398439143904380434031))).map Grid.toRows)
private def box27679_11_gram272_run0 : Option (Grid 12) := box27679_11_gram272_run0Rows.map Grid.ofRows
private theorem box27679_11_gram272_run0_eq : (box27679_11_gram271_left.bind (run row27679Orientation.signs 7 0x9831819398439143904380434031)) = box27679_11_gram272_run0 := by decide +kernel

private theorem box27679_11_gram272_run : box27679_11_gram271_left.bind (run row27679Orientation.signs 7 0x9831819398439143904380434031) = box27679_11_gram272_run0 :=
  box27679_11_gram272_run0_eq

private def box27679_11_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram272_run0 0 0 1 7 (-89054781483540) false).map Grid.toRows)
private def box27679_11_gram272_left : Option (Grid 12) := box27679_11_gram272_leftRows.map Grid.ofRows
private theorem box27679_11_gram272_left_eq : splitChild? row27679Orientation.signs box27679_11_gram272_run0 0 0 1 7 (-89054781483540) false = box27679_11_gram272_left := by decide +kernel

private def box27679_11_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram272_run0 0 0 1 7 (-89054781483540) true).map Grid.toRows)
private def box27679_11_gram272_right : Option (Grid 12) := box27679_11_gram272_rightRows.map Grid.ofRows
private theorem box27679_11_gram272_right_eq : splitChild? row27679Orientation.signs box27679_11_gram272_run0 0 0 1 7 (-89054781483540) true = box27679_11_gram272_right := by decide +kernel

private def box27679_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram272_left.bind (run row27679Orientation.signs 32 0x75bab781b57175bab184b781b571b49075bab184b084b571b49075bab184b084b781b571b490b184b084b490b08475637632b781b490b1903270b08475a37031b490a397a387b184b0848473974173419731))).map Grid.toRows)
private def box27679_11_gram273_run0 : Option (Grid 12) := box27679_11_gram273_run0Rows.map Grid.ofRows
private theorem box27679_11_gram273_run0_eq : (box27679_11_gram272_left.bind (run row27679Orientation.signs 32 0x75bab781b57175bab184b781b571b49075bab184b084b571b49075bab184b084b781b571b490b184b084b490b08475637632b781b490b1903270b08475a37031b490a397a387b184b0848473974173419731)) = box27679_11_gram273_run0 := by decide +kernel

private def box27679_11_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram273_run0.bind (run row27679Orientation.signs 9 0x75bab781b57175bab184b781b571b49075ba))).map Grid.toRows)
private def box27679_11_gram273_run32 : Option (Grid 12) := box27679_11_gram273_run32Rows.map Grid.ofRows
private theorem box27679_11_gram273_run32_eq : (box27679_11_gram273_run0.bind (run row27679Orientation.signs 9 0x75bab781b57175bab184b781b571b49075ba)) = box27679_11_gram273_run32 := by decide +kernel

private theorem box27679_11_gram273_run : box27679_11_gram272_left.bind (run row27679Orientation.signs 41 0x75bab781b57175bab184b781b571b49075bab184b084b571b49075bab184b084b781b571b490b184b084b490b08475637632b781b490b1903270b08475a37031b490a397a387b184b0848473974173419731) = box27679_11_gram273_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x75bab781b57175bab184b781b571b49075bab184b084b571b49075bab184b084b781b571b490b184b084b490b08475637632b781b490b1903270b08475a37031b490a397a387b184b0848473974173419731 box27679_11_gram273_run0_eq (box27679_11_gram273_run32_eq)

private def box27679_11_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram273_run32 0 0 3 4 (170328595415296) false).map Grid.toRows)
private def box27679_11_gram273_left : Option (Grid 12) := box27679_11_gram273_leftRows.map Grid.ofRows
private theorem box27679_11_gram273_left_eq : splitChild? row27679Orientation.signs box27679_11_gram273_run32 0 0 3 4 (170328595415296) false = box27679_11_gram273_left := by decide +kernel

private def box27679_11_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram273_run32 0 0 3 4 (170328595415296) true).map Grid.toRows)
private def box27679_11_gram273_right : Option (Grid 12) := box27679_11_gram273_rightRows.map Grid.ofRows
private theorem box27679_11_gram273_right_eq : splitChild? row27679Orientation.signs box27679_11_gram273_run32 0 0 3 4 (170328595415296) true = box27679_11_gram273_right := by decide +kernel

private def box27679_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram273_left.bind (run row27679Orientation.signs 32 0x71baa17575325371b790b19075bab5a75296b08452737532b57195715371b790b490b19075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b490b190327075bab184b084819384739843914390438043b57170414031))).map Grid.toRows)
private def box27679_11_gram274_run0 : Option (Grid 12) := box27679_11_gram274_run0Rows.map Grid.ofRows
private theorem box27679_11_gram274_run0_eq : (box27679_11_gram273_left.bind (run row27679Orientation.signs 32 0x71baa17575325371b790b19075bab5a75296b08452737532b57195715371b790b490b19075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b490b190327075bab184b084819384739843914390438043b57170414031)) = box27679_11_gram274_run0 := by decide +kernel

private def box27679_11_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram274_run0.bind (run row27679Orientation.signs 19 0x71baa17575325371b790b19075bab5a75296b08452737532b57195715371b790b490b19075ba))).map Grid.toRows)
private def box27679_11_gram274_run32 : Option (Grid 12) := box27679_11_gram274_run32Rows.map Grid.ofRows
private theorem box27679_11_gram274_run32_eq : (box27679_11_gram274_run0.bind (run row27679Orientation.signs 19 0x71baa17575325371b790b19075bab5a75296b08452737532b57195715371b790b490b19075ba)) = box27679_11_gram274_run32 := by decide +kernel

private theorem box27679_11_gram274_run : box27679_11_gram273_left.bind (run row27679Orientation.signs 51 0x71baa17575325371b790b19075bab5a75296b08452737532b57195715371b790b490b19075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b490b190327075bab184b084819384739843914390438043b57170414031) = box27679_11_gram274_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x71baa17575325371b790b19075bab5a75296b08452737532b57195715371b790b490b19075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b490b190327075bab184b084819384739843914390438043b57170414031 box27679_11_gram274_run0_eq (box27679_11_gram274_run32_eq)

def box27679_11_gram274 : Tree 12 := .close 51 0x71baa17575325371b790b19075bab5a75296b08452737532b57195715371b790b490b19075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b490b190327075bab184b084819384739843914390438043b57170414031
private theorem box27679_11_gram274_checked : box27679_11_gram274.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram273_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram274_run (by decide +kernel)

private def box27679_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram273_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_11_gram275_run0 : Option (Grid 12) := box27679_11_gram275_run0Rows.map Grid.ofRows
private theorem box27679_11_gram275_run0_eq : (box27679_11_gram273_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_11_gram275_run0 := by decide +kernel

private theorem box27679_11_gram275_run : box27679_11_gram273_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_11_gram275_run0 :=
  box27679_11_gram275_run0_eq

def box27679_11_gram275 : Tree 12 := .close 1 0x7043
private theorem box27679_11_gram275_checked : box27679_11_gram275.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram273_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram275_run (by decide +kernel)

def box27679_11_gram273 : Tree 12 := .split 41 0x75bab781b57175bab184b781b571b49075bab184b084b571b49075bab184b084b781b571b490b184b084b490b08475637632b781b490b1903270b08475a37031b490a397a387b184b0848473974173419731 3 4 (170328595415296) box27679_11_gram274 box27679_11_gram275
private theorem box27679_11_gram273_checked : box27679_11_gram273.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram272_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram273_run box27679_11_gram273_left_eq box27679_11_gram273_right_eq box27679_11_gram274_checked box27679_11_gram275_checked

private def box27679_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram272_right.bind (run row27679Orientation.signs 32 0x75baa165a673a371a165a673b781b571a371b490b19075baa165b084a673b781b571a371b490b190a187a165b084a673617375637632b781b1903270a1737031b490a1b8a897a397a387b184b0848473974173419731))).map Grid.toRows)
private def box27679_11_gram276_run0 : Option (Grid 12) := box27679_11_gram276_run0Rows.map Grid.ofRows
private theorem box27679_11_gram276_run0_eq : (box27679_11_gram272_right.bind (run row27679Orientation.signs 32 0x75baa165a673a371a165a673b781b571a371b490b19075baa165b084a673b781b571a371b490b190a187a165b084a673617375637632b781b1903270a1737031b490a1b8a897a397a387b184b0848473974173419731)) = box27679_11_gram276_run0 := by decide +kernel

private def box27679_11_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram276_run0.bind (run row27679Orientation.signs 11 0x75baa165a673a371a165a673b781b571a371b490b190))).map Grid.toRows)
private def box27679_11_gram276_run32 : Option (Grid 12) := box27679_11_gram276_run32Rows.map Grid.ofRows
private theorem box27679_11_gram276_run32_eq : (box27679_11_gram276_run0.bind (run row27679Orientation.signs 11 0x75baa165a673a371a165a673b781b571a371b490b190)) = box27679_11_gram276_run32 := by decide +kernel

private theorem box27679_11_gram276_run : box27679_11_gram272_right.bind (run row27679Orientation.signs 43 0x75baa165a673a371a165a673b781b571a371b490b19075baa165b084a673b781b571a371b490b190a187a165b084a673617375637632b781b1903270a1737031b490a1b8a897a397a387b184b0848473974173419731) = box27679_11_gram276_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x75baa165a673a371a165a673b781b571a371b490b19075baa165b084a673b781b571a371b490b190a187a165b084a673617375637632b781b1903270a1737031b490a1b8a897a397a387b184b0848473974173419731 box27679_11_gram276_run0_eq (box27679_11_gram276_run32_eq)

private def box27679_11_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram276_run32 0 0 3 4 (170328595415296) false).map Grid.toRows)
private def box27679_11_gram276_left : Option (Grid 12) := box27679_11_gram276_leftRows.map Grid.ofRows
private theorem box27679_11_gram276_left_eq : splitChild? row27679Orientation.signs box27679_11_gram276_run32 0 0 3 4 (170328595415296) false = box27679_11_gram276_left := by decide +kernel

private def box27679_11_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram276_run32 0 0 3 4 (170328595415296) true).map Grid.toRows)
private def box27679_11_gram276_right : Option (Grid 12) := box27679_11_gram276_rightRows.map Grid.ofRows
private theorem box27679_11_gram276_right_eq : splitChild? row27679Orientation.signs box27679_11_gram276_run32 0 0 3 4 (170328595415296) true = box27679_11_gram276_right := by decide +kernel

private def box27679_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram276_left.bind (run row27679Orientation.signs 32 0x509695765073607270627691957153719761504175ba60b9b6a561a5b084a6737532b781b5715471a371b490b19075baa3b8a18775965296a165b084a6735273b781a871b5719571a3715371b490b190927075baa8976197a165b084a6737632b781b571a37197419831b490b190327075ba6197a165b184b0848193a67384739843914390438043b571a37170414031))).map Grid.toRows)
private def box27679_11_gram277_run0 : Option (Grid 12) := box27679_11_gram277_run0Rows.map Grid.ofRows
private theorem box27679_11_gram277_run0_eq : (box27679_11_gram276_left.bind (run row27679Orientation.signs 32 0x509695765073607270627691957153719761504175ba60b9b6a561a5b084a6737532b781b5715471a371b490b19075baa3b8a18775965296a165b084a6735273b781a871b5719571a3715371b490b190927075baa8976197a165b084a6737632b781b571a37197419831b490b190327075ba6197a165b184b0848193a67384739843914390438043b571a37170414031)) = box27679_11_gram277_run0 := by decide +kernel

private def box27679_11_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram277_run0.bind (run row27679Orientation.signs 32 0x509695765073607270627691957153719761504175ba60b9b6a561a5b084a6737532b781b5715471a371b490b19075baa3b8a18775965296a165b084a6735273b781a871b5719571a3715371b490b190))).map Grid.toRows)
private def box27679_11_gram277_run32 : Option (Grid 12) := box27679_11_gram277_run32Rows.map Grid.ofRows
private theorem box27679_11_gram277_run32_eq : (box27679_11_gram277_run0.bind (run row27679Orientation.signs 32 0x509695765073607270627691957153719761504175ba60b9b6a561a5b084a6737532b781b5715471a371b490b19075baa3b8a18775965296a165b084a6735273b781a871b5719571a3715371b490b190)) = box27679_11_gram277_run32 := by decide +kernel

private def box27679_11_gram277_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram277_run32.bind (run row27679Orientation.signs 8 0x50969576507360727062769195715371))).map Grid.toRows)
private def box27679_11_gram277_run64 : Option (Grid 12) := box27679_11_gram277_run64Rows.map Grid.ofRows
private theorem box27679_11_gram277_run64_eq : (box27679_11_gram277_run32.bind (run row27679Orientation.signs 8 0x50969576507360727062769195715371)) = box27679_11_gram277_run64 := by decide +kernel

private theorem box27679_11_gram277_run : box27679_11_gram276_left.bind (run row27679Orientation.signs 72 0x509695765073607270627691957153719761504175ba60b9b6a561a5b084a6737532b781b5715471a371b490b19075baa3b8a18775965296a165b084a6735273b781a871b5719571a3715371b490b190927075baa8976197a165b084a6737632b781b571a37197419831b490b190327075ba6197a165b184b0848193a67384739843914390438043b571a37170414031) = box27679_11_gram277_run64 :=
  run_from_eq row27679Orientation.signs 32 40 0x509695765073607270627691957153719761504175ba60b9b6a561a5b084a6737532b781b5715471a371b490b19075baa3b8a18775965296a165b084a6735273b781a871b5719571a3715371b490b190927075baa8976197a165b084a6737632b781b571a37197419831b490b190327075ba6197a165b184b0848193a67384739843914390438043b571a37170414031 box27679_11_gram277_run0_eq (run_from_eq row27679Orientation.signs 32 8 0x509695765073607270627691957153719761504175ba60b9b6a561a5b084a6737532b781b5715471a371b490b19075baa3b8a18775965296a165b084a6735273b781a871b5719571a3715371b490b190 box27679_11_gram277_run32_eq (box27679_11_gram277_run64_eq))

def box27679_11_gram277 : Tree 12 := .close 72 0x509695765073607270627691957153719761504175ba60b9b6a561a5b084a6737532b781b5715471a371b490b19075baa3b8a18775965296a165b084a6735273b781a871b5719571a3715371b490b190927075baa8976197a165b084a6737632b781b571a37197419831b490b190327075ba6197a165b184b0848193a67384739843914390438043b571a37170414031
private theorem box27679_11_gram277_checked : box27679_11_gram277.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram276_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram277_run (by decide +kernel)

private def box27679_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram276_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_11_gram278_run0 : Option (Grid 12) := box27679_11_gram278_run0Rows.map Grid.ofRows
private theorem box27679_11_gram278_run0_eq : (box27679_11_gram276_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_11_gram278_run0 := by decide +kernel

private theorem box27679_11_gram278_run : box27679_11_gram276_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_11_gram278_run0 :=
  box27679_11_gram278_run0_eq

def box27679_11_gram278 : Tree 12 := .close 1 0x7043
private theorem box27679_11_gram278_checked : box27679_11_gram278.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram276_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram278_run (by decide +kernel)

def box27679_11_gram276 : Tree 12 := .split 43 0x75baa165a673a371a165a673b781b571a371b490b19075baa165b084a673b781b571a371b490b190a187a165b084a673617375637632b781b1903270a1737031b490a1b8a897a397a387b184b0848473974173419731 3 4 (170328595415296) box27679_11_gram277 box27679_11_gram278
private theorem box27679_11_gram276_checked : box27679_11_gram276.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram272_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram276_run box27679_11_gram276_left_eq box27679_11_gram276_right_eq box27679_11_gram277_checked box27679_11_gram278_checked

def box27679_11_gram272 : Tree 12 := .split 7 0x9831819398439143904380434031 1 7 (-89054781483540) box27679_11_gram273 box27679_11_gram276
private theorem box27679_11_gram272_checked : box27679_11_gram272.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram271_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram272_run box27679_11_gram272_left_eq box27679_11_gram272_right_eq box27679_11_gram273_checked box27679_11_gram276_checked

private def box27679_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram271_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_11_gram279_run0 : Option (Grid 12) := box27679_11_gram279_run0Rows.map Grid.ofRows
private theorem box27679_11_gram279_run0_eq : (box27679_11_gram271_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_11_gram279_run0 := by decide +kernel

private theorem box27679_11_gram279_run : box27679_11_gram271_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_11_gram279_run0 :=
  box27679_11_gram279_run0_eq

def box27679_11_gram279 : Tree 12 := .close 1 0x7043
private theorem box27679_11_gram279_checked : box27679_11_gram279.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram271_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram279_run (by decide +kernel)

def box27679_11_gram271 : Tree 12 := .split 0 0x0 3 4 (174932534818156) box27679_11_gram272 box27679_11_gram279
private theorem box27679_11_gram271_checked : box27679_11_gram271.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram270_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram271_run box27679_11_gram271_left_eq box27679_11_gram271_right_eq box27679_11_gram272_checked box27679_11_gram279_checked

private def box27679_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram270_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_11_gram280_run0 : Option (Grid 12) := box27679_11_gram280_run0Rows.map Grid.ofRows
private theorem box27679_11_gram280_run0_eq : (box27679_11_gram270_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_11_gram280_run0 := by decide +kernel

private theorem box27679_11_gram280_run : box27679_11_gram270_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_11_gram280_run0 :=
  box27679_11_gram280_run0_eq

private def box27679_11_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram280_run0 0 0 3 4 (174932534818156) false).map Grid.toRows)
private def box27679_11_gram280_left : Option (Grid 12) := box27679_11_gram280_leftRows.map Grid.ofRows
private theorem box27679_11_gram280_left_eq : splitChild? row27679Orientation.signs box27679_11_gram280_run0 0 0 3 4 (174932534818156) false = box27679_11_gram280_left := by decide +kernel

private def box27679_11_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram280_run0 0 0 3 4 (174932534818156) true).map Grid.toRows)
private def box27679_11_gram280_right : Option (Grid 12) := box27679_11_gram280_rightRows.map Grid.ofRows
private theorem box27679_11_gram280_right_eq : splitChild? row27679Orientation.signs box27679_11_gram280_run0 0 0 3 4 (174932534818156) true = box27679_11_gram280_right := by decide +kernel

private def box27679_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram280_left.bind (run row27679Orientation.signs 10 0xa8b7b781b184b193819384739843914380434031))).map Grid.toRows)
private def box27679_11_gram281_run0 : Option (Grid 12) := box27679_11_gram281_run0Rows.map Grid.ofRows
private theorem box27679_11_gram281_run0_eq : (box27679_11_gram280_left.bind (run row27679Orientation.signs 10 0xa8b7b781b184b193819384739843914380434031)) = box27679_11_gram281_run0 := by decide +kernel

private theorem box27679_11_gram281_run : box27679_11_gram280_left.bind (run row27679Orientation.signs 10 0xa8b7b781b184b193819384739843914380434031) = box27679_11_gram281_run0 :=
  box27679_11_gram281_run0_eq

private def box27679_11_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram281_run0 0 0 1 7 (-70895121175414) false).map Grid.toRows)
private def box27679_11_gram281_left : Option (Grid 12) := box27679_11_gram281_leftRows.map Grid.ofRows
private theorem box27679_11_gram281_left_eq : splitChild? row27679Orientation.signs box27679_11_gram281_run0 0 0 1 7 (-70895121175414) false = box27679_11_gram281_left := by decide +kernel

private def box27679_11_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram281_run0 0 0 1 7 (-70895121175414) true).map Grid.toRows)
private def box27679_11_gram281_right : Option (Grid 12) := box27679_11_gram281_rightRows.map Grid.ofRows
private theorem box27679_11_gram281_right_eq : splitChild? row27679Orientation.signs box27679_11_gram281_run0 0 0 1 7 (-70895121175414) true = box27679_11_gram281_right := by decide +kernel

private def box27679_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram281_left.bind (run row27679Orientation.signs 27 0x97619731763161a5a673a371a3b8a187a165a67361737632a871a3713270a187a165a6736173763270313270a397a387974173417031))).map Grid.toRows)
private def box27679_11_gram282_run0 : Option (Grid 12) := box27679_11_gram282_run0Rows.map Grid.ofRows
private theorem box27679_11_gram282_run0_eq : (box27679_11_gram281_left.bind (run row27679Orientation.signs 27 0x97619731763161a5a673a371a3b8a187a165a67361737632a871a3713270a187a165a6736173763270313270a397a387974173417031)) = box27679_11_gram282_run0 := by decide +kernel

private theorem box27679_11_gram282_run : box27679_11_gram281_left.bind (run row27679Orientation.signs 27 0x97619731763161a5a673a371a3b8a187a165a67361737632a871a3713270a187a165a6736173763270313270a397a387974173417031) = box27679_11_gram282_run0 :=
  box27679_11_gram282_run0_eq

def box27679_11_gram282 : Tree 12 := .close 27 0x97619731763161a5a673a371a3b8a187a165a67361737632a871a3713270a187a165a6736173763270313270a397a387974173417031
private theorem box27679_11_gram282_checked : box27679_11_gram282.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram281_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram282_run (by decide +kernel)

private def box27679_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram281_right.bind (run row27679Orientation.signs 32 0x2196927661a521a5a1652165a6735273617352637653763275a1a371637153717561a3413270a287a18761a5a16575a3a673827361737632a871a471a3715341703182703270a8b7a397a187b78154719741734197317031))).map Grid.toRows)
private def box27679_11_gram283_run0 : Option (Grid 12) := box27679_11_gram283_run0Rows.map Grid.ofRows
private theorem box27679_11_gram283_run0_eq : (box27679_11_gram281_right.bind (run row27679Orientation.signs 32 0x2196927661a521a5a1652165a6735273617352637653763275a1a371637153717561a3413270a287a18761a5a16575a3a673827361737632a871a471a3715341703182703270a8b7a397a187b78154719741734197317031)) = box27679_11_gram283_run0 := by decide +kernel

private def box27679_11_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram283_run0.bind (run row27679Orientation.signs 12 0x2196927661a521a5a1652165a67352736173526376537632))).map Grid.toRows)
private def box27679_11_gram283_run32 : Option (Grid 12) := box27679_11_gram283_run32Rows.map Grid.ofRows
private theorem box27679_11_gram283_run32_eq : (box27679_11_gram283_run0.bind (run row27679Orientation.signs 12 0x2196927661a521a5a1652165a67352736173526376537632)) = box27679_11_gram283_run32 := by decide +kernel

private theorem box27679_11_gram283_run : box27679_11_gram281_right.bind (run row27679Orientation.signs 44 0x2196927661a521a5a1652165a6735273617352637653763275a1a371637153717561a3413270a287a18761a5a16575a3a673827361737632a871a471a3715341703182703270a8b7a397a187b78154719741734197317031) = box27679_11_gram283_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x2196927661a521a5a1652165a6735273617352637653763275a1a371637153717561a3413270a287a18761a5a16575a3a673827361737632a871a471a3715341703182703270a8b7a397a187b78154719741734197317031 box27679_11_gram283_run0_eq (box27679_11_gram283_run32_eq)

def box27679_11_gram283 : Tree 12 := .close 44 0x2196927661a521a5a1652165a6735273617352637653763275a1a371637153717561a3413270a287a18761a5a16575a3a673827361737632a871a471a3715341703182703270a8b7a397a187b78154719741734197317031
private theorem box27679_11_gram283_checked : box27679_11_gram283.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram281_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram283_run (by decide +kernel)

def box27679_11_gram281 : Tree 12 := .split 10 0xa8b7b781b184b193819384739843914380434031 1 7 (-70895121175414) box27679_11_gram282 box27679_11_gram283
private theorem box27679_11_gram281_checked : box27679_11_gram281.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram280_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram281_run box27679_11_gram281_left_eq box27679_11_gram281_right_eq box27679_11_gram282_checked box27679_11_gram283_checked

private def box27679_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram280_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_11_gram284_run0 : Option (Grid 12) := box27679_11_gram284_run0Rows.map Grid.ofRows
private theorem box27679_11_gram284_run0_eq : (box27679_11_gram280_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_11_gram284_run0 := by decide +kernel

private theorem box27679_11_gram284_run : box27679_11_gram280_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_11_gram284_run0 :=
  box27679_11_gram284_run0_eq

def box27679_11_gram284 : Tree 12 := .close 1 0x7043
private theorem box27679_11_gram284_checked : box27679_11_gram284.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram280_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram284_run (by decide +kernel)

def box27679_11_gram280 : Tree 12 := .split 1 0x7341 3 4 (174932534818156) box27679_11_gram281 box27679_11_gram284
private theorem box27679_11_gram280_checked : box27679_11_gram280.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram270_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram280_run box27679_11_gram280_left_eq box27679_11_gram280_right_eq box27679_11_gram281_checked box27679_11_gram284_checked

def box27679_11_gram270 : Tree 12 := .split 0 0x0 1 7 (-79974951329477) box27679_11_gram271 box27679_11_gram280
private theorem box27679_11_gram270_checked : box27679_11_gram270.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram269_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram270_run box27679_11_gram270_left_eq box27679_11_gram270_right_eq box27679_11_gram271_checked box27679_11_gram280_checked

private def box27679_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram269_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_11_gram285_run0 : Option (Grid 12) := box27679_11_gram285_run0Rows.map Grid.ofRows
private theorem box27679_11_gram285_run0_eq : (box27679_11_gram269_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_11_gram285_run0 := by decide +kernel

private theorem box27679_11_gram285_run : box27679_11_gram269_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_11_gram285_run0 :=
  box27679_11_gram285_run0_eq

def box27679_11_gram285 : Tree 12 := .close 1 0x7043
private theorem box27679_11_gram285_checked : box27679_11_gram285.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram269_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram285_run (by decide +kernel)

def box27679_11_gram269 : Tree 12 := .split 0 0x0 3 4 (184140413623877) box27679_11_gram270 box27679_11_gram285
private theorem box27679_11_gram269_checked : box27679_11_gram269.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram268_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram269_run box27679_11_gram269_left_eq box27679_11_gram269_right_eq box27679_11_gram270_checked box27679_11_gram285_checked

private def box27679_11_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram268_right.bind (run row27679Orientation.signs 17 0x213032707032327070323270a8b7b7817031b18481938473984391434371b7417341))).map Grid.toRows)
private def box27679_11_gram286_run0 : Option (Grid 12) := box27679_11_gram286_run0Rows.map Grid.ofRows
private theorem box27679_11_gram286_run0_eq : (box27679_11_gram268_right.bind (run row27679Orientation.signs 17 0x213032707032327070323270a8b7b7817031b18481938473984391434371b7417341)) = box27679_11_gram286_run0 := by decide +kernel

private theorem box27679_11_gram286_run : box27679_11_gram268_right.bind (run row27679Orientation.signs 17 0x213032707032327070323270a8b7b7817031b18481938473984391434371b7417341) = box27679_11_gram286_run0 :=
  box27679_11_gram286_run0_eq

private def box27679_11_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram286_run0 0 0 1 7 (-43655630713225) false).map Grid.toRows)
private def box27679_11_gram286_left : Option (Grid 12) := box27679_11_gram286_leftRows.map Grid.ofRows
private theorem box27679_11_gram286_left_eq : splitChild? row27679Orientation.signs box27679_11_gram286_run0 0 0 1 7 (-43655630713225) false = box27679_11_gram286_left := by decide +kernel

private def box27679_11_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram286_run0 0 0 1 7 (-43655630713225) true).map Grid.toRows)
private def box27679_11_gram286_right : Option (Grid 12) := box27679_11_gram286_rightRows.map Grid.ofRows
private theorem box27679_11_gram286_right_eq : splitChild? row27679Orientation.signs box27679_11_gram286_run0 0 0 1 7 (-43655630713225) true = box27679_11_gram286_right := by decide +kernel

private def box27679_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram286_left.bind (run row27679Orientation.signs 32 0xa671a65161a5a165a67361737632a3716371a341321061a5a165a673617321737632a47121303210a397a17575a32173a371974121303210a397a187217397439143437197417341))).map Grid.toRows)
private def box27679_11_gram287_run0 : Option (Grid 12) := box27679_11_gram287_run0Rows.map Grid.ofRows
private theorem box27679_11_gram287_run0_eq : (box27679_11_gram286_left.bind (run row27679Orientation.signs 32 0xa671a65161a5a165a67361737632a3716371a341321061a5a165a673617321737632a47121303210a397a17575a32173a371974121303210a397a187217397439143437197417341)) = box27679_11_gram287_run0 := by decide +kernel

private def box27679_11_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram287_run0.bind (run row27679Orientation.signs 4 0xa671a65161a5a165))).map Grid.toRows)
private def box27679_11_gram287_run32 : Option (Grid 12) := box27679_11_gram287_run32Rows.map Grid.ofRows
private theorem box27679_11_gram287_run32_eq : (box27679_11_gram287_run0.bind (run row27679Orientation.signs 4 0xa671a65161a5a165)) = box27679_11_gram287_run32 := by decide +kernel

private theorem box27679_11_gram287_run : box27679_11_gram286_left.bind (run row27679Orientation.signs 36 0xa671a65161a5a165a67361737632a3716371a341321061a5a165a673617321737632a47121303210a397a17575a32173a371974121303210a397a187217397439143437197417341) = box27679_11_gram287_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0xa671a65161a5a165a67361737632a3716371a341321061a5a165a673617321737632a47121303210a397a17575a32173a371974121303210a397a187217397439143437197417341 box27679_11_gram287_run0_eq (box27679_11_gram287_run32_eq)

def box27679_11_gram287 : Tree 12 := .close 36 0xa671a65161a5a165a67361737632a3716371a341321061a5a165a673617321737632a47121303210a397a17575a32173a371974121303210a397a187217397439143437197417341
private theorem box27679_11_gram287_checked : box27679_11_gram287.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram286_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram287_run (by decide +kernel)

private def box27679_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram286_right.bind (run row27679Orientation.signs 2 0x80438471))).map Grid.toRows)
private def box27679_11_gram288_run0 : Option (Grid 12) := box27679_11_gram288_run0Rows.map Grid.ofRows
private theorem box27679_11_gram288_run0_eq : (box27679_11_gram286_right.bind (run row27679Orientation.signs 2 0x80438471)) = box27679_11_gram288_run0 := by decide +kernel

private theorem box27679_11_gram288_run : box27679_11_gram286_right.bind (run row27679Orientation.signs 2 0x80438471) = box27679_11_gram288_run0 :=
  box27679_11_gram288_run0_eq

def box27679_11_gram288 : Tree 12 := .close 2 0x80438471
private theorem box27679_11_gram288_checked : box27679_11_gram288.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram286_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram288_run (by decide +kernel)

def box27679_11_gram286 : Tree 12 := .split 17 0x213032707032327070323270a8b7b7817031b18481938473984391434371b7417341 1 7 (-43655630713225) box27679_11_gram287 box27679_11_gram288
private theorem box27679_11_gram286_checked : box27679_11_gram286.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram268_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram286_run box27679_11_gram286_left_eq box27679_11_gram286_right_eq box27679_11_gram287_checked box27679_11_gram288_checked

def box27679_11_gram268 : Tree 12 := .split 4 0xb193918398439143 1 7 (-61815291021351) box27679_11_gram269 box27679_11_gram286
theorem box27679_11_gram268_checked : box27679_11_gram268.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram268_run box27679_11_gram268_left_eq box27679_11_gram268_right_eq box27679_11_gram269_checked box27679_11_gram286_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
