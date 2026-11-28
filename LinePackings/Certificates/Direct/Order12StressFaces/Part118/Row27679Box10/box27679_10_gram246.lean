module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram118_right.bind (run row27679Orientation.signs 5 0xb384b193918398439143))).map Grid.toRows)
private def box27679_10_gram246_run0 : Option (Grid 12) := box27679_10_gram246_run0Rows.map Grid.ofRows
private theorem box27679_10_gram246_run0_eq : (box27679_10_gram118_right.bind (run row27679Orientation.signs 5 0xb384b193918398439143)) = box27679_10_gram246_run0 := by decide +kernel

private theorem box27679_10_gram246_run : box27679_10_gram118_right.bind (run row27679Orientation.signs 5 0xb384b193918398439143) = box27679_10_gram246_run0 :=
  box27679_10_gram246_run0_eq

private def box27679_10_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram246_run0 0 0 1 7 (-61520626331366) false).map Grid.toRows)
private def box27679_10_gram246_left : Option (Grid 12) := box27679_10_gram246_leftRows.map Grid.ofRows
private theorem box27679_10_gram246_left_eq : splitChild? row27679Orientation.signs box27679_10_gram246_run0 0 0 1 7 (-61520626331366) false = box27679_10_gram246_left := by decide +kernel

private def box27679_10_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram246_run0 0 0 1 7 (-61520626331366) true).map Grid.toRows)
private def box27679_10_gram246_right : Option (Grid 12) := box27679_10_gram246_rightRows.map Grid.ofRows
private theorem box27679_10_gram246_right_eq : splitChild? row27679Orientation.signs box27679_10_gram246_run0 0 0 1 7 (-61520626331366) true = box27679_10_gram246_right := by decide +kernel

private theorem box27679_10_gram247_run : box27679_10_gram246_left.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram246_left :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram246_left

private def box27679_10_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram246_left 0 0 3 4 (185331807884194) false).map Grid.toRows)
private def box27679_10_gram247_left : Option (Grid 12) := box27679_10_gram247_leftRows.map Grid.ofRows
private theorem box27679_10_gram247_left_eq : splitChild? row27679Orientation.signs box27679_10_gram246_left 0 0 3 4 (185331807884194) false = box27679_10_gram247_left := by decide +kernel

private def box27679_10_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram246_left 0 0 3 4 (185331807884194) true).map Grid.toRows)
private def box27679_10_gram247_right : Option (Grid 12) := box27679_10_gram247_rightRows.map Grid.ofRows
private theorem box27679_10_gram247_right_eq : splitChild? row27679Orientation.signs box27679_10_gram246_left 0 0 3 4 (185331807884194) true = box27679_10_gram247_right := by decide +kernel

private theorem box27679_10_gram248_run : box27679_10_gram247_left.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram247_left :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram247_left

private def box27679_10_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram247_left 0 0 1 7 (-80078080064924) false).map Grid.toRows)
private def box27679_10_gram248_left : Option (Grid 12) := box27679_10_gram248_leftRows.map Grid.ofRows
private theorem box27679_10_gram248_left_eq : splitChild? row27679Orientation.signs box27679_10_gram247_left 0 0 1 7 (-80078080064924) false = box27679_10_gram248_left := by decide +kernel

private def box27679_10_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram247_left 0 0 1 7 (-80078080064924) true).map Grid.toRows)
private def box27679_10_gram248_right : Option (Grid 12) := box27679_10_gram248_rightRows.map Grid.ofRows
private theorem box27679_10_gram248_right_eq : splitChild? row27679Orientation.signs box27679_10_gram247_left 0 0 1 7 (-80078080064924) true = box27679_10_gram248_right := by decide +kernel

private def box27679_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram248_left.bind (run row27679Orientation.signs 2 0xa3877341))).map Grid.toRows)
private def box27679_10_gram249_run0 : Option (Grid 12) := box27679_10_gram249_run0Rows.map Grid.ofRows
private theorem box27679_10_gram249_run0_eq : (box27679_10_gram248_left.bind (run row27679Orientation.signs 2 0xa3877341)) = box27679_10_gram249_run0 := by decide +kernel

private theorem box27679_10_gram249_run : box27679_10_gram248_left.bind (run row27679Orientation.signs 2 0xa3877341) = box27679_10_gram249_run0 :=
  box27679_10_gram249_run0_eq

private def box27679_10_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram249_run0 0 0 3 4 (175775554591685) false).map Grid.toRows)
private def box27679_10_gram249_left : Option (Grid 12) := box27679_10_gram249_leftRows.map Grid.ofRows
private theorem box27679_10_gram249_left_eq : splitChild? row27679Orientation.signs box27679_10_gram249_run0 0 0 3 4 (175775554591685) false = box27679_10_gram249_left := by decide +kernel

private def box27679_10_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram249_run0 0 0 3 4 (175775554591685) true).map Grid.toRows)
private def box27679_10_gram249_right : Option (Grid 12) := box27679_10_gram249_rightRows.map Grid.ofRows
private theorem box27679_10_gram249_right_eq : splitChild? row27679Orientation.signs box27679_10_gram249_run0 0 0 3 4 (175775554591685) true = box27679_10_gram249_right := by decide +kernel

private def box27679_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram249_left.bind (run row27679Orientation.signs 10 0xb084984091408193847398439143904380434031))).map Grid.toRows)
private def box27679_10_gram250_run0 : Option (Grid 12) := box27679_10_gram250_run0Rows.map Grid.ofRows
private theorem box27679_10_gram250_run0_eq : (box27679_10_gram249_left.bind (run row27679Orientation.signs 10 0xb084984091408193847398439143904380434031)) = box27679_10_gram250_run0 := by decide +kernel

private theorem box27679_10_gram250_run : box27679_10_gram249_left.bind (run row27679Orientation.signs 10 0xb084984091408193847398439143904380434031) = box27679_10_gram250_run0 :=
  box27679_10_gram250_run0_eq

private def box27679_10_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram250_run0 0 0 1 7 (-89356806931703) false).map Grid.toRows)
private def box27679_10_gram250_left : Option (Grid 12) := box27679_10_gram250_leftRows.map Grid.ofRows
private theorem box27679_10_gram250_left_eq : splitChild? row27679Orientation.signs box27679_10_gram250_run0 0 0 1 7 (-89356806931703) false = box27679_10_gram250_left := by decide +kernel

private def box27679_10_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram250_run0 0 0 1 7 (-89356806931703) true).map Grid.toRows)
private def box27679_10_gram250_right : Option (Grid 12) := box27679_10_gram250_rightRows.map Grid.ofRows
private theorem box27679_10_gram250_right_eq : splitChild? row27679Orientation.signs box27679_10_gram250_run0 0 0 1 7 (-89356806931703) true = box27679_10_gram250_right := by decide +kernel

private def box27679_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram250_left.bind (run row27679Orientation.signs 21 0xb49075bab571b19075bab571b08475637632b781b490b1903270b184b0847031b490b08484737341b490))).map Grid.toRows)
private def box27679_10_gram251_run0 : Option (Grid 12) := box27679_10_gram251_run0Rows.map Grid.ofRows
private theorem box27679_10_gram251_run0_eq : (box27679_10_gram250_left.bind (run row27679Orientation.signs 21 0xb49075bab571b19075bab571b08475637632b781b490b1903270b184b0847031b490b08484737341b490)) = box27679_10_gram251_run0 := by decide +kernel

private theorem box27679_10_gram251_run : box27679_10_gram250_left.bind (run row27679Orientation.signs 21 0xb49075bab571b19075bab571b08475637632b781b490b1903270b184b0847031b490b08484737341b490) = box27679_10_gram251_run0 :=
  box27679_10_gram251_run0_eq

private def box27679_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram251_run0 0 0 3 4 (170997427945430) false).map Grid.toRows)
private def box27679_10_gram251_left : Option (Grid 12) := box27679_10_gram251_leftRows.map Grid.ofRows
private theorem box27679_10_gram251_left_eq : splitChild? row27679Orientation.signs box27679_10_gram251_run0 0 0 3 4 (170997427945430) false = box27679_10_gram251_left := by decide +kernel

private def box27679_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram251_run0 0 0 3 4 (170997427945430) true).map Grid.toRows)
private def box27679_10_gram251_right : Option (Grid 12) := box27679_10_gram251_rightRows.map Grid.ofRows
private theorem box27679_10_gram251_right_eq : splitChild? row27679Orientation.signs box27679_10_gram251_run0 0 0 3 4 (170997427945430) true = box27679_10_gram251_right := by decide +kernel

private def box27679_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram251_left.bind (run row27679Orientation.signs 32 0x71baa17575325371b79075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031))).map Grid.toRows)
private def box27679_10_gram252_run0 : Option (Grid 12) := box27679_10_gram252_run0Rows.map Grid.ofRows
private theorem box27679_10_gram252_run0_eq : (box27679_10_gram251_left.bind (run row27679Orientation.signs 32 0x71baa17575325371b79075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031)) = box27679_10_gram252_run0 := by decide +kernel

private def box27679_10_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram252_run0.bind (run row27679Orientation.signs 8 0x71baa17575325371b79075ba75965296))).map Grid.toRows)
private def box27679_10_gram252_run32 : Option (Grid 12) := box27679_10_gram252_run32Rows.map Grid.ofRows
private theorem box27679_10_gram252_run32_eq : (box27679_10_gram252_run0.bind (run row27679Orientation.signs 8 0x71baa17575325371b79075ba75965296)) = box27679_10_gram252_run32 := by decide +kernel

private theorem box27679_10_gram252_run : box27679_10_gram251_left.bind (run row27679Orientation.signs 40 0x71baa17575325371b79075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031) = box27679_10_gram252_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x71baa17575325371b79075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031 box27679_10_gram252_run0_eq (box27679_10_gram252_run32_eq)

def box27679_10_gram252 : Tree 12 := .close 40 0x71baa17575325371b79075ba75965296b0845273b5719571b790b490b190927075bab08475637632b781b5719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031
private theorem box27679_10_gram252_checked : box27679_10_gram252.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram251_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram252_run (by decide +kernel)

private def box27679_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram251_right.bind (run row27679Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27679_10_gram253_run0 : Option (Grid 12) := box27679_10_gram253_run0Rows.map Grid.ofRows
private theorem box27679_10_gram253_run0_eq : (box27679_10_gram251_right.bind (run row27679Orientation.signs 1 0x4183)) = box27679_10_gram253_run0 := by decide +kernel

private theorem box27679_10_gram253_run : box27679_10_gram251_right.bind (run row27679Orientation.signs 1 0x4183) = box27679_10_gram253_run0 :=
  box27679_10_gram253_run0_eq

def box27679_10_gram253 : Tree 12 := .close 1 0x4183
private theorem box27679_10_gram253_checked : box27679_10_gram253.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram251_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram253_run (by decide +kernel)

def box27679_10_gram251 : Tree 12 := .split 21 0xb49075bab571b19075bab571b08475637632b781b490b1903270b184b0847031b490b08484737341b490 3 4 (170997427945430) box27679_10_gram252 box27679_10_gram253
private theorem box27679_10_gram251_checked : box27679_10_gram251.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram250_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram251_run box27679_10_gram251_left_eq box27679_10_gram251_right_eq box27679_10_gram252_checked box27679_10_gram253_checked

private def box27679_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram250_right.bind (run row27679Orientation.signs 32 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165a67360b9a3b8a187a871a371a890a187a087a165b084a673a073b6716471a371a9b0a890b490b190a165a673a073a371a9b0a08761a5a165b084a873a673a073a371b490a165b084a673a371b490a165b084a673a371a187a165a673617376323270a8b7a173b7817031a1b8a897a397a387b184a9738473974173419731b490))).map Grid.toRows)
private def box27679_10_gram254_run0 : Option (Grid 12) := box27679_10_gram254_run0Rows.map Grid.ofRows
private theorem box27679_10_gram254_run0_eq : (box27679_10_gram250_right.bind (run row27679Orientation.signs 32 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165a67360b9a3b8a187a871a371a890a187a087a165b084a673a073b6716471a371a9b0a890b490b190a165a673a073a371a9b0a08761a5a165b084a873a673a073a371b490a165b084a673a371b490a165b084a673a371a187a165a673617376323270a8b7a173b7817031a1b8a897a397a387b184a9738473974173419731b490)) = box27679_10_gram254_run0 := by decide +kernel

private def box27679_10_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram254_run0.bind (run row27679Orientation.signs 32 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165a67360b9a3b8a187a871a371a890a187a087a165b084a673a073b6716471a371a9b0a890b490b190a165a673a073a371a9b0a08761a5a165b084a873a673a073))).map Grid.toRows)
private def box27679_10_gram254_run32 : Option (Grid 12) := box27679_10_gram254_run32Rows.map Grid.ofRows
private theorem box27679_10_gram254_run32_eq : (box27679_10_gram254_run0.bind (run row27679Orientation.signs 32 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165a67360b9a3b8a187a871a371a890a187a087a165b084a673a073b6716471a371a9b0a890b490b190a165a673a073a371a9b0a08761a5a165b084a873a673a073)) = box27679_10_gram254_run32 := by decide +kernel

private def box27679_10_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram254_run32.bind (run row27679Orientation.signs 17 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165))).map Grid.toRows)
private def box27679_10_gram254_run64 : Option (Grid 12) := box27679_10_gram254_run64Rows.map Grid.ofRows
private theorem box27679_10_gram254_run64_eq : (box27679_10_gram254_run32.bind (run row27679Orientation.signs 17 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165)) = box27679_10_gram254_run64 := by decide +kernel

private theorem box27679_10_gram254_run : box27679_10_gram250_right.bind (run row27679Orientation.signs 81 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165a67360b9a3b8a187a871a371a890a187a087a165b084a673a073b6716471a371a9b0a890b490b190a165a673a073a371a9b0a08761a5a165b084a873a673a073a371b490a165b084a673a371b490a165b084a673a371a187a165a673617376323270a8b7a173b7817031a1b8a897a397a387b184a9738473974173419731b490) = box27679_10_gram254_run64 :=
  run_from_eq row27679Orientation.signs 32 49 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165a67360b9a3b8a187a871a371a890a187a087a165b084a673a073b6716471a371a9b0a890b490b190a165a673a073a371a9b0a08761a5a165b084a873a673a073a371b490a165b084a673a371b490a165b084a673a371a187a165a673617376323270a8b7a173b7817031a1b8a897a397a387b184a9738473974173419731b490 box27679_10_gram254_run0_eq (run_from_eq row27679Orientation.signs 32 17 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165a67360b9a3b8a187a871a371a890a187a087a165b084a673a073b6716471a371a9b0a890b490b190a165a673a073a371a9b0a08761a5a165b084a873a673a073 box27679_10_gram254_run32_eq (box27679_10_gram254_run64_eq))

def box27679_10_gram254 : Tree 12 := .close 81 0x9761764164906190976060b9b09661a5a673607270627691b671a371637161a5a165a67360b9a3b8a187a871a371a890a187a087a165b084a673a073b6716471a371a9b0a890b490b190a165a673a073a371a9b0a08761a5a165b084a873a673a073a371b490a165b084a673a371b490a165b084a673a371a187a165a673617376323270a8b7a173b7817031a1b8a897a397a387b184a9738473974173419731b490
private theorem box27679_10_gram254_checked : box27679_10_gram254.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram250_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram254_run (by decide +kernel)

def box27679_10_gram250 : Tree 12 := .split 10 0xb084984091408193847398439143904380434031 1 7 (-89356806931703) box27679_10_gram251 box27679_10_gram254
private theorem box27679_10_gram250_checked : box27679_10_gram250.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram249_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram250_run box27679_10_gram250_left_eq box27679_10_gram250_right_eq box27679_10_gram251_checked box27679_10_gram254_checked

private def box27679_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram249_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_10_gram255_run0 : Option (Grid 12) := box27679_10_gram255_run0Rows.map Grid.ofRows
private theorem box27679_10_gram255_run0_eq : (box27679_10_gram249_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_10_gram255_run0 := by decide +kernel

private theorem box27679_10_gram255_run : box27679_10_gram249_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_10_gram255_run0 :=
  box27679_10_gram255_run0_eq

def box27679_10_gram255 : Tree 12 := .close 1 0x7043
private theorem box27679_10_gram255_checked : box27679_10_gram255.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram249_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram255_run (by decide +kernel)

def box27679_10_gram249 : Tree 12 := .split 2 0xa3877341 3 4 (175775554591685) box27679_10_gram250 box27679_10_gram255
private theorem box27679_10_gram249_checked : box27679_10_gram249.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram248_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram249_run box27679_10_gram249_left_eq box27679_10_gram249_right_eq box27679_10_gram250_checked box27679_10_gram255_checked

private def box27679_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram248_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_10_gram256_run0 : Option (Grid 12) := box27679_10_gram256_run0Rows.map Grid.ofRows
private theorem box27679_10_gram256_run0_eq : (box27679_10_gram248_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_10_gram256_run0 := by decide +kernel

private theorem box27679_10_gram256_run : box27679_10_gram248_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_10_gram256_run0 :=
  box27679_10_gram256_run0_eq

private def box27679_10_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram256_run0 0 0 3 4 (175775554591685) false).map Grid.toRows)
private def box27679_10_gram256_left : Option (Grid 12) := box27679_10_gram256_leftRows.map Grid.ofRows
private theorem box27679_10_gram256_left_eq : splitChild? row27679Orientation.signs box27679_10_gram256_run0 0 0 3 4 (175775554591685) false = box27679_10_gram256_left := by decide +kernel

private def box27679_10_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram256_run0 0 0 3 4 (175775554591685) true).map Grid.toRows)
private def box27679_10_gram256_right : Option (Grid 12) := box27679_10_gram256_rightRows.map Grid.ofRows
private theorem box27679_10_gram256_right_eq : splitChild? row27679Orientation.signs box27679_10_gram256_run0 0 0 3 4 (175775554591685) true = box27679_10_gram256_right := by decide +kernel

private def box27679_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram256_left.bind (run row27679Orientation.signs 8 0xa8b7b781b184b1938193847398439143))).map Grid.toRows)
private def box27679_10_gram257_run0 : Option (Grid 12) := box27679_10_gram257_run0Rows.map Grid.ofRows
private theorem box27679_10_gram257_run0_eq : (box27679_10_gram256_left.bind (run row27679Orientation.signs 8 0xa8b7b781b184b1938193847398439143)) = box27679_10_gram257_run0 := by decide +kernel

private theorem box27679_10_gram257_run : box27679_10_gram256_left.bind (run row27679Orientation.signs 8 0xa8b7b781b184b1938193847398439143) = box27679_10_gram257_run0 :=
  box27679_10_gram257_run0_eq

private def box27679_10_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram257_run0 0 0 1 7 (-70799353198145) false).map Grid.toRows)
private def box27679_10_gram257_left : Option (Grid 12) := box27679_10_gram257_leftRows.map Grid.ofRows
private theorem box27679_10_gram257_left_eq : splitChild? row27679Orientation.signs box27679_10_gram257_run0 0 0 1 7 (-70799353198145) false = box27679_10_gram257_left := by decide +kernel

private def box27679_10_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram257_run0 0 0 1 7 (-70799353198145) true).map Grid.toRows)
private def box27679_10_gram257_right : Option (Grid 12) := box27679_10_gram257_rightRows.map Grid.ofRows
private theorem box27679_10_gram257_right_eq : splitChild? row27679Orientation.signs box27679_10_gram257_run0 0 0 1 7 (-70799353198145) true = box27679_10_gram257_right := by decide +kernel

private def box27679_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram257_left.bind (run row27679Orientation.signs 24 0x719661a5a673a371a187a165a67361737632a8713270a187a165a6736173763270313270a397a3879741734197317031))).map Grid.toRows)
private def box27679_10_gram258_run0 : Option (Grid 12) := box27679_10_gram258_run0Rows.map Grid.ofRows
private theorem box27679_10_gram258_run0_eq : (box27679_10_gram257_left.bind (run row27679Orientation.signs 24 0x719661a5a673a371a187a165a67361737632a8713270a187a165a6736173763270313270a397a3879741734197317031)) = box27679_10_gram258_run0 := by decide +kernel

private theorem box27679_10_gram258_run : box27679_10_gram257_left.bind (run row27679Orientation.signs 24 0x719661a5a673a371a187a165a67361737632a8713270a187a165a6736173763270313270a397a3879741734197317031) = box27679_10_gram258_run0 :=
  box27679_10_gram258_run0_eq

def box27679_10_gram258 : Tree 12 := .close 24 0x719661a5a673a371a187a165a67361737632a8713270a187a165a6736173763270313270a397a3879741734197317031
private theorem box27679_10_gram258_checked : box27679_10_gram258.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram257_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram258_run (by decide +kernel)

private def box27679_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram257_right.bind (run row27679Orientation.signs 21 0x1063607276a16371a651a18761a5a165a67361737632a3713270a8b7a397a187b7819741734197317031))).map Grid.toRows)
private def box27679_10_gram259_run0 : Option (Grid 12) := box27679_10_gram259_run0Rows.map Grid.ofRows
private theorem box27679_10_gram259_run0_eq : (box27679_10_gram257_right.bind (run row27679Orientation.signs 21 0x1063607276a16371a651a18761a5a165a67361737632a3713270a8b7a397a187b7819741734197317031)) = box27679_10_gram259_run0 := by decide +kernel

private theorem box27679_10_gram259_run : box27679_10_gram257_right.bind (run row27679Orientation.signs 21 0x1063607276a16371a651a18761a5a165a67361737632a3713270a8b7a397a187b7819741734197317031) = box27679_10_gram259_run0 :=
  box27679_10_gram259_run0_eq

def box27679_10_gram259 : Tree 12 := .close 21 0x1063607276a16371a651a18761a5a165a67361737632a3713270a8b7a397a187b7819741734197317031
private theorem box27679_10_gram259_checked : box27679_10_gram259.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram257_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram259_run (by decide +kernel)

def box27679_10_gram257 : Tree 12 := .split 8 0xa8b7b781b184b1938193847398439143 1 7 (-70799353198145) box27679_10_gram258 box27679_10_gram259
private theorem box27679_10_gram257_checked : box27679_10_gram257.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram256_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram257_run box27679_10_gram257_left_eq box27679_10_gram257_right_eq box27679_10_gram258_checked box27679_10_gram259_checked

private def box27679_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram256_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_10_gram260_run0 : Option (Grid 12) := box27679_10_gram260_run0Rows.map Grid.ofRows
private theorem box27679_10_gram260_run0_eq : (box27679_10_gram256_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_10_gram260_run0 := by decide +kernel

private theorem box27679_10_gram260_run : box27679_10_gram256_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_10_gram260_run0 :=
  box27679_10_gram260_run0_eq

def box27679_10_gram260 : Tree 12 := .close 1 0x7043
private theorem box27679_10_gram260_checked : box27679_10_gram260.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram256_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram260_run (by decide +kernel)

def box27679_10_gram256 : Tree 12 := .split 1 0x7341 3 4 (175775554591685) box27679_10_gram257 box27679_10_gram260
private theorem box27679_10_gram256_checked : box27679_10_gram256.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram248_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram256_run box27679_10_gram256_left_eq box27679_10_gram256_right_eq box27679_10_gram257_checked box27679_10_gram260_checked

def box27679_10_gram248 : Tree 12 := .split 0 0x0 1 7 (-80078080064924) box27679_10_gram249 box27679_10_gram256
private theorem box27679_10_gram248_checked : box27679_10_gram248.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram247_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram248_run box27679_10_gram248_left_eq box27679_10_gram248_right_eq box27679_10_gram249_checked box27679_10_gram256_checked

private def box27679_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram247_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_10_gram261_run0 : Option (Grid 12) := box27679_10_gram261_run0Rows.map Grid.ofRows
private theorem box27679_10_gram261_run0_eq : (box27679_10_gram247_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_10_gram261_run0 := by decide +kernel

private theorem box27679_10_gram261_run : box27679_10_gram247_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_10_gram261_run0 :=
  box27679_10_gram261_run0_eq

def box27679_10_gram261 : Tree 12 := .close 1 0x7043
private theorem box27679_10_gram261_checked : box27679_10_gram261.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram247_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram261_run (by decide +kernel)

def box27679_10_gram247 : Tree 12 := .split 0 0x0 3 4 (185331807884194) box27679_10_gram248 box27679_10_gram261
private theorem box27679_10_gram247_checked : box27679_10_gram247.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram246_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram247_run box27679_10_gram247_left_eq box27679_10_gram247_right_eq box27679_10_gram248_checked box27679_10_gram261_checked

private def box27679_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram246_right.bind (run row27679Orientation.signs 18 0x2130327070323270a8b77032b7813270b18484317031b1938193984391434371b7417341))).map Grid.toRows)
private def box27679_10_gram262_run0 : Option (Grid 12) := box27679_10_gram262_run0Rows.map Grid.ofRows
private theorem box27679_10_gram262_run0_eq : (box27679_10_gram246_right.bind (run row27679Orientation.signs 18 0x2130327070323270a8b77032b7813270b18484317031b1938193984391434371b7417341)) = box27679_10_gram262_run0 := by decide +kernel

private theorem box27679_10_gram262_run : box27679_10_gram246_right.bind (run row27679Orientation.signs 18 0x2130327070323270a8b77032b7813270b18484317031b1938193984391434371b7417341) = box27679_10_gram262_run0 :=
  box27679_10_gram262_run0_eq

private def box27679_10_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram262_run0 0 0 1 7 (-42963172597808) false).map Grid.toRows)
private def box27679_10_gram262_left : Option (Grid 12) := box27679_10_gram262_leftRows.map Grid.ofRows
private theorem box27679_10_gram262_left_eq : splitChild? row27679Orientation.signs box27679_10_gram262_run0 0 0 1 7 (-42963172597808) false = box27679_10_gram262_left := by decide +kernel

private def box27679_10_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram262_run0 0 0 1 7 (-42963172597808) true).map Grid.toRows)
private def box27679_10_gram262_right : Option (Grid 12) := box27679_10_gram262_rightRows.map Grid.ofRows
private theorem box27679_10_gram262_right_eq : splitChild? row27679Orientation.signs box27679_10_gram262_run0 0 0 1 7 (-42963172597808) true = box27679_10_gram262_right := by decide +kernel

private def box27679_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram262_left.bind (run row27679Orientation.signs 32 0x1063607276a1a6716371a651a18761a5a165a67361737632a871a3413210a397a17575a32173a471a3719741703121303210a397a1878173217397439143437197417341))).map Grid.toRows)
private def box27679_10_gram263_run0 : Option (Grid 12) := box27679_10_gram263_run0Rows.map Grid.ofRows
private theorem box27679_10_gram263_run0_eq : (box27679_10_gram262_left.bind (run row27679Orientation.signs 32 0x1063607276a1a6716371a651a18761a5a165a67361737632a871a3413210a397a17575a32173a471a3719741703121303210a397a1878173217397439143437197417341)) = box27679_10_gram263_run0 := by decide +kernel

private def box27679_10_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram263_run0.bind (run row27679Orientation.signs 2 0x10636072))).map Grid.toRows)
private def box27679_10_gram263_run32 : Option (Grid 12) := box27679_10_gram263_run32Rows.map Grid.ofRows
private theorem box27679_10_gram263_run32_eq : (box27679_10_gram263_run0.bind (run row27679Orientation.signs 2 0x10636072)) = box27679_10_gram263_run32 := by decide +kernel

private theorem box27679_10_gram263_run : box27679_10_gram262_left.bind (run row27679Orientation.signs 34 0x1063607276a1a6716371a651a18761a5a165a67361737632a871a3413210a397a17575a32173a471a3719741703121303210a397a1878173217397439143437197417341) = box27679_10_gram263_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x1063607276a1a6716371a651a18761a5a165a67361737632a871a3413210a397a17575a32173a471a3719741703121303210a397a1878173217397439143437197417341 box27679_10_gram263_run0_eq (box27679_10_gram263_run32_eq)

def box27679_10_gram263 : Tree 12 := .close 34 0x1063607276a1a6716371a651a18761a5a165a67361737632a871a3413210a397a17575a32173a471a3719741703121303210a397a1878173217397439143437197417341
private theorem box27679_10_gram263_checked : box27679_10_gram263.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram262_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram263_run (by decide +kernel)

private def box27679_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram262_right.bind (run row27679Orientation.signs 2 0x80438471))).map Grid.toRows)
private def box27679_10_gram264_run0 : Option (Grid 12) := box27679_10_gram264_run0Rows.map Grid.ofRows
private theorem box27679_10_gram264_run0_eq : (box27679_10_gram262_right.bind (run row27679Orientation.signs 2 0x80438471)) = box27679_10_gram264_run0 := by decide +kernel

private theorem box27679_10_gram264_run : box27679_10_gram262_right.bind (run row27679Orientation.signs 2 0x80438471) = box27679_10_gram264_run0 :=
  box27679_10_gram264_run0_eq

def box27679_10_gram264 : Tree 12 := .close 2 0x80438471
private theorem box27679_10_gram264_checked : box27679_10_gram264.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram262_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram264_run (by decide +kernel)

def box27679_10_gram262 : Tree 12 := .split 18 0x2130327070323270a8b77032b7813270b18484317031b1938193984391434371b7417341 1 7 (-42963172597808) box27679_10_gram263 box27679_10_gram264
private theorem box27679_10_gram262_checked : box27679_10_gram262.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram246_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram262_run box27679_10_gram262_left_eq box27679_10_gram262_right_eq box27679_10_gram263_checked box27679_10_gram264_checked

def box27679_10_gram246 : Tree 12 := .split 5 0xb384b193918398439143 1 7 (-61520626331366) box27679_10_gram247 box27679_10_gram262
theorem box27679_10_gram246_checked : box27679_10_gram246.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram246_run box27679_10_gram246_left_eq box27679_10_gram246_right_eq box27679_10_gram247_checked box27679_10_gram262_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
