module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram83_right.bind (run row30328Orientation.signs 6 0xba75605275a665b765a771b5))).map Grid.toRows)
private def box30328_10_gram245_run0 : Option (Grid 12) := box30328_10_gram245_run0Rows.map Grid.ofRows
private theorem box30328_10_gram245_run0_eq : (box30328_10_gram83_right.bind (run row30328Orientation.signs 6 0xba75605275a665b765a771b5)) = box30328_10_gram245_run0 := by decide +kernel

private theorem box30328_10_gram245_run : box30328_10_gram83_right.bind (run row30328Orientation.signs 6 0xba75605275a665b765a771b5) = box30328_10_gram245_run0 :=
  box30328_10_gram245_run0_eq

private def box30328_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram245_run0 0 0 0 5 (159110724029403) false).map Grid.toRows)
private def box30328_10_gram245_left : Option (Grid 12) := box30328_10_gram245_leftRows.map Grid.ofRows
private theorem box30328_10_gram245_left_eq : splitChild? row30328Orientation.signs box30328_10_gram245_run0 0 0 0 5 (159110724029403) false = box30328_10_gram245_left := by decide +kernel

private def box30328_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram245_run0 0 0 0 5 (159110724029403) true).map Grid.toRows)
private def box30328_10_gram245_right : Option (Grid 12) := box30328_10_gram245_rightRows.map Grid.ofRows
private theorem box30328_10_gram245_right_eq : splitChild? row30328Orientation.signs box30328_10_gram245_run0 0 0 0 5 (159110724029403) true = box30328_10_gram245_right := by decide +kernel

private def box30328_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram245_left.bind (run row30328Orientation.signs 32 0x873080b670a6a6b5b0a5ba75867560758765807365727562a05172a06570ba607560a120b0a772a670a6a07687b5a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150))).map Grid.toRows)
private def box30328_10_gram246_run0 : Option (Grid 12) := box30328_10_gram246_run0Rows.map Grid.ofRows
private theorem box30328_10_gram246_run0_eq : (box30328_10_gram245_left.bind (run row30328Orientation.signs 32 0x873080b670a6a6b5b0a5ba75867560758765807365727562a05172a06570ba607560a120b0a772a670a6a07687b5a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150)) = box30328_10_gram246_run0 := by decide +kernel

private def box30328_10_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram246_run0.bind (run row30328Orientation.signs 8 0x873080b670a6a6b5b0a5ba7586756075))).map Grid.toRows)
private def box30328_10_gram246_run32 : Option (Grid 12) := box30328_10_gram246_run32Rows.map Grid.ofRows
private theorem box30328_10_gram246_run32_eq : (box30328_10_gram246_run0.bind (run row30328Orientation.signs 8 0x873080b670a6a6b5b0a5ba7586756075)) = box30328_10_gram246_run32 := by decide +kernel

private theorem box30328_10_gram246_run : box30328_10_gram245_left.bind (run row30328Orientation.signs 40 0x873080b670a6a6b5b0a5ba75867560758765807365727562a05172a06570ba607560a120b0a772a670a6a07687b5a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150) = box30328_10_gram246_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x873080b670a6a6b5b0a5ba75867560758765807365727562a05172a06570ba607560a120b0a772a670a6a07687b5a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150 box30328_10_gram246_run0_eq (box30328_10_gram246_run32_eq)

def box30328_10_gram246 : Tree 12 := .close 40 0x873080b670a6a6b5b0a5ba75867560758765807365727562a05172a06570ba607560a120b0a772a670a6a07687b5a6b5ba75b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150
private theorem box30328_10_gram246_checked : box30328_10_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram246_run (by decide +kernel)

private def box30328_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram245_right.bind (run row30328Orientation.signs 4 0x6120a05260522150))).map Grid.toRows)
private def box30328_10_gram247_run0 : Option (Grid 12) := box30328_10_gram247_run0Rows.map Grid.ofRows
private theorem box30328_10_gram247_run0_eq : (box30328_10_gram245_right.bind (run row30328Orientation.signs 4 0x6120a05260522150)) = box30328_10_gram247_run0 := by decide +kernel

private theorem box30328_10_gram247_run : box30328_10_gram245_right.bind (run row30328Orientation.signs 4 0x6120a05260522150) = box30328_10_gram247_run0 :=
  box30328_10_gram247_run0_eq

private def box30328_10_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram247_run0 0 0 0 7 (65692610834925) false).map Grid.toRows)
private def box30328_10_gram247_left : Option (Grid 12) := box30328_10_gram247_leftRows.map Grid.ofRows
private theorem box30328_10_gram247_left_eq : splitChild? row30328Orientation.signs box30328_10_gram247_run0 0 0 0 7 (65692610834925) false = box30328_10_gram247_left := by decide +kernel

private def box30328_10_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram247_run0 0 0 0 7 (65692610834925) true).map Grid.toRows)
private def box30328_10_gram247_right : Option (Grid 12) := box30328_10_gram247_rightRows.map Grid.ofRows
private theorem box30328_10_gram247_right_eq : splitChild? row30328Orientation.signs box30328_10_gram247_run0 0 0 0 7 (65692610834925) true = box30328_10_gram247_right := by decide +kernel

private def box30328_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram247_left.bind (run row30328Orientation.signs 32 0x7065657275625062765272a06570756072b550626052a051657075a6b2a6a076a6b5ba75a165506265706170652071a5a1655062605265706170652075a671a5a165605265706170652075a6605265707130))).map Grid.toRows)
private def box30328_10_gram248_run0 : Option (Grid 12) := box30328_10_gram248_run0Rows.map Grid.ofRows
private theorem box30328_10_gram248_run0_eq : (box30328_10_gram247_left.bind (run row30328Orientation.signs 32 0x7065657275625062765272a06570756072b550626052a051657075a6b2a6a076a6b5ba75a165506265706170652071a5a1655062605265706170652075a671a5a165605265706170652075a6605265707130)) = box30328_10_gram248_run0 := by decide +kernel

private def box30328_10_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram248_run0.bind (run row30328Orientation.signs 9 0x7065657275625062765272a06570756072b5))).map Grid.toRows)
private def box30328_10_gram248_run32 : Option (Grid 12) := box30328_10_gram248_run32Rows.map Grid.ofRows
private theorem box30328_10_gram248_run32_eq : (box30328_10_gram248_run0.bind (run row30328Orientation.signs 9 0x7065657275625062765272a06570756072b5)) = box30328_10_gram248_run32 := by decide +kernel

private theorem box30328_10_gram248_run : box30328_10_gram247_left.bind (run row30328Orientation.signs 41 0x7065657275625062765272a06570756072b550626052a051657075a6b2a6a076a6b5ba75a165506265706170652071a5a1655062605265706170652075a671a5a165605265706170652075a6605265707130) = box30328_10_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x7065657275625062765272a06570756072b550626052a051657075a6b2a6a076a6b5ba75a165506265706170652071a5a1655062605265706170652075a671a5a165605265706170652075a6605265707130 box30328_10_gram248_run0_eq (box30328_10_gram248_run32_eq)

def box30328_10_gram248 : Tree 12 := .close 41 0x7065657275625062765272a06570756072b550626052a051657075a6b2a6a076a6b5ba75a165506265706170652071a5a1655062605265706170652075a671a5a165605265706170652075a6605265707130
private theorem box30328_10_gram248_checked : box30328_10_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram247_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram248_run (by decide +kernel)

private def box30328_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram247_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_10_gram249_run0 : Option (Grid 12) := box30328_10_gram249_run0Rows.map Grid.ofRows
private theorem box30328_10_gram249_run0_eq : (box30328_10_gram247_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_10_gram249_run0 := by decide +kernel

private theorem box30328_10_gram249_run : box30328_10_gram247_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_10_gram249_run0 :=
  box30328_10_gram249_run0_eq

private def box30328_10_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram249_run0 0 0 5 7 (-76093707811681) false).map Grid.toRows)
private def box30328_10_gram249_left : Option (Grid 12) := box30328_10_gram249_leftRows.map Grid.ofRows
private theorem box30328_10_gram249_left_eq : splitChild? row30328Orientation.signs box30328_10_gram249_run0 0 0 5 7 (-76093707811681) false = box30328_10_gram249_left := by decide +kernel

private def box30328_10_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram249_run0 0 0 5 7 (-76093707811681) true).map Grid.toRows)
private def box30328_10_gram249_right : Option (Grid 12) := box30328_10_gram249_rightRows.map Grid.ofRows
private theorem box30328_10_gram249_right_eq : splitChild? row30328Orientation.signs box30328_10_gram249_run0 0 0 5 7 (-76093707811681) true = box30328_10_gram249_right := by decide +kernel

private def box30328_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram249_left.bind (run row30328Orientation.signs 7 0x72b5b2a6a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_10_gram250_run0 : Option (Grid 12) := box30328_10_gram250_run0Rows.map Grid.ofRows
private theorem box30328_10_gram250_run0_eq : (box30328_10_gram249_left.bind (run row30328Orientation.signs 7 0x72b5b2a6a6b765b7b3a787b5ba75)) = box30328_10_gram250_run0 := by decide +kernel

private theorem box30328_10_gram250_run : box30328_10_gram249_left.bind (run row30328Orientation.signs 7 0x72b5b2a6a6b765b7b3a787b5ba75) = box30328_10_gram250_run0 :=
  box30328_10_gram250_run0_eq

private def box30328_10_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram250_run0 0 0 0 5 (182465252328023) false).map Grid.toRows)
private def box30328_10_gram250_left : Option (Grid 12) := box30328_10_gram250_leftRows.map Grid.ofRows
private theorem box30328_10_gram250_left_eq : splitChild? row30328Orientation.signs box30328_10_gram250_run0 0 0 0 5 (182465252328023) false = box30328_10_gram250_left := by decide +kernel

private def box30328_10_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram250_run0 0 0 0 5 (182465252328023) true).map Grid.toRows)
private def box30328_10_gram250_right : Option (Grid 12) := box30328_10_gram250_rightRows.map Grid.ofRows
private theorem box30328_10_gram250_right_eq : splitChild? row30328Orientation.signs box30328_10_gram250_run0 0 0 0 5 (182465252328023) true = box30328_10_gram250_right := by decide +kernel

private def box30328_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram250_left.bind (run row30328Orientation.signs 5 0x652071a5a15260522150))).map Grid.toRows)
private def box30328_10_gram251_run0 : Option (Grid 12) := box30328_10_gram251_run0Rows.map Grid.ofRows
private theorem box30328_10_gram251_run0_eq : (box30328_10_gram250_left.bind (run row30328Orientation.signs 5 0x652071a5a15260522150)) = box30328_10_gram251_run0 := by decide +kernel

private theorem box30328_10_gram251_run : box30328_10_gram250_left.bind (run row30328Orientation.signs 5 0x652071a5a15260522150) = box30328_10_gram251_run0 :=
  box30328_10_gram251_run0_eq

private def box30328_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram251_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram251_left : Option (Grid 12) := box30328_10_gram251_leftRows.map Grid.ofRows
private theorem box30328_10_gram251_left_eq : splitChild? row30328Orientation.signs box30328_10_gram251_run0 0 0 0 7 (89047139133544) false = box30328_10_gram251_left := by decide +kernel

private def box30328_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram251_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram251_right : Option (Grid 12) := box30328_10_gram251_rightRows.map Grid.ofRows
private theorem box30328_10_gram251_right_eq : splitChild? row30328Orientation.signs box30328_10_gram251_run0 0 0 0 7 (89047139133544) true = box30328_10_gram251_right := by decide +kernel

private def box30328_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram251_left.bind (run row30328Orientation.signs 14 0x51707560765071506520712071a57265a165605272a0657061707120))).map Grid.toRows)
private def box30328_10_gram252_run0 : Option (Grid 12) := box30328_10_gram252_run0Rows.map Grid.ofRows
private theorem box30328_10_gram252_run0_eq : (box30328_10_gram251_left.bind (run row30328Orientation.signs 14 0x51707560765071506520712071a57265a165605272a0657061707120)) = box30328_10_gram252_run0 := by decide +kernel

private theorem box30328_10_gram252_run : box30328_10_gram251_left.bind (run row30328Orientation.signs 14 0x51707560765071506520712071a57265a165605272a0657061707120) = box30328_10_gram252_run0 :=
  box30328_10_gram252_run0_eq

def box30328_10_gram252 : Tree 12 := .close 14 0x51707560765071506520712071a57265a165605272a0657061707120
private theorem box30328_10_gram252_checked : box30328_10_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram252_run (by decide +kernel)

private def box30328_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram251_right.bind (run row30328Orientation.signs 23 0x652065b76073763063b8b37663706372327072858730805282b68670873080528230327082b672a08670a0738073))).map Grid.toRows)
private def box30328_10_gram253_run0 : Option (Grid 12) := box30328_10_gram253_run0Rows.map Grid.ofRows
private theorem box30328_10_gram253_run0_eq : (box30328_10_gram251_right.bind (run row30328Orientation.signs 23 0x652065b76073763063b8b37663706372327072858730805282b68670873080528230327082b672a08670a0738073)) = box30328_10_gram253_run0 := by decide +kernel

private theorem box30328_10_gram253_run : box30328_10_gram251_right.bind (run row30328Orientation.signs 23 0x652065b76073763063b8b37663706372327072858730805282b68670873080528230327082b672a08670a0738073) = box30328_10_gram253_run0 :=
  box30328_10_gram253_run0_eq

def box30328_10_gram253 : Tree 12 := .close 23 0x652065b76073763063b8b37663706372327072858730805282b68670873080528230327082b672a08670a0738073
private theorem box30328_10_gram253_checked : box30328_10_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram253_run (by decide +kernel)

def box30328_10_gram251 : Tree 12 := .split 5 0x652071a5a15260522150 0 7 (89047139133544) box30328_10_gram252 box30328_10_gram253
private theorem box30328_10_gram251_checked : box30328_10_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram251_run box30328_10_gram251_left_eq box30328_10_gram251_right_eq box30328_10_gram252_checked box30328_10_gram253_checked

private def box30328_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram250_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150))).map Grid.toRows)
private def box30328_10_gram254_run0 : Option (Grid 12) := box30328_10_gram254_run0Rows.map Grid.ofRows
private theorem box30328_10_gram254_run0_eq : (box30328_10_gram250_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150)) = box30328_10_gram254_run0 := by decide +kernel

private theorem box30328_10_gram254_run : box30328_10_gram250_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150) = box30328_10_gram254_run0 :=
  box30328_10_gram254_run0_eq

private def box30328_10_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram254_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram254_left : Option (Grid 12) := box30328_10_gram254_leftRows.map Grid.ofRows
private theorem box30328_10_gram254_left_eq : splitChild? row30328Orientation.signs box30328_10_gram254_run0 0 0 0 7 (89047139133544) false = box30328_10_gram254_left := by decide +kernel

private def box30328_10_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram254_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram254_right : Option (Grid 12) := box30328_10_gram254_rightRows.map Grid.ofRows
private theorem box30328_10_gram254_right_eq : splitChild? row30328Orientation.signs box30328_10_gram254_run0 0 0 0 7 (89047139133544) true = box30328_10_gram254_right := by decide +kernel

private theorem box30328_10_gram255_run : box30328_10_gram254_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram254_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram254_left

private def box30328_10_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram254_left 0 0 5 7 (-96448309386720) false).map Grid.toRows)
private def box30328_10_gram255_left : Option (Grid 12) := box30328_10_gram255_leftRows.map Grid.ofRows
private theorem box30328_10_gram255_left_eq : splitChild? row30328Orientation.signs box30328_10_gram254_left 0 0 5 7 (-96448309386720) false = box30328_10_gram255_left := by decide +kernel

private def box30328_10_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram254_left 0 0 5 7 (-96448309386720) true).map Grid.toRows)
private def box30328_10_gram255_right : Option (Grid 12) := box30328_10_gram255_rightRows.map Grid.ofRows
private theorem box30328_10_gram255_right_eq : splitChild? row30328Orientation.signs box30328_10_gram254_left 0 0 5 7 (-96448309386720) true = box30328_10_gram255_right := by decide +kernel

private def box30328_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram255_left.bind (run row30328Orientation.signs 17 0x6052713065203120b1a58765a152605232706520a2b5b2a6605272a0a6b765b7ba75))).map Grid.toRows)
private def box30328_10_gram256_run0 : Option (Grid 12) := box30328_10_gram256_run0Rows.map Grid.ofRows
private theorem box30328_10_gram256_run0_eq : (box30328_10_gram255_left.bind (run row30328Orientation.signs 17 0x6052713065203120b1a58765a152605232706520a2b5b2a6605272a0a6b765b7ba75)) = box30328_10_gram256_run0 := by decide +kernel

private theorem box30328_10_gram256_run : box30328_10_gram255_left.bind (run row30328Orientation.signs 17 0x6052713065203120b1a58765a152605232706520a2b5b2a6605272a0a6b765b7ba75) = box30328_10_gram256_run0 :=
  box30328_10_gram256_run0_eq

private def box30328_10_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram256_run0 0 0 0 5 (194142516477333) false).map Grid.toRows)
private def box30328_10_gram256_left : Option (Grid 12) := box30328_10_gram256_leftRows.map Grid.ofRows
private theorem box30328_10_gram256_left_eq : splitChild? row30328Orientation.signs box30328_10_gram256_run0 0 0 0 5 (194142516477333) false = box30328_10_gram256_left := by decide +kernel

private def box30328_10_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram256_run0 0 0 0 5 (194142516477333) true).map Grid.toRows)
private def box30328_10_gram256_right : Option (Grid 12) := box30328_10_gram256_rightRows.map Grid.ofRows
private theorem box30328_10_gram256_right_eq : splitChild? row30328Orientation.signs box30328_10_gram256_run0 0 0 0 5 (194142516477333) true = box30328_10_gram256_right := by decide +kernel

private def box30328_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram256_left.bind (run row30328Orientation.signs 8 0x21707250715072b571a5a152b2512150))).map Grid.toRows)
private def box30328_10_gram257_run0 : Option (Grid 12) := box30328_10_gram257_run0Rows.map Grid.ofRows
private theorem box30328_10_gram257_run0_eq : (box30328_10_gram256_left.bind (run row30328Orientation.signs 8 0x21707250715072b571a5a152b2512150)) = box30328_10_gram257_run0 := by decide +kernel

private theorem box30328_10_gram257_run : box30328_10_gram256_left.bind (run row30328Orientation.signs 8 0x21707250715072b571a5a152b2512150) = box30328_10_gram257_run0 :=
  box30328_10_gram257_run0_eq

def box30328_10_gram257 : Tree 12 := .close 8 0x21707250715072b571a5a152b2512150
private theorem box30328_10_gram257_checked : box30328_10_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram256_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram257_run (by decide +kernel)

private def box30328_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram256_right.bind (run row30328Orientation.signs 32 0x876087308630763063b860b880736072b0528052b07182a086706370876087307130b310a8b782b672b58675b2758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520))).map Grid.toRows)
private def box30328_10_gram258_run0 : Option (Grid 12) := box30328_10_gram258_run0Rows.map Grid.ofRows
private theorem box30328_10_gram258_run0_eq : (box30328_10_gram256_right.bind (run row30328Orientation.signs 32 0x876087308630763063b860b880736072b0528052b07182a086706370876087307130b310a8b782b672b58675b2758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520)) = box30328_10_gram258_run0 := by decide +kernel

private def box30328_10_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram258_run0.bind (run row30328Orientation.signs 22 0x876087308630763063b860b880736072b0528052b07182a086706370876087307130b310a8b782b672b58675))).map Grid.toRows)
private def box30328_10_gram258_run32 : Option (Grid 12) := box30328_10_gram258_run32Rows.map Grid.ofRows
private theorem box30328_10_gram258_run32_eq : (box30328_10_gram258_run0.bind (run row30328Orientation.signs 22 0x876087308630763063b860b880736072b0528052b07182a086706370876087307130b310a8b782b672b58675)) = box30328_10_gram258_run32 := by decide +kernel

private theorem box30328_10_gram258_run : box30328_10_gram256_right.bind (run row30328Orientation.signs 54 0x876087308630763063b860b880736072b0528052b07182a086706370876087307130b310a8b782b672b58675b2758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520) = box30328_10_gram258_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x876087308630763063b860b880736072b0528052b07182a086706370876087307130b310a8b782b672b58675b2758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520 box30328_10_gram258_run0_eq (box30328_10_gram258_run32_eq)

def box30328_10_gram258 : Tree 12 := .close 54 0x876087308630763063b860b880736072b0528052b07182a086706370876087307130b310a8b782b672b58675b2758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520
private theorem box30328_10_gram258_checked : box30328_10_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram258_run (by decide +kernel)

def box30328_10_gram256 : Tree 12 := .split 17 0x6052713065203120b1a58765a152605232706520a2b5b2a6605272a0a6b765b7ba75 0 5 (194142516477333) box30328_10_gram257 box30328_10_gram258
private theorem box30328_10_gram256_checked : box30328_10_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram256_run box30328_10_gram256_left_eq box30328_10_gram256_right_eq box30328_10_gram257_checked box30328_10_gram258_checked

private def box30328_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram255_right.bind (run row30328Orientation.signs 13 0x20755062657076507250652072a6a6b5ba757265506260526570))).map Grid.toRows)
private def box30328_10_gram259_run0 : Option (Grid 12) := box30328_10_gram259_run0Rows.map Grid.ofRows
private theorem box30328_10_gram259_run0_eq : (box30328_10_gram255_right.bind (run row30328Orientation.signs 13 0x20755062657076507250652072a6a6b5ba757265506260526570)) = box30328_10_gram259_run0 := by decide +kernel

private theorem box30328_10_gram259_run : box30328_10_gram255_right.bind (run row30328Orientation.signs 13 0x20755062657076507250652072a6a6b5ba757265506260526570) = box30328_10_gram259_run0 :=
  box30328_10_gram259_run0_eq

def box30328_10_gram259 : Tree 12 := .close 13 0x20755062657076507250652072a6a6b5ba757265506260526570
private theorem box30328_10_gram259_checked : box30328_10_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram255_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram259_run (by decide +kernel)

def box30328_10_gram255 : Tree 12 := .split 0 0x0 5 7 (-96448309386720) box30328_10_gram256 box30328_10_gram259
private theorem box30328_10_gram255_checked : box30328_10_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram255_run box30328_10_gram255_left_eq box30328_10_gram255_right_eq box30328_10_gram256_checked box30328_10_gram259_checked

private def box30328_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram254_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520))).map Grid.toRows)
private def box30328_10_gram260_run0 : Option (Grid 12) := box30328_10_gram260_run0Rows.map Grid.ofRows
private theorem box30328_10_gram260_run0_eq : (box30328_10_gram254_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520)) = box30328_10_gram260_run0 := by decide +kernel

private theorem box30328_10_gram260_run : box30328_10_gram254_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520) = box30328_10_gram260_run0 :=
  box30328_10_gram260_run0_eq

private def box30328_10_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram260_run0 0 0 5 7 (-96448309386720) false).map Grid.toRows)
private def box30328_10_gram260_left : Option (Grid 12) := box30328_10_gram260_leftRows.map Grid.ofRows
private theorem box30328_10_gram260_left_eq : splitChild? row30328Orientation.signs box30328_10_gram260_run0 0 0 5 7 (-96448309386720) false = box30328_10_gram260_left := by decide +kernel

private def box30328_10_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram260_run0 0 0 5 7 (-96448309386720) true).map Grid.toRows)
private def box30328_10_gram260_right : Option (Grid 12) := box30328_10_gram260_rightRows.map Grid.ofRows
private theorem box30328_10_gram260_right_eq : splitChild? row30328Orientation.signs box30328_10_gram260_run0 0 0 5 7 (-96448309386720) true = box30328_10_gram260_right := by decide +kernel

private def box30328_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram260_left.bind (run row30328Orientation.signs 32 0x60838673807387637063637087608730763063b8b3768052605282a0867063708730652063b882b6a2b5807363728052605282a0a8b765b7b3a7b2a782b6b2a672b5ba758765))).map Grid.toRows)
private def box30328_10_gram261_run0 : Option (Grid 12) := box30328_10_gram261_run0Rows.map Grid.ofRows
private theorem box30328_10_gram261_run0_eq : (box30328_10_gram260_left.bind (run row30328Orientation.signs 32 0x60838673807387637063637087608730763063b8b3768052605282a0867063708730652063b882b6a2b5807363728052605282a0a8b765b7b3a7b2a782b6b2a672b5ba758765)) = box30328_10_gram261_run0 := by decide +kernel

private def box30328_10_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram261_run0.bind (run row30328Orientation.signs 3 0x608386738073))).map Grid.toRows)
private def box30328_10_gram261_run32 : Option (Grid 12) := box30328_10_gram261_run32Rows.map Grid.ofRows
private theorem box30328_10_gram261_run32_eq : (box30328_10_gram261_run0.bind (run row30328Orientation.signs 3 0x608386738073)) = box30328_10_gram261_run32 := by decide +kernel

private theorem box30328_10_gram261_run : box30328_10_gram260_left.bind (run row30328Orientation.signs 35 0x60838673807387637063637087608730763063b8b3768052605282a0867063708730652063b882b6a2b5807363728052605282a0a8b765b7b3a7b2a782b6b2a672b5ba758765) = box30328_10_gram261_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x60838673807387637063637087608730763063b8b3768052605282a0867063708730652063b882b6a2b5807363728052605282a0a8b765b7b3a7b2a782b6b2a672b5ba758765 box30328_10_gram261_run0_eq (box30328_10_gram261_run32_eq)

def box30328_10_gram261 : Tree 12 := .close 35 0x60838673807387637063637087608730763063b8b3768052605282a0867063708730652063b882b6a2b5807363728052605282a0a8b765b7b3a7b2a782b6b2a672b5ba758765
private theorem box30328_10_gram261_checked : box30328_10_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram260_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram261_run (by decide +kernel)

private def box30328_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram260_right.bind (run row30328Orientation.signs 13 0x8760873080738052605282a0a8b765b782b6b2a6ba7587656572))).map Grid.toRows)
private def box30328_10_gram262_run0 : Option (Grid 12) := box30328_10_gram262_run0Rows.map Grid.ofRows
private theorem box30328_10_gram262_run0_eq : (box30328_10_gram260_right.bind (run row30328Orientation.signs 13 0x8760873080738052605282a0a8b765b782b6b2a6ba7587656572)) = box30328_10_gram262_run0 := by decide +kernel

private theorem box30328_10_gram262_run : box30328_10_gram260_right.bind (run row30328Orientation.signs 13 0x8760873080738052605282a0a8b765b782b6b2a6ba7587656572) = box30328_10_gram262_run0 :=
  box30328_10_gram262_run0_eq

def box30328_10_gram262 : Tree 12 := .close 13 0x8760873080738052605282a0a8b765b782b6b2a6ba7587656572
private theorem box30328_10_gram262_checked : box30328_10_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram260_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram262_run (by decide +kernel)

def box30328_10_gram260 : Tree 12 := .split 10 0x8670823080733270876572a06520a07360526520 5 7 (-96448309386720) box30328_10_gram261 box30328_10_gram262
private theorem box30328_10_gram260_checked : box30328_10_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram260_run box30328_10_gram260_left_eq box30328_10_gram260_right_eq box30328_10_gram261_checked box30328_10_gram262_checked

def box30328_10_gram254 : Tree 12 := .split 5 0x60526520a05260522150 0 7 (89047139133544) box30328_10_gram255 box30328_10_gram260
private theorem box30328_10_gram254_checked : box30328_10_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram250_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram254_run box30328_10_gram254_left_eq box30328_10_gram254_right_eq box30328_10_gram255_checked box30328_10_gram260_checked

def box30328_10_gram250 : Tree 12 := .split 7 0x72b5b2a6a6b765b7b3a787b5ba75 0 5 (182465252328023) box30328_10_gram251 box30328_10_gram254
private theorem box30328_10_gram250_checked : box30328_10_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram249_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram250_run box30328_10_gram250_left_eq box30328_10_gram250_right_eq box30328_10_gram251_checked box30328_10_gram254_checked

private def box30328_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram249_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_10_gram263_run0 : Option (Grid 12) := box30328_10_gram263_run0Rows.map Grid.ofRows
private theorem box30328_10_gram263_run0_eq : (box30328_10_gram249_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_10_gram263_run0 := by decide +kernel

private theorem box30328_10_gram263_run : box30328_10_gram249_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_10_gram263_run0 :=
  box30328_10_gram263_run0_eq

def box30328_10_gram263 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_10_gram263_checked : box30328_10_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram263_run (by decide +kernel)

def box30328_10_gram249 : Tree 12 := .split 1 0xa073 5 7 (-76093707811681) box30328_10_gram250 box30328_10_gram263
private theorem box30328_10_gram249_checked : box30328_10_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram247_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram249_run box30328_10_gram249_left_eq box30328_10_gram249_right_eq box30328_10_gram250_checked box30328_10_gram263_checked

def box30328_10_gram247 : Tree 12 := .split 4 0x6120a05260522150 0 7 (65692610834925) box30328_10_gram248 box30328_10_gram249
private theorem box30328_10_gram247_checked : box30328_10_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram247_run box30328_10_gram247_left_eq box30328_10_gram247_right_eq box30328_10_gram248_checked box30328_10_gram249_checked

def box30328_10_gram245 : Tree 12 := .split 6 0xba75605275a665b765a771b5 0 5 (159110724029403) box30328_10_gram246 box30328_10_gram247
theorem box30328_10_gram245_checked : box30328_10_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram245_run box30328_10_gram245_left_eq box30328_10_gram245_right_eq box30328_10_gram246_checked box30328_10_gram247_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
