module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram2827_run : box27686_28_gram2826_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2826_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2826_left

private def box27686_28_gram2827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2826_left 0 0 3 7 (138573812578753) false).map Grid.toRows)
private def box27686_28_gram2827_left : Option (Grid 12) := box27686_28_gram2827_leftRows.map Grid.ofRows
private theorem box27686_28_gram2827_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2826_left 0 0 3 7 (138573812578753) false = box27686_28_gram2827_left := by decide +kernel

private def box27686_28_gram2827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2826_left 0 0 3 7 (138573812578753) true).map Grid.toRows)
private def box27686_28_gram2827_right : Option (Grid 12) := box27686_28_gram2827_rightRows.map Grid.ofRows
private theorem box27686_28_gram2827_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2826_left 0 0 3 7 (138573812578753) true = box27686_28_gram2827_right := by decide +kernel

private theorem box27686_28_gram2828_run : box27686_28_gram2827_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2827_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2827_left

private def box27686_28_gram2828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2827_left 0 0 1 7 (-52005763360802) false).map Grid.toRows)
private def box27686_28_gram2828_left : Option (Grid 12) := box27686_28_gram2828_leftRows.map Grid.ofRows
private theorem box27686_28_gram2828_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2827_left 0 0 1 7 (-52005763360802) false = box27686_28_gram2828_left := by decide +kernel

private def box27686_28_gram2828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2827_left 0 0 1 7 (-52005763360802) true).map Grid.toRows)
private def box27686_28_gram2828_right : Option (Grid 12) := box27686_28_gram2828_rightRows.map Grid.ofRows
private theorem box27686_28_gram2828_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2827_left 0 0 1 7 (-52005763360802) true = box27686_28_gram2828_right := by decide +kernel

private def box27686_28_gram2829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2828_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_28_gram2829_run0 : Option (Grid 12) := box27686_28_gram2829_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2829_run0_eq : (box27686_28_gram2828_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_28_gram2829_run0 := by decide +kernel

private theorem box27686_28_gram2829_run : box27686_28_gram2828_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_28_gram2829_run0 :=
  box27686_28_gram2829_run0_eq

def box27686_28_gram2829 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_28_gram2829_checked : box27686_28_gram2829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2828_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2829_run (by decide +kernel)

private def box27686_28_gram2830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2828_right.bind (run row27686Orientation.signs 22 0xb180b09898319031b0a8b78391838173807387a1a0819871a071708381738073914387a14371973187317031))).map Grid.toRows)
private def box27686_28_gram2830_run0 : Option (Grid 12) := box27686_28_gram2830_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2830_run0_eq : (box27686_28_gram2828_right.bind (run row27686Orientation.signs 22 0xb180b09898319031b0a8b78391838173807387a1a0819871a071708381738073914387a14371973187317031)) = box27686_28_gram2830_run0 := by decide +kernel

private theorem box27686_28_gram2830_run : box27686_28_gram2828_right.bind (run row27686Orientation.signs 22 0xb180b09898319031b0a8b78391838173807387a1a0819871a071708381738073914387a14371973187317031) = box27686_28_gram2830_run0 :=
  box27686_28_gram2830_run0_eq

private def box27686_28_gram2830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2830_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram2830_left : Option (Grid 12) := box27686_28_gram2830_leftRows.map Grid.ofRows
private theorem box27686_28_gram2830_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2830_run0 0 0 1 10 (51324154950001) false = box27686_28_gram2830_left := by decide +kernel

private def box27686_28_gram2830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2830_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram2830_right : Option (Grid 12) := box27686_28_gram2830_rightRows.map Grid.ofRows
private theorem box27686_28_gram2830_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2830_run0 0 0 1 10 (51324154950001) true = box27686_28_gram2830_right := by decide +kernel

private def box27686_28_gram2831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2830_left.bind (run row27686Orientation.signs 25 0xb072b2a1ba81b781b0817081a2718031b198b19791837183817387a1b7819741983197318731a187b19391837183817387a1))).map Grid.toRows)
private def box27686_28_gram2831_run0 : Option (Grid 12) := box27686_28_gram2831_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2831_run0_eq : (box27686_28_gram2830_left.bind (run row27686Orientation.signs 25 0xb072b2a1ba81b781b0817081a2718031b198b19791837183817387a1b7819741983197318731a187b19391837183817387a1)) = box27686_28_gram2831_run0 := by decide +kernel

private theorem box27686_28_gram2831_run : box27686_28_gram2830_left.bind (run row27686Orientation.signs 25 0xb072b2a1ba81b781b0817081a2718031b198b19791837183817387a1b7819741983197318731a187b19391837183817387a1) = box27686_28_gram2831_run0 :=
  box27686_28_gram2831_run0_eq

def box27686_28_gram2831 : Tree 12 := .close 25 0xb072b2a1ba81b781b0817081a2718031b198b19791837183817387a1b7819741983197318731a187b19391837183817387a1
private theorem box27686_28_gram2831_checked : box27686_28_gram2831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2830_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2831_run (by decide +kernel)

private def box27686_28_gram2832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2830_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_28_gram2832_run0 : Option (Grid 12) := box27686_28_gram2832_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2832_run0_eq : (box27686_28_gram2830_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_28_gram2832_run0 := by decide +kernel

private theorem box27686_28_gram2832_run : box27686_28_gram2830_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_28_gram2832_run0 :=
  box27686_28_gram2832_run0_eq

private def box27686_28_gram2832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2832_run0 0 0 3 7 (126811997377039) false).map Grid.toRows)
private def box27686_28_gram2832_left : Option (Grid 12) := box27686_28_gram2832_leftRows.map Grid.ofRows
private theorem box27686_28_gram2832_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2832_run0 0 0 3 7 (126811997377039) false = box27686_28_gram2832_left := by decide +kernel

private def box27686_28_gram2832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2832_run0 0 0 3 7 (126811997377039) true).map Grid.toRows)
private def box27686_28_gram2832_right : Option (Grid 12) := box27686_28_gram2832_rightRows.map Grid.ofRows
private theorem box27686_28_gram2832_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2832_run0 0 0 3 7 (126811997377039) true = box27686_28_gram2832_right := by decide +kernel

private def box27686_28_gram2833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2832_left.bind (run row27686Orientation.signs 28 0xb781b197b7812130b198b197b781b1979783b781983187319031a980b1803270b098b19797839183718370838173807387a1983170318173))).map Grid.toRows)
private def box27686_28_gram2833_run0 : Option (Grid 12) := box27686_28_gram2833_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2833_run0_eq : (box27686_28_gram2832_left.bind (run row27686Orientation.signs 28 0xb781b197b7812130b198b197b781b1979783b781983187319031a980b1803270b098b19797839183718370838173807387a1983170318173)) = box27686_28_gram2833_run0 := by decide +kernel

private theorem box27686_28_gram2833_run : box27686_28_gram2832_left.bind (run row27686Orientation.signs 28 0xb781b197b7812130b198b197b781b1979783b781983187319031a980b1803270b098b19797839183718370838173807387a1983170318173) = box27686_28_gram2833_run0 :=
  box27686_28_gram2833_run0_eq

private def box27686_28_gram2833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2833_run0 0 0 1 10 (62597051295646) false).map Grid.toRows)
private def box27686_28_gram2833_left : Option (Grid 12) := box27686_28_gram2833_leftRows.map Grid.ofRows
private theorem box27686_28_gram2833_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2833_run0 0 0 1 10 (62597051295646) false = box27686_28_gram2833_left := by decide +kernel

private def box27686_28_gram2833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2833_run0 0 0 1 10 (62597051295646) true).map Grid.toRows)
private def box27686_28_gram2833_right : Option (Grid 12) := box27686_28_gram2833_rightRows.map Grid.ofRows
private theorem box27686_28_gram2833_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2833_run0 0 0 1 10 (62597051295646) true = box27686_28_gram2833_right := by decide +kernel

private def box27686_28_gram2834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2833_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b2817081b197918371838273817387a1))).map Grid.toRows)
private def box27686_28_gram2834_run0 : Option (Grid 12) := box27686_28_gram2834_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2834_run0_eq : (box27686_28_gram2833_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b2817081b197918371838273817387a1)) = box27686_28_gram2834_run0 := by decide +kernel

private theorem box27686_28_gram2834_run : box27686_28_gram2833_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b2817081b197918371838273817387a1) = box27686_28_gram2834_run0 :=
  box27686_28_gram2834_run0_eq

def box27686_28_gram2834 : Tree 12 := .close 11 0x90b8b072b781b2817081b197918371838273817387a1
private theorem box27686_28_gram2834_checked : box27686_28_gram2834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2833_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2834_run (by decide +kernel)

private def box27686_28_gram2835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2833_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b180b0a9b1a2b072b78121a0ba80a980b098b1979783918371837083b792b07287a1b781a081a971a271983197318731b2a092a021a0ba80a980b098b19781738073b792b07287a1b781b281a081a2719031703192a021a0a980b197978391837183708382738173807387a182a1ba81a081ba71a971a271))).map Grid.toRows)
private def box27686_28_gram2835_run0 : Option (Grid 12) := box27686_28_gram2835_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2835_run0_eq : (box27686_28_gram2833_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b180b0a9b1a2b072b78121a0ba80a980b098b1979783918371837083b792b07287a1b781a081a971a271983197318731b2a092a021a0ba80a980b098b19781738073b792b07287a1b781b281a081a2719031703192a021a0a980b197978391837183708382738173807387a182a1ba81a081ba71a971a271)) = box27686_28_gram2835_run0 := by decide +kernel

private def box27686_28_gram2835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2835_run0.bind (run row27686Orientation.signs 31 0x90b8b072b781b180b0a9b1a2b072b78121a0ba80a980b098b1979783918371837083b792b07287a1b781a081a971a271983197318731b2a092a021a0ba80))).map Grid.toRows)
private def box27686_28_gram2835_run32 : Option (Grid 12) := box27686_28_gram2835_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2835_run32_eq : (box27686_28_gram2835_run0.bind (run row27686Orientation.signs 31 0x90b8b072b781b180b0a9b1a2b072b78121a0ba80a980b098b1979783918371837083b792b07287a1b781a081a971a271983197318731b2a092a021a0ba80)) = box27686_28_gram2835_run32 := by decide +kernel

private theorem box27686_28_gram2835_run : box27686_28_gram2833_right.bind (run row27686Orientation.signs 63 0x90b8b072b781b180b0a9b1a2b072b78121a0ba80a980b098b1979783918371837083b792b07287a1b781a081a971a271983197318731b2a092a021a0ba80a980b098b19781738073b792b07287a1b781b281a081a2719031703192a021a0a980b197978391837183708382738173807387a182a1ba81a081ba71a971a271) = box27686_28_gram2835_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x90b8b072b781b180b0a9b1a2b072b78121a0ba80a980b098b1979783918371837083b792b07287a1b781a081a971a271983197318731b2a092a021a0ba80a980b098b19781738073b792b07287a1b781b281a081a2719031703192a021a0a980b197978391837183708382738173807387a182a1ba81a081ba71a971a271 box27686_28_gram2835_run0_eq (box27686_28_gram2835_run32_eq)

def box27686_28_gram2835 : Tree 12 := .close 63 0x90b8b072b781b180b0a9b1a2b072b78121a0ba80a980b098b1979783918371837083b792b07287a1b781a081a971a271983197318731b2a092a021a0ba80a980b098b19781738073b792b07287a1b781b281a081a2719031703192a021a0a980b197978391837183708382738173807387a182a1ba81a081ba71a971a271
private theorem box27686_28_gram2835_checked : box27686_28_gram2835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2833_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2835_run (by decide +kernel)

def box27686_28_gram2833 : Tree 12 := .split 28 0xb781b197b7812130b198b197b781b1979783b781983187319031a980b1803270b098b19797839183718370838173807387a1983170318173 1 10 (62597051295646) box27686_28_gram2834 box27686_28_gram2835
private theorem box27686_28_gram2833_checked : box27686_28_gram2833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2832_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2833_run box27686_28_gram2833_left_eq box27686_28_gram2833_right_eq box27686_28_gram2834_checked box27686_28_gram2835_checked

private def box27686_28_gram2836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2832_right.bind (run row27686Orientation.signs 5 0x97419731917497837183))).map Grid.toRows)
private def box27686_28_gram2836_run0 : Option (Grid 12) := box27686_28_gram2836_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2836_run0_eq : (box27686_28_gram2832_right.bind (run row27686Orientation.signs 5 0x97419731917497837183)) = box27686_28_gram2836_run0 := by decide +kernel

private theorem box27686_28_gram2836_run : box27686_28_gram2832_right.bind (run row27686Orientation.signs 5 0x97419731917497837183) = box27686_28_gram2836_run0 :=
  box27686_28_gram2836_run0_eq

def box27686_28_gram2836 : Tree 12 := .close 5 0x97419731917497837183
private theorem box27686_28_gram2836_checked : box27686_28_gram2836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2832_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2836_run (by decide +kernel)

def box27686_28_gram2832 : Tree 12 := .split 1 0x87a1 3 7 (126811997377039) box27686_28_gram2833 box27686_28_gram2836
private theorem box27686_28_gram2832_checked : box27686_28_gram2832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2830_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2832_run box27686_28_gram2832_left_eq box27686_28_gram2832_right_eq box27686_28_gram2833_checked box27686_28_gram2836_checked

def box27686_28_gram2830 : Tree 12 := .split 22 0xb180b09898319031b0a8b78391838173807387a1a0819871a071708381738073914387a14371973187317031 1 10 (51324154950001) box27686_28_gram2831 box27686_28_gram2832
private theorem box27686_28_gram2830_checked : box27686_28_gram2830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2828_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2830_run box27686_28_gram2830_left_eq box27686_28_gram2830_right_eq box27686_28_gram2831_checked box27686_28_gram2832_checked

def box27686_28_gram2828 : Tree 12 := .split 0 0x0 1 7 (-52005763360802) box27686_28_gram2829 box27686_28_gram2830
private theorem box27686_28_gram2828_checked : box27686_28_gram2828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2827_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2828_run box27686_28_gram2828_left_eq box27686_28_gram2828_right_eq box27686_28_gram2829_checked box27686_28_gram2830_checked

private def box27686_28_gram2837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2827_right.bind (run row27686Orientation.signs 3 0x81a787a18731))).map Grid.toRows)
private def box27686_28_gram2837_run0 : Option (Grid 12) := box27686_28_gram2837_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2837_run0_eq : (box27686_28_gram2827_right.bind (run row27686Orientation.signs 3 0x81a787a18731)) = box27686_28_gram2837_run0 := by decide +kernel

private theorem box27686_28_gram2837_run : box27686_28_gram2827_right.bind (run row27686Orientation.signs 3 0x81a787a18731) = box27686_28_gram2837_run0 :=
  box27686_28_gram2837_run0_eq

def box27686_28_gram2837 : Tree 12 := .close 3 0x81a787a18731
private theorem box27686_28_gram2837_checked : box27686_28_gram2837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2827_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2837_run (by decide +kernel)

def box27686_28_gram2827 : Tree 12 := .split 0 0x0 3 7 (138573812578753) box27686_28_gram2828 box27686_28_gram2837
theorem box27686_28_gram2827_checked : box27686_28_gram2827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2826_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2827_run box27686_28_gram2827_left_eq box27686_28_gram2827_right_eq box27686_28_gram2828_checked box27686_28_gram2837_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
