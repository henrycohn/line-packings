module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds

/-! # Gram checks for row 27689 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_10_gram82_run : box27689_10_gram2_right.bind (run row27689Orientation.signs 0 0x0) = box27689_10_gram2_right :=
  run_from_zero row27689Orientation.signs 0 box27689_10_gram2_right

private def box27689_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram2_right 0 0 1 7 (-69685450903132) false).map Grid.toRows)
private def box27689_10_gram82_left : Option (Grid 12) := box27689_10_gram82_leftRows.map Grid.ofRows
private theorem box27689_10_gram82_left_eq : splitChild? row27689Orientation.signs box27689_10_gram2_right 0 0 1 7 (-69685450903132) false = box27689_10_gram82_left := by decide +kernel

private def box27689_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram2_right 0 0 1 7 (-69685450903132) true).map Grid.toRows)
private def box27689_10_gram82_right : Option (Grid 12) := box27689_10_gram82_rightRows.map Grid.ofRows
private theorem box27689_10_gram82_right_eq : splitChild? row27689Orientation.signs box27689_10_gram2_right 0 0 1 7 (-69685450903132) true = box27689_10_gram82_right := by decide +kernel

private def box27689_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram82_left.bind (run row27689Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27689_10_gram83_run0 : Option (Grid 12) := box27689_10_gram83_run0Rows.map Grid.ofRows
private theorem box27689_10_gram83_run0_eq : (box27689_10_gram82_left.bind (run row27689Orientation.signs 2 0x31203271)) = box27689_10_gram83_run0 := by decide +kernel

private theorem box27689_10_gram83_run : box27689_10_gram82_left.bind (run row27689Orientation.signs 2 0x31203271) = box27689_10_gram83_run0 :=
  box27689_10_gram83_run0_eq

def box27689_10_gram83 : Tree 12 := .close 2 0x31203271
private theorem box27689_10_gram83_checked : box27689_10_gram83.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram82_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram83_run (by decide +kernel)

private theorem box27689_10_gram84_run : box27689_10_gram82_right.bind (run row27689Orientation.signs 0 0x0) = box27689_10_gram82_right :=
  run_from_zero row27689Orientation.signs 0 box27689_10_gram82_right

private def box27689_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram82_right 0 0 3 7 (163038303686166) false).map Grid.toRows)
private def box27689_10_gram84_left : Option (Grid 12) := box27689_10_gram84_leftRows.map Grid.ofRows
private theorem box27689_10_gram84_left_eq : splitChild? row27689Orientation.signs box27689_10_gram82_right 0 0 3 7 (163038303686166) false = box27689_10_gram84_left := by decide +kernel

private def box27689_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram82_right 0 0 3 7 (163038303686166) true).map Grid.toRows)
private def box27689_10_gram84_right : Option (Grid 12) := box27689_10_gram84_rightRows.map Grid.ofRows
private theorem box27689_10_gram84_right_eq : splitChild? row27689Orientation.signs box27689_10_gram82_right 0 0 3 7 (163038303686166) true = box27689_10_gram84_right := by decide +kernel

private def box27689_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram84_left.bind (run row27689Orientation.signs 2 0xa3878073))).map Grid.toRows)
private def box27689_10_gram85_run0 : Option (Grid 12) := box27689_10_gram85_run0Rows.map Grid.ofRows
private theorem box27689_10_gram85_run0_eq : (box27689_10_gram84_left.bind (run row27689Orientation.signs 2 0xa3878073)) = box27689_10_gram85_run0 := by decide +kernel

private theorem box27689_10_gram85_run : box27689_10_gram84_left.bind (run row27689Orientation.signs 2 0xa3878073) = box27689_10_gram85_run0 :=
  box27689_10_gram85_run0_eq

private def box27689_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram85_run0 0 0 1 7 (-47045584883691) false).map Grid.toRows)
private def box27689_10_gram85_left : Option (Grid 12) := box27689_10_gram85_leftRows.map Grid.ofRows
private theorem box27689_10_gram85_left_eq : splitChild? row27689Orientation.signs box27689_10_gram85_run0 0 0 1 7 (-47045584883691) false = box27689_10_gram85_left := by decide +kernel

private def box27689_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram85_run0 0 0 1 7 (-47045584883691) true).map Grid.toRows)
private def box27689_10_gram85_right : Option (Grid 12) := box27689_10_gram85_rightRows.map Grid.ofRows
private theorem box27689_10_gram85_right_eq : splitChild? row27689Orientation.signs box27689_10_gram85_run0 0 0 1 7 (-47045584883691) true = box27689_10_gram85_right := by decide +kernel

private def box27689_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram85_left.bind (run row27689Orientation.signs 19 0x8051803185a781a7a17575a37521532150212130321052a38043213032102130437132717531))).map Grid.toRows)
private def box27689_10_gram86_run0 : Option (Grid 12) := box27689_10_gram86_run0Rows.map Grid.ofRows
private theorem box27689_10_gram86_run0_eq : (box27689_10_gram85_left.bind (run row27689Orientation.signs 19 0x8051803185a781a7a17575a37521532150212130321052a38043213032102130437132717531)) = box27689_10_gram86_run0 := by decide +kernel

private theorem box27689_10_gram86_run : box27689_10_gram85_left.bind (run row27689Orientation.signs 19 0x8051803185a781a7a17575a37521532150212130321052a38043213032102130437132717531) = box27689_10_gram86_run0 :=
  box27689_10_gram86_run0_eq

def box27689_10_gram86 : Tree 12 := .close 19 0x8051803185a781a7a17575a37521532150212130321052a38043213032102130437132717531
private theorem box27689_10_gram86_checked : box27689_10_gram86.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram85_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram86_run (by decide +kernel)

private def box27689_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram85_right.bind (run row27689Orientation.signs 6 0x75a375a1a187a17443719731))).map Grid.toRows)
private def box27689_10_gram87_run0 : Option (Grid 12) := box27689_10_gram87_run0Rows.map Grid.ofRows
private theorem box27689_10_gram87_run0_eq : (box27689_10_gram85_right.bind (run row27689Orientation.signs 6 0x75a375a1a187a17443719731)) = box27689_10_gram87_run0 := by decide +kernel

private theorem box27689_10_gram87_run : box27689_10_gram85_right.bind (run row27689Orientation.signs 6 0x75a375a1a187a17443719731) = box27689_10_gram87_run0 :=
  box27689_10_gram87_run0_eq

private def box27689_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram87_run0 0 0 3 7 (140631616471862) false).map Grid.toRows)
private def box27689_10_gram87_left : Option (Grid 12) := box27689_10_gram87_leftRows.map Grid.ofRows
private theorem box27689_10_gram87_left_eq : splitChild? row27689Orientation.signs box27689_10_gram87_run0 0 0 3 7 (140631616471862) false = box27689_10_gram87_left := by decide +kernel

private def box27689_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram87_run0 0 0 3 7 (140631616471862) true).map Grid.toRows)
private def box27689_10_gram87_right : Option (Grid 12) := box27689_10_gram87_rightRows.map Grid.ofRows
private theorem box27689_10_gram87_right_eq : splitChild? row27689Orientation.signs box27689_10_gram87_run0 0 0 3 7 (140631616471862) true = box27689_10_gram87_right := by decide +kernel

private def box27689_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram87_left.bind (run row27689Orientation.signs 31 0x9840b59795a380739571403132a0a94075a3a4539143a0434351a051705140515341503154a353715487a17575a38573537175a35043a4715471a38775a3))).map Grid.toRows)
private def box27689_10_gram88_run0 : Option (Grid 12) := box27689_10_gram88_run0Rows.map Grid.ofRows
private theorem box27689_10_gram88_run0_eq : (box27689_10_gram87_left.bind (run row27689Orientation.signs 31 0x9840b59795a380739571403132a0a94075a3a4539143a0434351a051705140515341503154a353715487a17575a38573537175a35043a4715471a38775a3)) = box27689_10_gram88_run0 := by decide +kernel

private theorem box27689_10_gram88_run : box27689_10_gram87_left.bind (run row27689Orientation.signs 31 0x9840b59795a380739571403132a0a94075a3a4539143a0434351a051705140515341503154a353715487a17575a38573537175a35043a4715471a38775a3) = box27689_10_gram88_run0 :=
  box27689_10_gram88_run0_eq

private def box27689_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram88_run0 0 0 1 7 (-35725651873971) false).map Grid.toRows)
private def box27689_10_gram88_left : Option (Grid 12) := box27689_10_gram88_leftRows.map Grid.ofRows
private theorem box27689_10_gram88_left_eq : splitChild? row27689Orientation.signs box27689_10_gram88_run0 0 0 1 7 (-35725651873971) false = box27689_10_gram88_left := by decide +kernel

private def box27689_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram88_run0 0 0 1 7 (-35725651873971) true).map Grid.toRows)
private def box27689_10_gram88_right : Option (Grid 12) := box27689_10_gram88_rightRows.map Grid.ofRows
private theorem box27689_10_gram88_right_eq : splitChild? row27689Orientation.signs box27689_10_gram88_run0 0 0 1 7 (-35725651873971) true = box27689_10_gram88_right := by decide +kernel

private def box27689_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram88_left.bind (run row27689Orientation.signs 32 0xb187b1766175b765b59376212180b3756175807495a381939843b562b281b5719571827152717051403176212180a94084a7b19752b6b27661a5b175807475a381939753a453a15398439143804376b2b571b27182714351a05170514051534154315031218084a7b197a187b17575a354a38273817380739753a4539143a0439043804353714371827132717051))).map Grid.toRows)
private def box27689_10_gram89_run0 : Option (Grid 12) := box27689_10_gram89_run0Rows.map Grid.ofRows
private theorem box27689_10_gram89_run0_eq : (box27689_10_gram88_left.bind (run row27689Orientation.signs 32 0xb187b1766175b765b59376212180b3756175807495a381939843b562b281b5719571827152717051403176212180a94084a7b19752b6b27661a5b175807475a381939753a453a15398439143804376b2b571b27182714351a05170514051534154315031218084a7b197a187b17575a354a38273817380739753a4539143a0439043804353714371827132717051)) = box27689_10_gram89_run0 := by decide +kernel

private def box27689_10_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram89_run0.bind (run row27689Orientation.signs 32 0xb187b1766175b765b59376212180b3756175807495a381939843b562b281b5719571827152717051403176212180a94084a7b19752b6b27661a5b175807475a381939753a453a153984391438043))).map Grid.toRows)
private def box27689_10_gram89_run32 : Option (Grid 12) := box27689_10_gram89_run32Rows.map Grid.ofRows
private theorem box27689_10_gram89_run32_eq : (box27689_10_gram89_run0.bind (run row27689Orientation.signs 32 0xb187b1766175b765b59376212180b3756175807495a381939843b562b281b5719571827152717051403176212180a94084a7b19752b6b27661a5b175807475a381939753a453a153984391438043)) = box27689_10_gram89_run32 := by decide +kernel

private def box27689_10_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram89_run32.bind (run row27689Orientation.signs 7 0xb187b1766175b765b59376212180))).map Grid.toRows)
private def box27689_10_gram89_run64 : Option (Grid 12) := box27689_10_gram89_run64Rows.map Grid.ofRows
private theorem box27689_10_gram89_run64_eq : (box27689_10_gram89_run32.bind (run row27689Orientation.signs 7 0xb187b1766175b765b59376212180)) = box27689_10_gram89_run64 := by decide +kernel

private theorem box27689_10_gram89_run : box27689_10_gram88_left.bind (run row27689Orientation.signs 71 0xb187b1766175b765b59376212180b3756175807495a381939843b562b281b5719571827152717051403176212180a94084a7b19752b6b27661a5b175807475a381939753a453a15398439143804376b2b571b27182714351a05170514051534154315031218084a7b197a187b17575a354a38273817380739753a4539143a0439043804353714371827132717051) = box27689_10_gram89_run64 :=
  run_from_eq row27689Orientation.signs 32 39 0xb187b1766175b765b59376212180b3756175807495a381939843b562b281b5719571827152717051403176212180a94084a7b19752b6b27661a5b175807475a381939753a453a15398439143804376b2b571b27182714351a05170514051534154315031218084a7b197a187b17575a354a38273817380739753a4539143a0439043804353714371827132717051 box27689_10_gram89_run0_eq (run_from_eq row27689Orientation.signs 32 7 0xb187b1766175b765b59376212180b3756175807495a381939843b562b281b5719571827152717051403176212180a94084a7b19752b6b27661a5b175807475a381939753a453a153984391438043 box27689_10_gram89_run32_eq (box27689_10_gram89_run64_eq))

def box27689_10_gram89 : Tree 12 := .close 71 0xb187b1766175b765b59376212180b3756175807495a381939843b562b281b5719571827152717051403176212180a94084a7b19752b6b27661a5b175807475a381939753a453a15398439143804376b2b571b27182714351a05170514051534154315031218084a7b197a187b17575a354a38273817380739753a4539143a0439043804353714371827132717051
private theorem box27689_10_gram89_checked : box27689_10_gram89.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram89_run (by decide +kernel)

private def box27689_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram88_right.bind (run row27689Orientation.signs 6 0x803181748074817370517541))).map Grid.toRows)
private def box27689_10_gram90_run0 : Option (Grid 12) := box27689_10_gram90_run0Rows.map Grid.ofRows
private theorem box27689_10_gram90_run0_eq : (box27689_10_gram88_right.bind (run row27689Orientation.signs 6 0x803181748074817370517541)) = box27689_10_gram90_run0 := by decide +kernel

private theorem box27689_10_gram90_run : box27689_10_gram88_right.bind (run row27689Orientation.signs 6 0x803181748074817370517541) = box27689_10_gram90_run0 :=
  box27689_10_gram90_run0_eq

def box27689_10_gram90 : Tree 12 := .close 6 0x803181748074817370517541
private theorem box27689_10_gram90_checked : box27689_10_gram90.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram90_run (by decide +kernel)

def box27689_10_gram88 : Tree 12 := .split 31 0x9840b59795a380739571403132a0a94075a3a4539143a0434351a051705140515341503154a353715487a17575a38573537175a35043a4715471a38775a3 1 7 (-35725651873971) box27689_10_gram89 box27689_10_gram90
private theorem box27689_10_gram88_checked : box27689_10_gram88.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram87_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram88_run box27689_10_gram88_left_eq box27689_10_gram88_right_eq box27689_10_gram89_checked box27689_10_gram90_checked

private def box27689_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram87_right.bind (run row27689Orientation.signs 7 0x8753537175a885a775a385737531))).map Grid.toRows)
private def box27689_10_gram91_run0 : Option (Grid 12) := box27689_10_gram91_run0Rows.map Grid.ofRows
private theorem box27689_10_gram91_run0_eq : (box27689_10_gram87_right.bind (run row27689Orientation.signs 7 0x8753537175a885a775a385737531)) = box27689_10_gram91_run0 := by decide +kernel

private theorem box27689_10_gram91_run : box27689_10_gram87_right.bind (run row27689Orientation.signs 7 0x8753537175a885a775a385737531) = box27689_10_gram91_run0 :=
  box27689_10_gram91_run0_eq

def box27689_10_gram91 : Tree 12 := .close 7 0x8753537175a885a775a385737531
private theorem box27689_10_gram91_checked : box27689_10_gram91.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram87_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram91_run (by decide +kernel)

def box27689_10_gram87 : Tree 12 := .split 6 0x75a375a1a187a17443719731 3 7 (140631616471862) box27689_10_gram88 box27689_10_gram91
private theorem box27689_10_gram87_checked : box27689_10_gram87.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram85_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram87_run box27689_10_gram87_left_eq box27689_10_gram87_right_eq box27689_10_gram88_checked box27689_10_gram91_checked

def box27689_10_gram85 : Tree 12 := .split 2 0xa3878073 1 7 (-47045584883691) box27689_10_gram86 box27689_10_gram87
private theorem box27689_10_gram85_checked : box27689_10_gram85.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram85_run box27689_10_gram85_left_eq box27689_10_gram85_right_eq box27689_10_gram86_checked box27689_10_gram87_checked

private def box27689_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram84_right.bind (run row27689Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27689_10_gram92_run0 : Option (Grid 12) := box27689_10_gram92_run0Rows.map Grid.ofRows
private theorem box27689_10_gram92_run0_eq : (box27689_10_gram84_right.bind (run row27689Orientation.signs 1 0x7043)) = box27689_10_gram92_run0 := by decide +kernel

private theorem box27689_10_gram92_run : box27689_10_gram84_right.bind (run row27689Orientation.signs 1 0x7043) = box27689_10_gram92_run0 :=
  box27689_10_gram92_run0_eq

def box27689_10_gram92 : Tree 12 := .close 1 0x7043
private theorem box27689_10_gram92_checked : box27689_10_gram92.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram92_run (by decide +kernel)

def box27689_10_gram84 : Tree 12 := .split 0 0x0 3 7 (163038303686166) box27689_10_gram85 box27689_10_gram92
private theorem box27689_10_gram84_checked : box27689_10_gram84.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram82_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram84_run box27689_10_gram84_left_eq box27689_10_gram84_right_eq box27689_10_gram85_checked box27689_10_gram92_checked

def box27689_10_gram82 : Tree 12 := .split 0 0x0 1 7 (-69685450903132) box27689_10_gram83 box27689_10_gram84
theorem box27689_10_gram82_checked : box27689_10_gram82.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram82_run box27689_10_gram82_left_eq box27689_10_gram82_right_eq box27689_10_gram83_checked box27689_10_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
