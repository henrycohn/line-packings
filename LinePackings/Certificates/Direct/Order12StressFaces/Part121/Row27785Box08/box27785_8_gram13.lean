module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

/-! # Gram checks for row 27785 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram12_left.bind (run row27785Orientation.signs 14 0xa095a940a095b193405195415031b3845341a15454a3914350435431))).map Grid.toRows)
private def box27785_8_gram13_run0 : Option (Grid 12) := box27785_8_gram13_run0Rows.map Grid.ofRows
private theorem box27785_8_gram13_run0_eq : (box27785_8_gram12_left.bind (run row27785Orientation.signs 14 0xa095a940a095b193405195415031b3845341a15454a3914350435431)) = box27785_8_gram13_run0 := by decide +kernel

private theorem box27785_8_gram13_run : box27785_8_gram12_left.bind (run row27785Orientation.signs 14 0xa095a940a095b193405195415031b3845341a15454a3914350435431) = box27785_8_gram13_run0 :=
  box27785_8_gram13_run0_eq

private def box27785_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram13_run0 0 0 4 8 (-86499724861442) false).map Grid.toRows)
private def box27785_8_gram13_left : Option (Grid 12) := box27785_8_gram13_leftRows.map Grid.ofRows
private theorem box27785_8_gram13_left_eq : splitChild? row27785Orientation.signs box27785_8_gram13_run0 0 0 4 8 (-86499724861442) false = box27785_8_gram13_left := by decide +kernel

private def box27785_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram13_run0 0 0 4 8 (-86499724861442) true).map Grid.toRows)
private def box27785_8_gram13_right : Option (Grid 12) := box27785_8_gram13_rightRows.map Grid.ofRows
private theorem box27785_8_gram13_right_eq : splitChild? row27785Orientation.signs box27785_8_gram13_run0 0 0 4 8 (-86499724861442) true = box27785_8_gram13_right := by decide +kernel

private def box27785_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram13_left.bind (run row27785Orientation.signs 4 0xb08385a48043b481))).map Grid.toRows)
private def box27785_8_gram14_run0 : Option (Grid 12) := box27785_8_gram14_run0Rows.map Grid.ofRows
private theorem box27785_8_gram14_run0_eq : (box27785_8_gram13_left.bind (run row27785Orientation.signs 4 0xb08385a48043b481)) = box27785_8_gram14_run0 := by decide +kernel

private theorem box27785_8_gram14_run : box27785_8_gram13_left.bind (run row27785Orientation.signs 4 0xb08385a48043b481) = box27785_8_gram14_run0 :=
  box27785_8_gram14_run0_eq

private def box27785_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram14_run0 0 0 3 4 (69188481141595) false).map Grid.toRows)
private def box27785_8_gram14_left : Option (Grid 12) := box27785_8_gram14_leftRows.map Grid.ofRows
private theorem box27785_8_gram14_left_eq : splitChild? row27785Orientation.signs box27785_8_gram14_run0 0 0 3 4 (69188481141595) false = box27785_8_gram14_left := by decide +kernel

private def box27785_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram14_run0 0 0 3 4 (69188481141595) true).map Grid.toRows)
private def box27785_8_gram14_right : Option (Grid 12) := box27785_8_gram14_rightRows.map Grid.ofRows
private theorem box27785_8_gram14_right_eq : splitChild? row27785Orientation.signs box27785_8_gram14_run0 0 0 3 4 (69188481141595) true = box27785_8_gram14_right := by decide +kernel

private def box27785_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram14_left.bind (run row27785Orientation.signs 3 0x548385435431))).map Grid.toRows)
private def box27785_8_gram15_run0 : Option (Grid 12) := box27785_8_gram15_run0Rows.map Grid.ofRows
private theorem box27785_8_gram15_run0_eq : (box27785_8_gram14_left.bind (run row27785Orientation.signs 3 0x548385435431)) = box27785_8_gram15_run0 := by decide +kernel

private theorem box27785_8_gram15_run : box27785_8_gram14_left.bind (run row27785Orientation.signs 3 0x548385435431) = box27785_8_gram15_run0 :=
  box27785_8_gram15_run0_eq

def box27785_8_gram15 : Tree 12 := .close 3 0x548385435431
private theorem box27785_8_gram15_checked : box27785_8_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram15_run (by decide +kernel)

private def box27785_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram14_right.bind (run row27785Orientation.signs 19 0xa09580a4a940a095a940a09554a3b193b043a0439541b490b384a384b0849143904380434031))).map Grid.toRows)
private def box27785_8_gram16_run0 : Option (Grid 12) := box27785_8_gram16_run0Rows.map Grid.ofRows
private theorem box27785_8_gram16_run0_eq : (box27785_8_gram14_right.bind (run row27785Orientation.signs 19 0xa09580a4a940a095a940a09554a3b193b043a0439541b490b384a384b0849143904380434031)) = box27785_8_gram16_run0 := by decide +kernel

private theorem box27785_8_gram16_run : box27785_8_gram14_right.bind (run row27785Orientation.signs 19 0xa09580a4a940a095a940a09554a3b193b043a0439541b490b384a384b0849143904380434031) = box27785_8_gram16_run0 :=
  box27785_8_gram16_run0_eq

private def box27785_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram16_run0 0 0 4 8 (-97211173272000) false).map Grid.toRows)
private def box27785_8_gram16_left : Option (Grid 12) := box27785_8_gram16_leftRows.map Grid.ofRows
private theorem box27785_8_gram16_left_eq : splitChild? row27785Orientation.signs box27785_8_gram16_run0 0 0 4 8 (-97211173272000) false = box27785_8_gram16_left := by decide +kernel

private def box27785_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram16_run0 0 0 4 8 (-97211173272000) true).map Grid.toRows)
private def box27785_8_gram16_right : Option (Grid 12) := box27785_8_gram16_rightRows.map Grid.ofRows
private theorem box27785_8_gram16_right_eq : splitChild? row27785Orientation.signs box27785_8_gram16_run0 0 0 4 8 (-97211173272000) true = box27785_8_gram16_right := by decide +kernel

private def box27785_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram16_left.bind (run row27785Orientation.signs 32 0x431040b6648585a45483b083805385438043607286b176b1867164515341b490b7a8ba85617585a475a471a480a470a4b084ba74a154a05454a3b193b5838543b043a043b781b5715341b49054a861a585a475a471a480a4a784b384a384b184a184b0848543b043b490))).map Grid.toRows)
private def box27785_8_gram17_run0 : Option (Grid 12) := box27785_8_gram17_run0Rows.map Grid.ofRows
private theorem box27785_8_gram17_run0_eq : (box27785_8_gram16_left.bind (run row27785Orientation.signs 32 0x431040b6648585a45483b083805385438043607286b176b1867164515341b490b7a8ba85617585a475a471a480a470a4b084ba74a154a05454a3b193b5838543b043a043b781b5715341b49054a861a585a475a471a480a4a784b384a384b184a184b0848543b043b490)) = box27785_8_gram17_run0 := by decide +kernel

private def box27785_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram17_run0.bind (run row27785Orientation.signs 21 0x431040b6648585a45483b083805385438043607286b176b1867164515341b490b7a8ba85617585a475a4))).map Grid.toRows)
private def box27785_8_gram17_run32 : Option (Grid 12) := box27785_8_gram17_run32Rows.map Grid.ofRows
private theorem box27785_8_gram17_run32_eq : (box27785_8_gram17_run0.bind (run row27785Orientation.signs 21 0x431040b6648585a45483b083805385438043607286b176b1867164515341b490b7a8ba85617585a475a4)) = box27785_8_gram17_run32 := by decide +kernel

private theorem box27785_8_gram17_run : box27785_8_gram16_left.bind (run row27785Orientation.signs 53 0x431040b6648585a45483b083805385438043607286b176b1867164515341b490b7a8ba85617585a475a471a480a470a4b084ba74a154a05454a3b193b5838543b043a043b781b5715341b49054a861a585a475a471a480a4a784b384a384b184a184b0848543b043b490) = box27785_8_gram17_run32 :=
  run_from_eq row27785Orientation.signs 32 21 0x431040b6648585a45483b083805385438043607286b176b1867164515341b490b7a8ba85617585a475a471a480a470a4b084ba74a154a05454a3b193b5838543b043a043b781b5715341b49054a861a585a475a471a480a4a784b384a384b184a184b0848543b043b490 box27785_8_gram17_run0_eq (box27785_8_gram17_run32_eq)

def box27785_8_gram17 : Tree 12 := .close 53 0x431040b6648585a45483b083805385438043607286b176b1867164515341b490b7a8ba85617585a475a471a480a470a4b084ba74a154a05454a3b193b5838543b043a043b781b5715341b49054a861a585a475a471a480a4a784b384a384b184a184b0848543b043b490
private theorem box27785_8_gram17_checked : box27785_8_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram17_run (by decide +kernel)

private def box27785_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram16_right.bind (run row27785Orientation.signs 21 0xb76575a47584b583548376212180827061a5a68585a471a480a470a4a784a184a1545483854381438043))).map Grid.toRows)
private def box27785_8_gram18_run0 : Option (Grid 12) := box27785_8_gram18_run0Rows.map Grid.ofRows
private theorem box27785_8_gram18_run0_eq : (box27785_8_gram16_right.bind (run row27785Orientation.signs 21 0xb76575a47584b583548376212180827061a5a68585a471a480a470a4a784a184a1545483854381438043)) = box27785_8_gram18_run0 := by decide +kernel

private theorem box27785_8_gram18_run : box27785_8_gram16_right.bind (run row27785Orientation.signs 21 0xb76575a47584b583548376212180827061a5a68585a471a480a470a4a784a184a1545483854381438043) = box27785_8_gram18_run0 :=
  box27785_8_gram18_run0_eq

def box27785_8_gram18 : Tree 12 := .close 21 0xb76575a47584b583548376212180827061a5a68585a471a480a470a4a784a184a1545483854381438043
private theorem box27785_8_gram18_checked : box27785_8_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram18_run (by decide +kernel)

def box27785_8_gram16 : Tree 12 := .split 19 0xa09580a4a940a095a940a09554a3b193b043a0439541b490b384a384b0849143904380434031 4 8 (-97211173272000) box27785_8_gram17 box27785_8_gram18
private theorem box27785_8_gram16_checked : box27785_8_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram16_run box27785_8_gram16_left_eq box27785_8_gram16_right_eq box27785_8_gram17_checked box27785_8_gram18_checked

def box27785_8_gram14 : Tree 12 := .split 4 0xb08385a48043b481 3 4 (69188481141595) box27785_8_gram15 box27785_8_gram16
private theorem box27785_8_gram14_checked : box27785_8_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram14_run box27785_8_gram14_left_eq box27785_8_gram14_right_eq box27785_8_gram15_checked box27785_8_gram16_checked

private def box27785_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram13_right.bind (run row27785Orientation.signs 21 0x827121808271218082712180521071a4a1848193809398538270984085a480a470a4a784b184a0848043))).map Grid.toRows)
private def box27785_8_gram19_run0 : Option (Grid 12) := box27785_8_gram19_run0Rows.map Grid.ofRows
private theorem box27785_8_gram19_run0_eq : (box27785_8_gram13_right.bind (run row27785Orientation.signs 21 0x827121808271218082712180521071a4a1848193809398538270984085a480a470a4a784b184a0848043)) = box27785_8_gram19_run0 := by decide +kernel

private theorem box27785_8_gram19_run : box27785_8_gram13_right.bind (run row27785Orientation.signs 21 0x827121808271218082712180521071a4a1848193809398538270984085a480a470a4a784b184a0848043) = box27785_8_gram19_run0 :=
  box27785_8_gram19_run0_eq

private def box27785_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram19_run0 0 0 3 4 (69188481141595) false).map Grid.toRows)
private def box27785_8_gram19_left : Option (Grid 12) := box27785_8_gram19_leftRows.map Grid.ofRows
private theorem box27785_8_gram19_left_eq : splitChild? row27785Orientation.signs box27785_8_gram19_run0 0 0 3 4 (69188481141595) false = box27785_8_gram19_left := by decide +kernel

private def box27785_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram19_run0 0 0 3 4 (69188481141595) true).map Grid.toRows)
private def box27785_8_gram19_right : Option (Grid 12) := box27785_8_gram19_rightRows.map Grid.ofRows
private theorem box27785_8_gram19_right_eq : splitChild? row27785Orientation.signs box27785_8_gram19_run0 0 0 3 4 (69188481141595) true = box27785_8_gram19_right := by decide +kernel

private def box27785_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram19_left.bind (run row27785Orientation.signs 3 0x548385435431))).map Grid.toRows)
private def box27785_8_gram20_run0 : Option (Grid 12) := box27785_8_gram20_run0Rows.map Grid.ofRows
private theorem box27785_8_gram20_run0_eq : (box27785_8_gram19_left.bind (run row27785Orientation.signs 3 0x548385435431)) = box27785_8_gram20_run0 := by decide +kernel

private theorem box27785_8_gram20_run : box27785_8_gram19_left.bind (run row27785Orientation.signs 3 0x548385435431) = box27785_8_gram20_run0 :=
  box27785_8_gram20_run0_eq

def box27785_8_gram20 : Tree 12 := .close 3 0x548385435431
private theorem box27785_8_gram20_checked : box27785_8_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram20_run (by decide +kernel)

private def box27785_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram19_right.bind (run row27785Orientation.signs 32 0xb187b176b765b59381939853b562b281827152719541534176217521218052b6b276b176617585a475a471a480a47584a154a05454a3b593b19381939853b281827195417621218061a5b384a384a18481939843854391438043827140312180))).map Grid.toRows)
private def box27785_8_gram21_run0 : Option (Grid 12) := box27785_8_gram21_run0Rows.map Grid.ofRows
private theorem box27785_8_gram21_run0_eq : (box27785_8_gram19_right.bind (run row27785Orientation.signs 32 0xb187b176b765b59381939853b562b281827152719541534176217521218052b6b276b176617585a475a471a480a47584a154a05454a3b593b19381939853b281827195417621218061a5b384a384a18481939843854391438043827140312180)) = box27785_8_gram21_run0 := by decide +kernel

private def box27785_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram21_run0.bind (run row27785Orientation.signs 16 0xb187b176b765b59381939853b562b281827152719541534176217521218052b6))).map Grid.toRows)
private def box27785_8_gram21_run32 : Option (Grid 12) := box27785_8_gram21_run32Rows.map Grid.ofRows
private theorem box27785_8_gram21_run32_eq : (box27785_8_gram21_run0.bind (run row27785Orientation.signs 16 0xb187b176b765b59381939853b562b281827152719541534176217521218052b6)) = box27785_8_gram21_run32 := by decide +kernel

private theorem box27785_8_gram21_run : box27785_8_gram19_right.bind (run row27785Orientation.signs 48 0xb187b176b765b59381939853b562b281827152719541534176217521218052b6b276b176617585a475a471a480a47584a154a05454a3b593b19381939853b281827195417621218061a5b384a384a18481939843854391438043827140312180) = box27785_8_gram21_run32 :=
  run_from_eq row27785Orientation.signs 32 16 0xb187b176b765b59381939853b562b281827152719541534176217521218052b6b276b176617585a475a471a480a47584a154a05454a3b593b19381939853b281827195417621218061a5b384a384a18481939843854391438043827140312180 box27785_8_gram21_run0_eq (box27785_8_gram21_run32_eq)

def box27785_8_gram21 : Tree 12 := .close 48 0xb187b176b765b59381939853b562b281827152719541534176217521218052b6b276b176617585a475a471a480a47584a154a05454a3b593b19381939853b281827195417621218061a5b384a384a18481939843854391438043827140312180
private theorem box27785_8_gram21_checked : box27785_8_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram21_run (by decide +kernel)

def box27785_8_gram19 : Tree 12 := .split 21 0x827121808271218082712180521071a4a1848193809398538270984085a480a470a4a784b184a0848043 3 4 (69188481141595) box27785_8_gram20 box27785_8_gram21
private theorem box27785_8_gram19_checked : box27785_8_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram19_run box27785_8_gram19_left_eq box27785_8_gram19_right_eq box27785_8_gram20_checked box27785_8_gram21_checked

def box27785_8_gram13 : Tree 12 := .split 14 0xa095a940a095b193405195415031b3845341a15454a3914350435431 4 8 (-86499724861442) box27785_8_gram14 box27785_8_gram19
theorem box27785_8_gram13_checked : box27785_8_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram13_run box27785_8_gram13_left_eq box27785_8_gram13_right_eq box27785_8_gram14_checked box27785_8_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
