module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.Bounds

/-! # Gram checks for row 26397 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_12_gram47_run : box26397_12_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram23_right

private def box26397_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram23_right 0 0 2 4 (-138434504506736) false).map Grid.toRows)
private def box26397_12_gram47_left : Option (Grid 12) := box26397_12_gram47_leftRows.map Grid.ofRows
private theorem box26397_12_gram47_left_eq : splitChild? row26397Orientation.signs box26397_12_gram23_right 0 0 2 4 (-138434504506736) false = box26397_12_gram47_left := by decide +kernel

private def box26397_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram23_right 0 0 2 4 (-138434504506736) true).map Grid.toRows)
private def box26397_12_gram47_right : Option (Grid 12) := box26397_12_gram47_rightRows.map Grid.ofRows
private theorem box26397_12_gram47_right_eq : splitChild? row26397Orientation.signs box26397_12_gram23_right 0 0 2 4 (-138434504506736) true = box26397_12_gram47_right := by decide +kernel

private def box26397_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram47_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_12_gram48_run0 : Option (Grid 12) := box26397_12_gram48_run0Rows.map Grid.ofRows
private theorem box26397_12_gram48_run0_eq : (box26397_12_gram47_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_12_gram48_run0 := by decide +kernel

private theorem box26397_12_gram48_run : box26397_12_gram47_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_12_gram48_run0 :=
  box26397_12_gram48_run0_eq

def box26397_12_gram48 : Tree 12 := .close 1 0x4120
private theorem box26397_12_gram48_checked : box26397_12_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram48_run (by decide +kernel)

private theorem box26397_12_gram49_run : box26397_12_gram47_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram47_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram47_right

private def box26397_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram47_right 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box26397_12_gram49_left : Option (Grid 12) := box26397_12_gram49_leftRows.map Grid.ofRows
private theorem box26397_12_gram49_left_eq : splitChild? row26397Orientation.signs box26397_12_gram47_right 0 0 4 7 (-49338460039981) false = box26397_12_gram49_left := by decide +kernel

private def box26397_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram47_right 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box26397_12_gram49_right : Option (Grid 12) := box26397_12_gram49_rightRows.map Grid.ofRows
private theorem box26397_12_gram49_right_eq : splitChild? row26397Orientation.signs box26397_12_gram47_right 0 0 4 7 (-49338460039981) true = box26397_12_gram49_right := by decide +kernel

private theorem box26397_12_gram50_run : box26397_12_gram49_left.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram49_left :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram49_left

private def box26397_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram49_left 0 0 2 4 (-122182428553712) false).map Grid.toRows)
private def box26397_12_gram50_left : Option (Grid 12) := box26397_12_gram50_leftRows.map Grid.ofRows
private theorem box26397_12_gram50_left_eq : splitChild? row26397Orientation.signs box26397_12_gram49_left 0 0 2 4 (-122182428553712) false = box26397_12_gram50_left := by decide +kernel

private def box26397_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram49_left 0 0 2 4 (-122182428553712) true).map Grid.toRows)
private def box26397_12_gram50_right : Option (Grid 12) := box26397_12_gram50_rightRows.map Grid.ofRows
private theorem box26397_12_gram50_right_eq : splitChild? row26397Orientation.signs box26397_12_gram49_left 0 0 2 4 (-122182428553712) true = box26397_12_gram50_right := by decide +kernel

private def box26397_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram50_left.bind (run row26397Orientation.signs 7 0xb964b47696747642704232402140))).map Grid.toRows)
private def box26397_12_gram51_run0 : Option (Grid 12) := box26397_12_gram51_run0Rows.map Grid.ofRows
private theorem box26397_12_gram51_run0_eq : (box26397_12_gram50_left.bind (run row26397Orientation.signs 7 0xb964b47696747642704232402140)) = box26397_12_gram51_run0 := by decide +kernel

private theorem box26397_12_gram51_run : box26397_12_gram50_left.bind (run row26397Orientation.signs 7 0xb964b47696747642704232402140) = box26397_12_gram51_run0 :=
  box26397_12_gram51_run0_eq

private def box26397_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram51_run0 0 0 4 7 (-60713609317743) false).map Grid.toRows)
private def box26397_12_gram51_left : Option (Grid 12) := box26397_12_gram51_leftRows.map Grid.ofRows
private theorem box26397_12_gram51_left_eq : splitChild? row26397Orientation.signs box26397_12_gram51_run0 0 0 4 7 (-60713609317743) false = box26397_12_gram51_left := by decide +kernel

private def box26397_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram51_run0 0 0 4 7 (-60713609317743) true).map Grid.toRows)
private def box26397_12_gram51_right : Option (Grid 12) := box26397_12_gram51_rightRows.map Grid.ofRows
private theorem box26397_12_gram51_right_eq : splitChild? row26397Orientation.signs box26397_12_gram51_run0 0 0 4 7 (-60713609317743) true = box26397_12_gram51_right := by decide +kernel

private def box26397_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram51_left.bind (run row26397Orientation.signs 14 0xa697a7937194b07490747364b04390729132b4766394967492747642))).map Grid.toRows)
private def box26397_12_gram52_run0 : Option (Grid 12) := box26397_12_gram52_run0Rows.map Grid.ofRows
private theorem box26397_12_gram52_run0_eq : (box26397_12_gram51_left.bind (run row26397Orientation.signs 14 0xa697a7937194b07490747364b04390729132b4766394967492747642)) = box26397_12_gram52_run0 := by decide +kernel

private theorem box26397_12_gram52_run : box26397_12_gram51_left.bind (run row26397Orientation.signs 14 0xa697a7937194b07490747364b04390729132b4766394967492747642) = box26397_12_gram52_run0 :=
  box26397_12_gram52_run0_eq

private def box26397_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram52_run0 0 0 2 4 (-130308466530224) false).map Grid.toRows)
private def box26397_12_gram52_left : Option (Grid 12) := box26397_12_gram52_leftRows.map Grid.ofRows
private theorem box26397_12_gram52_left_eq : splitChild? row26397Orientation.signs box26397_12_gram52_run0 0 0 2 4 (-130308466530224) false = box26397_12_gram52_left := by decide +kernel

private def box26397_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram52_run0 0 0 2 4 (-130308466530224) true).map Grid.toRows)
private def box26397_12_gram52_right : Option (Grid 12) := box26397_12_gram52_rightRows.map Grid.ofRows
private theorem box26397_12_gram52_right_eq : splitChild? row26397Orientation.signs box26397_12_gram52_run0 0 0 2 4 (-130308466530224) true = box26397_12_gram52_right := by decide +kernel

private def box26397_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram52_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_12_gram53_run0 : Option (Grid 12) := box26397_12_gram53_run0Rows.map Grid.ofRows
private theorem box26397_12_gram53_run0_eq : (box26397_12_gram52_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_12_gram53_run0 := by decide +kernel

private theorem box26397_12_gram53_run : box26397_12_gram52_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_12_gram53_run0 :=
  box26397_12_gram53_run0_eq

def box26397_12_gram53 : Tree 12 := .close 1 0x4120
private theorem box26397_12_gram53_checked : box26397_12_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram53_run (by decide +kernel)

private def box26397_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram52_right.bind (run row26397Orientation.signs 32 0xa2b1b2a1ba61b261ba51a621a6b8a297b176a1b561b5b1a5ba74b174a7b3a1328671a490b3407140a297b0747364a7b36593a293b043a042a4327132b3406340a297b4766394967492747364764270426042))).map Grid.toRows)
private def box26397_12_gram54_run0 : Option (Grid 12) := box26397_12_gram54_run0Rows.map Grid.ofRows
private theorem box26397_12_gram54_run0_eq : (box26397_12_gram52_right.bind (run row26397Orientation.signs 32 0xa2b1b2a1ba61b261ba51a621a6b8a297b176a1b561b5b1a5ba74b174a7b3a1328671a490b3407140a297b0747364a7b36593a293b043a042a4327132b3406340a297b4766394967492747364764270426042)) = box26397_12_gram54_run0 := by decide +kernel

private def box26397_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram54_run0.bind (run row26397Orientation.signs 9 0xa2b1b2a1ba61b261ba51a621a6b8a297b176))).map Grid.toRows)
private def box26397_12_gram54_run32 : Option (Grid 12) := box26397_12_gram54_run32Rows.map Grid.ofRows
private theorem box26397_12_gram54_run32_eq : (box26397_12_gram54_run0.bind (run row26397Orientation.signs 9 0xa2b1b2a1ba61b261ba51a621a6b8a297b176)) = box26397_12_gram54_run32 := by decide +kernel

private theorem box26397_12_gram54_run : box26397_12_gram52_right.bind (run row26397Orientation.signs 41 0xa2b1b2a1ba61b261ba51a621a6b8a297b176a1b561b5b1a5ba74b174a7b3a1328671a490b3407140a297b0747364a7b36593a293b043a042a4327132b3406340a297b4766394967492747364764270426042) = box26397_12_gram54_run32 :=
  run_from_eq row26397Orientation.signs 32 9 0xa2b1b2a1ba61b261ba51a621a6b8a297b176a1b561b5b1a5ba74b174a7b3a1328671a490b3407140a297b0747364a7b36593a293b043a042a4327132b3406340a297b4766394967492747364764270426042 box26397_12_gram54_run0_eq (box26397_12_gram54_run32_eq)

def box26397_12_gram54 : Tree 12 := .close 41 0xa2b1b2a1ba61b261ba51a621a6b8a297b176a1b561b5b1a5ba74b174a7b3a1328671a490b3407140a297b0747364a7b36593a293b043a042a4327132b3406340a297b4766394967492747364764270426042
private theorem box26397_12_gram54_checked : box26397_12_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram54_run (by decide +kernel)

def box26397_12_gram52 : Tree 12 := .split 14 0xa697a7937194b07490747364b04390729132b4766394967492747642 2 4 (-130308466530224) box26397_12_gram53 box26397_12_gram54
private theorem box26397_12_gram52_checked : box26397_12_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram52_run box26397_12_gram52_left_eq box26397_12_gram52_right_eq box26397_12_gram53_checked box26397_12_gram54_checked

private def box26397_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram51_right.bind (run row26397Orientation.signs 19 0xa1328132a2978297a7b3b34098b7b9749874b0747364a293b043b976b4766394967492747642))).map Grid.toRows)
private def box26397_12_gram55_run0 : Option (Grid 12) := box26397_12_gram55_run0Rows.map Grid.ofRows
private theorem box26397_12_gram55_run0_eq : (box26397_12_gram51_right.bind (run row26397Orientation.signs 19 0xa1328132a2978297a7b3b34098b7b9749874b0747364a293b043b976b4766394967492747642)) = box26397_12_gram55_run0 := by decide +kernel

private theorem box26397_12_gram55_run : box26397_12_gram51_right.bind (run row26397Orientation.signs 19 0xa1328132a2978297a7b3b34098b7b9749874b0747364a293b043b976b4766394967492747642) = box26397_12_gram55_run0 :=
  box26397_12_gram55_run0_eq

private def box26397_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram55_run0 0 0 2 4 (-130308466530224) false).map Grid.toRows)
private def box26397_12_gram55_left : Option (Grid 12) := box26397_12_gram55_leftRows.map Grid.ofRows
private theorem box26397_12_gram55_left_eq : splitChild? row26397Orientation.signs box26397_12_gram55_run0 0 0 2 4 (-130308466530224) false = box26397_12_gram55_left := by decide +kernel

private def box26397_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram55_run0 0 0 2 4 (-130308466530224) true).map Grid.toRows)
private def box26397_12_gram55_right : Option (Grid 12) := box26397_12_gram55_rightRows.map Grid.ofRows
private theorem box26397_12_gram55_right_eq : splitChild? row26397Orientation.signs box26397_12_gram55_run0 0 0 2 4 (-130308466530224) true = box26397_12_gram55_right := by decide +kernel

private def box26397_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram55_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_12_gram56_run0 : Option (Grid 12) := box26397_12_gram56_run0Rows.map Grid.ofRows
private theorem box26397_12_gram56_run0_eq : (box26397_12_gram55_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_12_gram56_run0 := by decide +kernel

private theorem box26397_12_gram56_run : box26397_12_gram55_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_12_gram56_run0 :=
  box26397_12_gram56_run0_eq

def box26397_12_gram56 : Tree 12 := .close 1 0x4120
private theorem box26397_12_gram56_checked : box26397_12_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram56_run (by decide +kernel)

private def box26397_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram55_right.bind (run row26397Orientation.signs 32 0xa18771b6a1b5b1a5ba93a132a761a261ba51b340a6b8ba97a697a297a1b5b1a5b974b1746174b074a7b3b043a1328132ba818671b340b14071407130a2978297b47692747364764271427042))).map Grid.toRows)
private def box26397_12_gram57_run0 : Option (Grid 12) := box26397_12_gram57_run0Rows.map Grid.ofRows
private theorem box26397_12_gram57_run0_eq : (box26397_12_gram55_right.bind (run row26397Orientation.signs 32 0xa18771b6a1b5b1a5ba93a132a761a261ba51b340a6b8ba97a697a297a1b5b1a5b974b1746174b074a7b3b043a1328132ba818671b340b14071407130a2978297b47692747364764271427042)) = box26397_12_gram57_run0 := by decide +kernel

private def box26397_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram57_run0.bind (run row26397Orientation.signs 6 0xa18771b6a1b5b1a5ba93a132))).map Grid.toRows)
private def box26397_12_gram57_run32 : Option (Grid 12) := box26397_12_gram57_run32Rows.map Grid.ofRows
private theorem box26397_12_gram57_run32_eq : (box26397_12_gram57_run0.bind (run row26397Orientation.signs 6 0xa18771b6a1b5b1a5ba93a132)) = box26397_12_gram57_run32 := by decide +kernel

private theorem box26397_12_gram57_run : box26397_12_gram55_right.bind (run row26397Orientation.signs 38 0xa18771b6a1b5b1a5ba93a132a761a261ba51b340a6b8ba97a697a297a1b5b1a5b974b1746174b074a7b3b043a1328132ba818671b340b14071407130a2978297b47692747364764271427042) = box26397_12_gram57_run32 :=
  run_from_eq row26397Orientation.signs 32 6 0xa18771b6a1b5b1a5ba93a132a761a261ba51b340a6b8ba97a697a297a1b5b1a5b974b1746174b074a7b3b043a1328132ba818671b340b14071407130a2978297b47692747364764271427042 box26397_12_gram57_run0_eq (box26397_12_gram57_run32_eq)

def box26397_12_gram57 : Tree 12 := .close 38 0xa18771b6a1b5b1a5ba93a132a761a261ba51b340a6b8ba97a697a297a1b5b1a5b974b1746174b074a7b3b043a1328132ba818671b340b14071407130a2978297b47692747364764271427042
private theorem box26397_12_gram57_checked : box26397_12_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram57_run (by decide +kernel)

def box26397_12_gram55 : Tree 12 := .split 19 0xa1328132a2978297a7b3b34098b7b9749874b0747364a293b043b976b4766394967492747642 2 4 (-130308466530224) box26397_12_gram56 box26397_12_gram57
private theorem box26397_12_gram55_checked : box26397_12_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram55_run box26397_12_gram55_left_eq box26397_12_gram55_right_eq box26397_12_gram56_checked box26397_12_gram57_checked

def box26397_12_gram51 : Tree 12 := .split 7 0xb964b47696747642704232402140 4 7 (-60713609317743) box26397_12_gram52 box26397_12_gram55
private theorem box26397_12_gram51_checked : box26397_12_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram51_run box26397_12_gram51_left_eq box26397_12_gram51_right_eq box26397_12_gram52_checked box26397_12_gram55_checked

private theorem box26397_12_gram58_run : box26397_12_gram50_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram50_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram50_right

private def box26397_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram50_right 0 0 4 7 (-60713609317743) false).map Grid.toRows)
private def box26397_12_gram58_left : Option (Grid 12) := box26397_12_gram58_leftRows.map Grid.ofRows
private theorem box26397_12_gram58_left_eq : splitChild? row26397Orientation.signs box26397_12_gram50_right 0 0 4 7 (-60713609317743) false = box26397_12_gram58_left := by decide +kernel

private def box26397_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram50_right 0 0 4 7 (-60713609317743) true).map Grid.toRows)
private def box26397_12_gram58_right : Option (Grid 12) := box26397_12_gram58_rightRows.map Grid.ofRows
private theorem box26397_12_gram58_right_eq : splitChild? row26397Orientation.signs box26397_12_gram50_right 0 0 4 7 (-60713609317743) true = box26397_12_gram58_right := by decide +kernel

private def box26397_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram58_left.bind (run row26397Orientation.signs 4 0xb964b47696747642))).map Grid.toRows)
private def box26397_12_gram59_run0 : Option (Grid 12) := box26397_12_gram59_run0Rows.map Grid.ofRows
private theorem box26397_12_gram59_run0_eq : (box26397_12_gram58_left.bind (run row26397Orientation.signs 4 0xb964b47696747642)) = box26397_12_gram59_run0 := by decide +kernel

private theorem box26397_12_gram59_run : box26397_12_gram58_left.bind (run row26397Orientation.signs 4 0xb964b47696747642) = box26397_12_gram59_run0 :=
  box26397_12_gram59_run0_eq

private def box26397_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram59_run0 0 0 2 4 (-114056390577200) false).map Grid.toRows)
private def box26397_12_gram59_left : Option (Grid 12) := box26397_12_gram59_leftRows.map Grid.ofRows
private theorem box26397_12_gram59_left_eq : splitChild? row26397Orientation.signs box26397_12_gram59_run0 0 0 2 4 (-114056390577200) false = box26397_12_gram59_left := by decide +kernel

private def box26397_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram59_run0 0 0 2 4 (-114056390577200) true).map Grid.toRows)
private def box26397_12_gram59_right : Option (Grid 12) := box26397_12_gram59_rightRows.map Grid.ofRows
private theorem box26397_12_gram59_right_eq : splitChild? row26397Orientation.signs box26397_12_gram59_run0 0 0 2 4 (-114056390577200) true = box26397_12_gram59_right := by decide +kernel

private def box26397_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram59_left.bind (run row26397Orientation.signs 18 0xa697a7b39041b34091409130b07490747364b0439072b476639492747642704232402140))).map Grid.toRows)
private def box26397_12_gram60_run0 : Option (Grid 12) := box26397_12_gram60_run0Rows.map Grid.ofRows
private theorem box26397_12_gram60_run0_eq : (box26397_12_gram59_left.bind (run row26397Orientation.signs 18 0xa697a7b39041b34091409130b07490747364b0439072b476639492747642704232402140)) = box26397_12_gram60_run0 := by decide +kernel

private theorem box26397_12_gram60_run : box26397_12_gram59_left.bind (run row26397Orientation.signs 18 0xa697a7b39041b34091409130b07490747364b0439072b476639492747642704232402140) = box26397_12_gram60_run0 :=
  box26397_12_gram60_run0_eq

private def box26397_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram60_run0 0 0 4 7 (-66401183956624) false).map Grid.toRows)
private def box26397_12_gram60_left : Option (Grid 12) := box26397_12_gram60_leftRows.map Grid.ofRows
private theorem box26397_12_gram60_left_eq : splitChild? row26397Orientation.signs box26397_12_gram60_run0 0 0 4 7 (-66401183956624) false = box26397_12_gram60_left := by decide +kernel

private def box26397_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram60_run0 0 0 4 7 (-66401183956624) true).map Grid.toRows)
private def box26397_12_gram60_right : Option (Grid 12) := box26397_12_gram60_rightRows.map Grid.ofRows
private theorem box26397_12_gram60_right_eq : splitChild? row26397Orientation.signs box26397_12_gram60_run0 0 0 4 7 (-66401183956624) true = box26397_12_gram60_right := by decide +kernel

private def box26397_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram60_left.bind (run row26397Orientation.signs 32 0x32a1a281a261a6b8a2978297a1b5b1746174a7b3ba93a1328671b340b9a898b7ba97a297b3877194b97498746174b0747364a7b3a293ba73914084b7b47663947194219496749274907473647642))).map Grid.toRows)
private def box26397_12_gram61_run0 : Option (Grid 12) := box26397_12_gram61_run0Rows.map Grid.ofRows
private theorem box26397_12_gram61_run0_eq : (box26397_12_gram60_left.bind (run row26397Orientation.signs 32 0x32a1a281a261a6b8a2978297a1b5b1746174a7b3ba93a1328671b340b9a898b7ba97a297b3877194b97498746174b0747364a7b3a293ba73914084b7b47663947194219496749274907473647642)) = box26397_12_gram61_run0 := by decide +kernel

private def box26397_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram61_run0.bind (run row26397Orientation.signs 7 0x32a1a281a261a6b8a2978297a1b5))).map Grid.toRows)
private def box26397_12_gram61_run32 : Option (Grid 12) := box26397_12_gram61_run32Rows.map Grid.ofRows
private theorem box26397_12_gram61_run32_eq : (box26397_12_gram61_run0.bind (run row26397Orientation.signs 7 0x32a1a281a261a6b8a2978297a1b5)) = box26397_12_gram61_run32 := by decide +kernel

private theorem box26397_12_gram61_run : box26397_12_gram60_left.bind (run row26397Orientation.signs 39 0x32a1a281a261a6b8a2978297a1b5b1746174a7b3ba93a1328671b340b9a898b7ba97a297b3877194b97498746174b0747364a7b3a293ba73914084b7b47663947194219496749274907473647642) = box26397_12_gram61_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0x32a1a281a261a6b8a2978297a1b5b1746174a7b3ba93a1328671b340b9a898b7ba97a297b3877194b97498746174b0747364a7b3a293ba73914084b7b47663947194219496749274907473647642 box26397_12_gram61_run0_eq (box26397_12_gram61_run32_eq)

def box26397_12_gram61 : Tree 12 := .close 39 0x32a1a281a261a6b8a2978297a1b5b1746174a7b3ba93a1328671b340b9a898b7ba97a297b3877194b97498746174b0747364a7b3a293ba73914084b7b47663947194219496749274907473647642
private theorem box26397_12_gram61_checked : box26397_12_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram61_run (by decide +kernel)

private def box26397_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram60_right.bind (run row26397Orientation.signs 21 0x21a8a2978297a1b5b174714098b7ba9770b47194b974a7b3a293ba73b3409140b4769274b07490747642))).map Grid.toRows)
private def box26397_12_gram62_run0 : Option (Grid 12) := box26397_12_gram62_run0Rows.map Grid.ofRows
private theorem box26397_12_gram62_run0_eq : (box26397_12_gram60_right.bind (run row26397Orientation.signs 21 0x21a8a2978297a1b5b174714098b7ba9770b47194b974a7b3a293ba73b3409140b4769274b07490747642)) = box26397_12_gram62_run0 := by decide +kernel

private theorem box26397_12_gram62_run : box26397_12_gram60_right.bind (run row26397Orientation.signs 21 0x21a8a2978297a1b5b174714098b7ba9770b47194b974a7b3a293ba73b3409140b4769274b07490747642) = box26397_12_gram62_run0 :=
  box26397_12_gram62_run0_eq

def box26397_12_gram62 : Tree 12 := .close 21 0x21a8a2978297a1b5b174714098b7ba9770b47194b974a7b3a293ba73b3409140b4769274b07490747642
private theorem box26397_12_gram62_checked : box26397_12_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram62_run (by decide +kernel)

def box26397_12_gram60 : Tree 12 := .split 18 0xa697a7b39041b34091409130b07490747364b0439072b476639492747642704232402140 4 7 (-66401183956624) box26397_12_gram61 box26397_12_gram62
private theorem box26397_12_gram60_checked : box26397_12_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram60_run box26397_12_gram60_left_eq box26397_12_gram60_right_eq box26397_12_gram61_checked box26397_12_gram62_checked

private def box26397_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram59_right.bind (run row26397Orientation.signs 9 0x904191309074907270b4b043b47692747642))).map Grid.toRows)
private def box26397_12_gram63_run0 : Option (Grid 12) := box26397_12_gram63_run0Rows.map Grid.ofRows
private theorem box26397_12_gram63_run0_eq : (box26397_12_gram59_right.bind (run row26397Orientation.signs 9 0x904191309074907270b4b043b47692747642)) = box26397_12_gram63_run0 := by decide +kernel

private theorem box26397_12_gram63_run : box26397_12_gram59_right.bind (run row26397Orientation.signs 9 0x904191309074907270b4b043b47692747642) = box26397_12_gram63_run0 :=
  box26397_12_gram63_run0_eq

private def box26397_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram63_run0 0 0 4 7 (-66401183956624) false).map Grid.toRows)
private def box26397_12_gram63_left : Option (Grid 12) := box26397_12_gram63_leftRows.map Grid.ofRows
private theorem box26397_12_gram63_left_eq : splitChild? row26397Orientation.signs box26397_12_gram63_run0 0 0 4 7 (-66401183956624) false = box26397_12_gram63_left := by decide +kernel

private def box26397_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram63_run0 0 0 4 7 (-66401183956624) true).map Grid.toRows)
private def box26397_12_gram63_right : Option (Grid 12) := box26397_12_gram63_rightRows.map Grid.ofRows
private theorem box26397_12_gram63_right_eq : splitChild? row26397Orientation.signs box26397_12_gram63_run0 0 0 4 7 (-66401183956624) true = box26397_12_gram63_right := by decide +kernel

private def box26397_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram63_left.bind (run row26397Orientation.signs 4 0x7042742070949074))).map Grid.toRows)
private def box26397_12_gram64_run0 : Option (Grid 12) := box26397_12_gram64_run0Rows.map Grid.ofRows
private theorem box26397_12_gram64_run0_eq : (box26397_12_gram63_left.bind (run row26397Orientation.signs 4 0x7042742070949074)) = box26397_12_gram64_run0 := by decide +kernel

private theorem box26397_12_gram64_run : box26397_12_gram63_left.bind (run row26397Orientation.signs 4 0x7042742070949074) = box26397_12_gram64_run0 :=
  box26397_12_gram64_run0_eq

def box26397_12_gram64 : Tree 12 := .close 4 0x7042742070949074
private theorem box26397_12_gram64_checked : box26397_12_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram64_run (by decide +kernel)

private def box26397_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram63_right.bind (run row26397Orientation.signs 2 0x90747042))).map Grid.toRows)
private def box26397_12_gram65_run0 : Option (Grid 12) := box26397_12_gram65_run0Rows.map Grid.ofRows
private theorem box26397_12_gram65_run0_eq : (box26397_12_gram63_right.bind (run row26397Orientation.signs 2 0x90747042)) = box26397_12_gram65_run0 := by decide +kernel

private theorem box26397_12_gram65_run : box26397_12_gram63_right.bind (run row26397Orientation.signs 2 0x90747042) = box26397_12_gram65_run0 :=
  box26397_12_gram65_run0_eq

def box26397_12_gram65 : Tree 12 := .close 2 0x90747042
private theorem box26397_12_gram65_checked : box26397_12_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram65_run (by decide +kernel)

def box26397_12_gram63 : Tree 12 := .split 9 0x904191309074907270b4b043b47692747642 4 7 (-66401183956624) box26397_12_gram64 box26397_12_gram65
private theorem box26397_12_gram63_checked : box26397_12_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram63_run box26397_12_gram63_left_eq box26397_12_gram63_right_eq box26397_12_gram64_checked box26397_12_gram65_checked

def box26397_12_gram59 : Tree 12 := .split 4 0xb964b47696747642 2 4 (-114056390577200) box26397_12_gram60 box26397_12_gram63
private theorem box26397_12_gram59_checked : box26397_12_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram59_run box26397_12_gram59_left_eq box26397_12_gram59_right_eq box26397_12_gram60_checked box26397_12_gram63_checked

private def box26397_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram58_right.bind (run row26397Orientation.signs 11 0xa793b9647364a293804384b7b4766394967492747642))).map Grid.toRows)
private def box26397_12_gram66_run0 : Option (Grid 12) := box26397_12_gram66_run0Rows.map Grid.ofRows
private theorem box26397_12_gram66_run0_eq : (box26397_12_gram58_right.bind (run row26397Orientation.signs 11 0xa793b9647364a293804384b7b4766394967492747642)) = box26397_12_gram66_run0 := by decide +kernel

private theorem box26397_12_gram66_run : box26397_12_gram58_right.bind (run row26397Orientation.signs 11 0xa793b9647364a293804384b7b4766394967492747642) = box26397_12_gram66_run0 :=
  box26397_12_gram66_run0_eq

private def box26397_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram66_run0 0 0 2 4 (-114056390577200) false).map Grid.toRows)
private def box26397_12_gram66_left : Option (Grid 12) := box26397_12_gram66_leftRows.map Grid.ofRows
private theorem box26397_12_gram66_left_eq : splitChild? row26397Orientation.signs box26397_12_gram66_run0 0 0 2 4 (-114056390577200) false = box26397_12_gram66_left := by decide +kernel

private def box26397_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram66_run0 0 0 2 4 (-114056390577200) true).map Grid.toRows)
private def box26397_12_gram66_right : Option (Grid 12) := box26397_12_gram66_rightRows.map Grid.ofRows
private theorem box26397_12_gram66_right_eq : splitChild? row26397Orientation.signs box26397_12_gram66_run0 0 0 2 4 (-114056390577200) true = box26397_12_gram66_right := by decide +kernel

private def box26397_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram66_left.bind (run row26397Orientation.signs 24 0x724070b4b041b1a5ba93a132ba97a297a7b3ba81b340b140b974b0747364a293b043a132a297b4769274764232402140))).map Grid.toRows)
private def box26397_12_gram67_run0 : Option (Grid 12) := box26397_12_gram67_run0Rows.map Grid.ofRows
private theorem box26397_12_gram67_run0_eq : (box26397_12_gram66_left.bind (run row26397Orientation.signs 24 0x724070b4b041b1a5ba93a132ba97a297a7b3ba81b340b140b974b0747364a293b043a132a297b4769274764232402140)) = box26397_12_gram67_run0 := by decide +kernel

private theorem box26397_12_gram67_run : box26397_12_gram66_left.bind (run row26397Orientation.signs 24 0x724070b4b041b1a5ba93a132ba97a297a7b3ba81b340b140b974b0747364a293b043a132a297b4769274764232402140) = box26397_12_gram67_run0 :=
  box26397_12_gram67_run0_eq

def box26397_12_gram67 : Tree 12 := .close 24 0x724070b4b041b1a5ba93a132ba97a297a7b3ba81b340b140b974b0747364a293b043a132a297b4769274764232402140
private theorem box26397_12_gram67_checked : box26397_12_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram67_run (by decide +kernel)

private def box26397_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram66_right.bind (run row26397Orientation.signs 3 0x10b8b0747042))).map Grid.toRows)
private def box26397_12_gram68_run0 : Option (Grid 12) := box26397_12_gram68_run0Rows.map Grid.ofRows
private theorem box26397_12_gram68_run0_eq : (box26397_12_gram66_right.bind (run row26397Orientation.signs 3 0x10b8b0747042)) = box26397_12_gram68_run0 := by decide +kernel

private theorem box26397_12_gram68_run : box26397_12_gram66_right.bind (run row26397Orientation.signs 3 0x10b8b0747042) = box26397_12_gram68_run0 :=
  box26397_12_gram68_run0_eq

def box26397_12_gram68 : Tree 12 := .close 3 0x10b8b0747042
private theorem box26397_12_gram68_checked : box26397_12_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram68_run (by decide +kernel)

def box26397_12_gram66 : Tree 12 := .split 11 0xa793b9647364a293804384b7b4766394967492747642 2 4 (-114056390577200) box26397_12_gram67 box26397_12_gram68
private theorem box26397_12_gram66_checked : box26397_12_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram66_run box26397_12_gram66_left_eq box26397_12_gram66_right_eq box26397_12_gram67_checked box26397_12_gram68_checked

def box26397_12_gram58 : Tree 12 := .split 0 0x0 4 7 (-60713609317743) box26397_12_gram59 box26397_12_gram66
private theorem box26397_12_gram58_checked : box26397_12_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram58_run box26397_12_gram58_left_eq box26397_12_gram58_right_eq box26397_12_gram59_checked box26397_12_gram66_checked

def box26397_12_gram50 : Tree 12 := .split 0 0x0 2 4 (-122182428553712) box26397_12_gram51 box26397_12_gram58
private theorem box26397_12_gram50_checked : box26397_12_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram50_run box26397_12_gram50_left_eq box26397_12_gram50_right_eq box26397_12_gram51_checked box26397_12_gram58_checked

private theorem box26397_12_gram69_run : box26397_12_gram49_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram49_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram49_right

private def box26397_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram49_right 0 0 2 4 (-122182428553712) false).map Grid.toRows)
private def box26397_12_gram69_left : Option (Grid 12) := box26397_12_gram69_leftRows.map Grid.ofRows
private theorem box26397_12_gram69_left_eq : splitChild? row26397Orientation.signs box26397_12_gram49_right 0 0 2 4 (-122182428553712) false = box26397_12_gram69_left := by decide +kernel

private def box26397_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram49_right 0 0 2 4 (-122182428553712) true).map Grid.toRows)
private def box26397_12_gram69_right : Option (Grid 12) := box26397_12_gram69_rightRows.map Grid.ofRows
private theorem box26397_12_gram69_right_eq : splitChild? row26397Orientation.signs box26397_12_gram49_right 0 0 2 4 (-122182428553712) true = box26397_12_gram69_right := by decide +kernel

private def box26397_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram69_left.bind (run row26397Orientation.signs 15 0xa132a297a793a293b0437340b47692747364764271427042632132402140))).map Grid.toRows)
private def box26397_12_gram70_run0 : Option (Grid 12) := box26397_12_gram70_run0Rows.map Grid.ofRows
private theorem box26397_12_gram70_run0_eq : (box26397_12_gram69_left.bind (run row26397Orientation.signs 15 0xa132a297a793a293b0437340b47692747364764271427042632132402140)) = box26397_12_gram70_run0 := by decide +kernel

private theorem box26397_12_gram70_run : box26397_12_gram69_left.bind (run row26397Orientation.signs 15 0xa132a297a793a293b0437340b47692747364764271427042632132402140) = box26397_12_gram70_run0 :=
  box26397_12_gram70_run0_eq

private def box26397_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram70_run0 0 0 4 7 (-37963310762220) false).map Grid.toRows)
private def box26397_12_gram70_left : Option (Grid 12) := box26397_12_gram70_leftRows.map Grid.ofRows
private theorem box26397_12_gram70_left_eq : splitChild? row26397Orientation.signs box26397_12_gram70_run0 0 0 4 7 (-37963310762220) false = box26397_12_gram70_left := by decide +kernel

private def box26397_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram70_run0 0 0 4 7 (-37963310762220) true).map Grid.toRows)
private def box26397_12_gram70_right : Option (Grid 12) := box26397_12_gram70_rightRows.map Grid.ofRows
private theorem box26397_12_gram70_right_eq : splitChild? row26397Orientation.signs box26397_12_gram70_run0 0 0 4 7 (-37963310762220) true = box26397_12_gram70_right := by decide +kernel

private def box26397_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram70_left.bind (run row26397Orientation.signs 32 0xba61ba51a6b8a1b5b1a5a132ba71a671a761ba51a231a6b8a297a1b5b1a5ba938671a761b340a6b8b976a1b5b974b1746174b074b964b043a132ba818671b14071407130a697a297b47696749274b07473647642))).map Grid.toRows)
private def box26397_12_gram71_run0 : Option (Grid 12) := box26397_12_gram71_run0Rows.map Grid.ofRows
private theorem box26397_12_gram71_run0_eq : (box26397_12_gram70_left.bind (run row26397Orientation.signs 32 0xba61ba51a6b8a1b5b1a5a132ba71a671a761ba51a231a6b8a297a1b5b1a5ba938671a761b340a6b8b976a1b5b974b1746174b074b964b043a132ba818671b14071407130a697a297b47696749274b07473647642)) = box26397_12_gram71_run0 := by decide +kernel

private def box26397_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram71_run0.bind (run row26397Orientation.signs 10 0xba61ba51a6b8a1b5b1a5a132ba71a671a761ba51))).map Grid.toRows)
private def box26397_12_gram71_run32 : Option (Grid 12) := box26397_12_gram71_run32Rows.map Grid.ofRows
private theorem box26397_12_gram71_run32_eq : (box26397_12_gram71_run0.bind (run row26397Orientation.signs 10 0xba61ba51a6b8a1b5b1a5a132ba71a671a761ba51)) = box26397_12_gram71_run32 := by decide +kernel

private theorem box26397_12_gram71_run : box26397_12_gram70_left.bind (run row26397Orientation.signs 42 0xba61ba51a6b8a1b5b1a5a132ba71a671a761ba51a231a6b8a297a1b5b1a5ba938671a761b340a6b8b976a1b5b974b1746174b074b964b043a132ba818671b14071407130a697a297b47696749274b07473647642) = box26397_12_gram71_run32 :=
  run_from_eq row26397Orientation.signs 32 10 0xba61ba51a6b8a1b5b1a5a132ba71a671a761ba51a231a6b8a297a1b5b1a5ba938671a761b340a6b8b976a1b5b974b1746174b074b964b043a132ba818671b14071407130a697a297b47696749274b07473647642 box26397_12_gram71_run0_eq (box26397_12_gram71_run32_eq)

def box26397_12_gram71 : Tree 12 := .close 42 0xba61ba51a6b8a1b5b1a5a132ba71a671a761ba51a231a6b8a297a1b5b1a5ba938671a761b340a6b8b976a1b5b974b1746174b074b964b043a132ba818671b14071407130a697a297b47696749274b07473647642
private theorem box26397_12_gram71_checked : box26397_12_gram71.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram71_run (by decide +kernel)

private def box26397_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram70_right.bind (run row26397Orientation.signs 32 0xa176a6b5a1b565b165a1ba71a671ba51a6b8a1b5b1a5a132ba818671a697a297b1746174a793a2939642a132734071407130a297b4769274a7937642714270427340))).map Grid.toRows)
private def box26397_12_gram72_run0 : Option (Grid 12) := box26397_12_gram72_run0Rows.map Grid.ofRows
private theorem box26397_12_gram72_run0_eq : (box26397_12_gram70_right.bind (run row26397Orientation.signs 32 0xa176a6b5a1b565b165a1ba71a671ba51a6b8a1b5b1a5a132ba818671a697a297b1746174a793a2939642a132734071407130a297b4769274a7937642714270427340)) = box26397_12_gram72_run0 := by decide +kernel

private def box26397_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram72_run0.bind (run row26397Orientation.signs 1 0xa176))).map Grid.toRows)
private def box26397_12_gram72_run32 : Option (Grid 12) := box26397_12_gram72_run32Rows.map Grid.ofRows
private theorem box26397_12_gram72_run32_eq : (box26397_12_gram72_run0.bind (run row26397Orientation.signs 1 0xa176)) = box26397_12_gram72_run32 := by decide +kernel

private theorem box26397_12_gram72_run : box26397_12_gram70_right.bind (run row26397Orientation.signs 33 0xa176a6b5a1b565b165a1ba71a671ba51a6b8a1b5b1a5a132ba818671a697a297b1746174a793a2939642a132734071407130a297b4769274a7937642714270427340) = box26397_12_gram72_run32 :=
  run_from_eq row26397Orientation.signs 32 1 0xa176a6b5a1b565b165a1ba71a671ba51a6b8a1b5b1a5a132ba818671a697a297b1746174a793a2939642a132734071407130a297b4769274a7937642714270427340 box26397_12_gram72_run0_eq (box26397_12_gram72_run32_eq)

def box26397_12_gram72 : Tree 12 := .close 33 0xa176a6b5a1b565b165a1ba71a671ba51a6b8a1b5b1a5a132ba818671a697a297b1746174a793a2939642a132734071407130a297b4769274a7937642714270427340
private theorem box26397_12_gram72_checked : box26397_12_gram72.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram72_run (by decide +kernel)

def box26397_12_gram70 : Tree 12 := .split 15 0xa132a297a793a293b0437340b47692747364764271427042632132402140 4 7 (-37963310762220) box26397_12_gram71 box26397_12_gram72
private theorem box26397_12_gram70_checked : box26397_12_gram70.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram70_run box26397_12_gram70_left_eq box26397_12_gram70_right_eq box26397_12_gram71_checked box26397_12_gram72_checked

private def box26397_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram69_right.bind (run row26397Orientation.signs 2 0xb4767642))).map Grid.toRows)
private def box26397_12_gram73_run0 : Option (Grid 12) := box26397_12_gram73_run0Rows.map Grid.ofRows
private theorem box26397_12_gram73_run0_eq : (box26397_12_gram69_right.bind (run row26397Orientation.signs 2 0xb4767642)) = box26397_12_gram73_run0 := by decide +kernel

private theorem box26397_12_gram73_run : box26397_12_gram69_right.bind (run row26397Orientation.signs 2 0xb4767642) = box26397_12_gram73_run0 :=
  box26397_12_gram73_run0_eq

private def box26397_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram73_run0 0 0 4 7 (-37963310762220) false).map Grid.toRows)
private def box26397_12_gram73_left : Option (Grid 12) := box26397_12_gram73_leftRows.map Grid.ofRows
private theorem box26397_12_gram73_left_eq : splitChild? row26397Orientation.signs box26397_12_gram73_run0 0 0 4 7 (-37963310762220) false = box26397_12_gram73_left := by decide +kernel

private def box26397_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram73_run0 0 0 4 7 (-37963310762220) true).map Grid.toRows)
private def box26397_12_gram73_right : Option (Grid 12) := box26397_12_gram73_rightRows.map Grid.ofRows
private theorem box26397_12_gram73_right_eq : splitChild? row26397Orientation.signs box26397_12_gram73_run0 0 0 4 7 (-37963310762220) true = box26397_12_gram73_right := by decide +kernel

private def box26397_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram73_left.bind (run row26397Orientation.signs 9 0x63b4b974b074b964b043b476967492747642))).map Grid.toRows)
private def box26397_12_gram74_run0 : Option (Grid 12) := box26397_12_gram74_run0Rows.map Grid.ofRows
private theorem box26397_12_gram74_run0_eq : (box26397_12_gram73_left.bind (run row26397Orientation.signs 9 0x63b4b974b074b964b043b476967492747642)) = box26397_12_gram74_run0 := by decide +kernel

private theorem box26397_12_gram74_run : box26397_12_gram73_left.bind (run row26397Orientation.signs 9 0x63b4b974b074b964b043b476967492747642) = box26397_12_gram74_run0 :=
  box26397_12_gram74_run0_eq

private def box26397_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram74_run0 0 0 2 4 (-114056390577200) false).map Grid.toRows)
private def box26397_12_gram74_left : Option (Grid 12) := box26397_12_gram74_leftRows.map Grid.ofRows
private theorem box26397_12_gram74_left_eq : splitChild? row26397Orientation.signs box26397_12_gram74_run0 0 0 2 4 (-114056390577200) false = box26397_12_gram74_left := by decide +kernel

private def box26397_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram74_run0 0 0 2 4 (-114056390577200) true).map Grid.toRows)
private def box26397_12_gram74_right : Option (Grid 12) := box26397_12_gram74_rightRows.map Grid.ofRows
private theorem box26397_12_gram74_right_eq : splitChild? row26397Orientation.signs box26397_12_gram74_run0 0 0 2 4 (-114056390577200) true = box26397_12_gram74_right := by decide +kernel

private def box26397_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram74_left.bind (run row26397Orientation.signs 32 0xa32121a8a297a1b5b174a7b18271ba51b1407140713071b470b4b041b1a5a132a297a7b3a1b57364ba93b340b140ba9763b4b974b074a7b3a293b043ba81b3406340b140b976b4769674927460747364764232402140))).map Grid.toRows)
private def box26397_12_gram75_run0 : Option (Grid 12) := box26397_12_gram75_run0Rows.map Grid.ofRows
private theorem box26397_12_gram75_run0_eq : (box26397_12_gram74_left.bind (run row26397Orientation.signs 32 0xa32121a8a297a1b5b174a7b18271ba51b1407140713071b470b4b041b1a5a132a297a7b3a1b57364ba93b340b140ba9763b4b974b074a7b3a293b043ba81b3406340b140b976b4769674927460747364764232402140)) = box26397_12_gram75_run0 := by decide +kernel

private def box26397_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram75_run0.bind (run row26397Orientation.signs 11 0xa32121a8a297a1b5b174a7b18271ba51b14071407130))).map Grid.toRows)
private def box26397_12_gram75_run32 : Option (Grid 12) := box26397_12_gram75_run32Rows.map Grid.ofRows
private theorem box26397_12_gram75_run32_eq : (box26397_12_gram75_run0.bind (run row26397Orientation.signs 11 0xa32121a8a297a1b5b174a7b18271ba51b14071407130)) = box26397_12_gram75_run32 := by decide +kernel

private theorem box26397_12_gram75_run : box26397_12_gram74_left.bind (run row26397Orientation.signs 43 0xa32121a8a297a1b5b174a7b18271ba51b1407140713071b470b4b041b1a5a132a297a7b3a1b57364ba93b340b140ba9763b4b974b074a7b3a293b043ba81b3406340b140b976b4769674927460747364764232402140) = box26397_12_gram75_run32 :=
  run_from_eq row26397Orientation.signs 32 11 0xa32121a8a297a1b5b174a7b18271ba51b1407140713071b470b4b041b1a5a132a297a7b3a1b57364ba93b340b140ba9763b4b974b074a7b3a293b043ba81b3406340b140b976b4769674927460747364764232402140 box26397_12_gram75_run0_eq (box26397_12_gram75_run32_eq)

def box26397_12_gram75 : Tree 12 := .close 43 0xa32121a8a297a1b5b174a7b18271ba51b1407140713071b470b4b041b1a5a132a297a7b3a1b57364ba93b340b140ba9763b4b974b074a7b3a293b043ba81b3406340b140b976b4769674927460747364764232402140
private theorem box26397_12_gram75_checked : box26397_12_gram75.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram75_run (by decide +kernel)

private def box26397_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram74_right.bind (run row26397Orientation.signs 20 0xb0515041502154b052b021b0b240b140543050b9b976b4769674b274b07490745093907276427042))).map Grid.toRows)
private def box26397_12_gram76_run0 : Option (Grid 12) := box26397_12_gram76_run0Rows.map Grid.ofRows
private theorem box26397_12_gram76_run0_eq : (box26397_12_gram74_right.bind (run row26397Orientation.signs 20 0xb0515041502154b052b021b0b240b140543050b9b976b4769674b274b07490745093907276427042)) = box26397_12_gram76_run0 := by decide +kernel

private theorem box26397_12_gram76_run : box26397_12_gram74_right.bind (run row26397Orientation.signs 20 0xb0515041502154b052b021b0b240b140543050b9b976b4769674b274b07490745093907276427042) = box26397_12_gram76_run0 :=
  box26397_12_gram76_run0_eq

def box26397_12_gram76 : Tree 12 := .close 20 0xb0515041502154b052b021b0b240b140543050b9b976b4769674b274b07490745093907276427042
private theorem box26397_12_gram76_checked : box26397_12_gram76.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram76_run (by decide +kernel)

def box26397_12_gram74 : Tree 12 := .split 9 0x63b4b974b074b964b043b476967492747642 2 4 (-114056390577200) box26397_12_gram75 box26397_12_gram76
private theorem box26397_12_gram74_checked : box26397_12_gram74.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram74_run box26397_12_gram74_left_eq box26397_12_gram74_right_eq box26397_12_gram75_checked box26397_12_gram76_checked

private def box26397_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram73_right.bind (run row26397Orientation.signs 20 0xa176a1b5b1746174a7b3a6b3ba83ba53b3407340634071407120a697b4769674b074607476427042))).map Grid.toRows)
private def box26397_12_gram77_run0 : Option (Grid 12) := box26397_12_gram77_run0Rows.map Grid.ofRows
private theorem box26397_12_gram77_run0_eq : (box26397_12_gram73_right.bind (run row26397Orientation.signs 20 0xa176a1b5b1746174a7b3a6b3ba83ba53b3407340634071407120a697b4769674b074607476427042)) = box26397_12_gram77_run0 := by decide +kernel

private theorem box26397_12_gram77_run : box26397_12_gram73_right.bind (run row26397Orientation.signs 20 0xa176a1b5b1746174a7b3a6b3ba83ba53b3407340634071407120a697b4769674b074607476427042) = box26397_12_gram77_run0 :=
  box26397_12_gram77_run0_eq

def box26397_12_gram77 : Tree 12 := .close 20 0xa176a1b5b1746174a7b3a6b3ba83ba53b3407340634071407120a697b4769674b074607476427042
private theorem box26397_12_gram77_checked : box26397_12_gram77.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram77_run (by decide +kernel)

def box26397_12_gram73 : Tree 12 := .split 2 0xb4767642 4 7 (-37963310762220) box26397_12_gram74 box26397_12_gram77
private theorem box26397_12_gram73_checked : box26397_12_gram73.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram73_run box26397_12_gram73_left_eq box26397_12_gram73_right_eq box26397_12_gram74_checked box26397_12_gram77_checked

def box26397_12_gram69 : Tree 12 := .split 0 0x0 2 4 (-122182428553712) box26397_12_gram70 box26397_12_gram73
private theorem box26397_12_gram69_checked : box26397_12_gram69.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram69_run box26397_12_gram69_left_eq box26397_12_gram69_right_eq box26397_12_gram70_checked box26397_12_gram73_checked

def box26397_12_gram49 : Tree 12 := .split 0 0x0 4 7 (-49338460039981) box26397_12_gram50 box26397_12_gram69
private theorem box26397_12_gram49_checked : box26397_12_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram49_run box26397_12_gram49_left_eq box26397_12_gram49_right_eq box26397_12_gram50_checked box26397_12_gram69_checked

def box26397_12_gram47 : Tree 12 := .split 0 0x0 2 4 (-138434504506736) box26397_12_gram48 box26397_12_gram49
theorem box26397_12_gram47_checked : box26397_12_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram47_run box26397_12_gram47_left_eq box26397_12_gram47_right_eq box26397_12_gram48_checked box26397_12_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
