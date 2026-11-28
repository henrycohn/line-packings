module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds

/-! # Gram checks for row 17156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram1_right.bind (run row17156Orientation.signs 1 0x5142))).map Grid.toRows)
private def box17156_12_gram47_run0 : Option (Grid 12) := box17156_12_gram47_run0Rows.map Grid.ofRows
private theorem box17156_12_gram47_run0_eq : (box17156_12_gram1_right.bind (run row17156Orientation.signs 1 0x5142)) = box17156_12_gram47_run0 := by decide +kernel

private theorem box17156_12_gram47_run : box17156_12_gram1_right.bind (run row17156Orientation.signs 1 0x5142) = box17156_12_gram47_run0 :=
  box17156_12_gram47_run0_eq

private def box17156_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram47_run0 0 0 1 6 (-150414502878112) false).map Grid.toRows)
private def box17156_12_gram47_left : Option (Grid 12) := box17156_12_gram47_leftRows.map Grid.ofRows
private theorem box17156_12_gram47_left_eq : splitChild? row17156Orientation.signs box17156_12_gram47_run0 0 0 1 6 (-150414502878112) false = box17156_12_gram47_left := by decide +kernel

private def box17156_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram47_run0 0 0 1 6 (-150414502878112) true).map Grid.toRows)
private def box17156_12_gram47_right : Option (Grid 12) := box17156_12_gram47_rightRows.map Grid.ofRows
private theorem box17156_12_gram47_right_eq : splitChild? row17156Orientation.signs box17156_12_gram47_run0 0 0 1 6 (-150414502878112) true = box17156_12_gram47_right := by decide +kernel

private def box17156_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram47_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_12_gram48_run0 : Option (Grid 12) := box17156_12_gram48_run0Rows.map Grid.ofRows
private theorem box17156_12_gram48_run0_eq : (box17156_12_gram47_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_12_gram48_run0 := by decide +kernel

private theorem box17156_12_gram48_run : box17156_12_gram47_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_12_gram48_run0 :=
  box17156_12_gram48_run0_eq

def box17156_12_gram48 : Tree 12 := .close 1 0x6021
private theorem box17156_12_gram48_checked : box17156_12_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram48_run (by decide +kernel)

private theorem box17156_12_gram49_run : box17156_12_gram47_right.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram47_right :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram47_right

private def box17156_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram47_right 0 0 1 2 (92939117579088) false).map Grid.toRows)
private def box17156_12_gram49_left : Option (Grid 12) := box17156_12_gram49_leftRows.map Grid.ofRows
private theorem box17156_12_gram49_left_eq : splitChild? row17156Orientation.signs box17156_12_gram47_right 0 0 1 2 (92939117579088) false = box17156_12_gram49_left := by decide +kernel

private def box17156_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram47_right 0 0 1 2 (92939117579088) true).map Grid.toRows)
private def box17156_12_gram49_right : Option (Grid 12) := box17156_12_gram49_rightRows.map Grid.ofRows
private theorem box17156_12_gram49_right_eq : splitChild? row17156Orientation.signs box17156_12_gram47_right 0 0 1 2 (92939117579088) true = box17156_12_gram49_right := by decide +kernel

private def box17156_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram49_left.bind (run row17156Orientation.signs 14 0x743287a17320716470647432b2437362716251326321432140213210))).map Grid.toRows)
private def box17156_12_gram50_run0 : Option (Grid 12) := box17156_12_gram50_run0Rows.map Grid.ofRows
private theorem box17156_12_gram50_run0_eq : (box17156_12_gram49_left.bind (run row17156Orientation.signs 14 0x743287a17320716470647432b2437362716251326321432140213210)) = box17156_12_gram50_run0 := by decide +kernel

private theorem box17156_12_gram50_run : box17156_12_gram49_left.bind (run row17156Orientation.signs 14 0x743287a17320716470647432b2437362716251326321432140213210) = box17156_12_gram50_run0 :=
  box17156_12_gram50_run0_eq

private def box17156_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram50_run0 0 0 1 6 (-135018043297658) false).map Grid.toRows)
private def box17156_12_gram50_left : Option (Grid 12) := box17156_12_gram50_leftRows.map Grid.ofRows
private theorem box17156_12_gram50_left_eq : splitChild? row17156Orientation.signs box17156_12_gram50_run0 0 0 1 6 (-135018043297658) false = box17156_12_gram50_left := by decide +kernel

private def box17156_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram50_run0 0 0 1 6 (-135018043297658) true).map Grid.toRows)
private def box17156_12_gram50_right : Option (Grid 12) := box17156_12_gram50_rightRows.map Grid.ofRows
private theorem box17156_12_gram50_right_eq : splitChild? row17156Orientation.signs box17156_12_gram50_run0 0 0 1 6 (-135018043297658) true = box17156_12_gram50_right := by decide +kernel

private def box17156_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram50_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_12_gram51_run0 : Option (Grid 12) := box17156_12_gram51_run0Rows.map Grid.ofRows
private theorem box17156_12_gram51_run0_eq : (box17156_12_gram50_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_12_gram51_run0 := by decide +kernel

private theorem box17156_12_gram51_run : box17156_12_gram50_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_12_gram51_run0 :=
  box17156_12_gram51_run0_eq

def box17156_12_gram51 : Tree 12 := .close 1 0x6021
private theorem box17156_12_gram51_checked : box17156_12_gram51.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram51_run (by decide +kernel)

private def box17156_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram50_right.bind (run row17156Orientation.signs 29 0x82b5b2a4ba8484a2b04282a1a27182b5b2a4a16491636372843270328271ba61732186a782a7b1a673a2a672a642a3428571a271a2767164a641))).map Grid.toRows)
private def box17156_12_gram52_run0 : Option (Grid 12) := box17156_12_gram52_run0Rows.map Grid.ofRows
private theorem box17156_12_gram52_run0_eq : (box17156_12_gram50_right.bind (run row17156Orientation.signs 29 0x82b5b2a4ba8484a2b04282a1a27182b5b2a4a16491636372843270328271ba61732186a782a7b1a673a2a672a642a3428571a271a2767164a641)) = box17156_12_gram52_run0 := by decide +kernel

private theorem box17156_12_gram52_run : box17156_12_gram50_right.bind (run row17156Orientation.signs 29 0x82b5b2a4ba8484a2b04282a1a27182b5b2a4a16491636372843270328271ba61732186a782a7b1a673a2a672a642a3428571a271a2767164a641) = box17156_12_gram52_run0 :=
  box17156_12_gram52_run0_eq

private def box17156_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram52_run0 0 0 1 2 (85032763975842) false).map Grid.toRows)
private def box17156_12_gram52_left : Option (Grid 12) := box17156_12_gram52_leftRows.map Grid.ofRows
private theorem box17156_12_gram52_left_eq : splitChild? row17156Orientation.signs box17156_12_gram52_run0 0 0 1 2 (85032763975842) false = box17156_12_gram52_left := by decide +kernel

private def box17156_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram52_run0 0 0 1 2 (85032763975842) true).map Grid.toRows)
private def box17156_12_gram52_right : Option (Grid 12) := box17156_12_gram52_rightRows.map Grid.ofRows
private theorem box17156_12_gram52_right_eq : splitChild? row17156Orientation.signs box17156_12_gram52_run0 0 0 1 2 (85032763975842) true = box17156_12_gram52_right := by decide +kernel

private def box17156_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram52_left.bind (run row17156Orientation.signs 32 0xa96363a2a382a672a372a952a281a2719231a52173b963b971a9a5b8b7a891a782b5b975b6a4ba84a164b7a3b2a3a983916384a2a3827382a67263728762813287a182a1a681a9718671a27187218521a3217321b960b3a882b5b7a4b2a4ba84a16471648693a983b24384a2a6726372607271628132513282a19871a27185217421a32173216321432170213210))).map Grid.toRows)
private def box17156_12_gram53_run0 : Option (Grid 12) := box17156_12_gram53_run0Rows.map Grid.ofRows
private theorem box17156_12_gram53_run0_eq : (box17156_12_gram52_left.bind (run row17156Orientation.signs 32 0xa96363a2a382a672a372a952a281a2719231a52173b963b971a9a5b8b7a891a782b5b975b6a4ba84a164b7a3b2a3a983916384a2a3827382a67263728762813287a182a1a681a9718671a27187218521a3217321b960b3a882b5b7a4b2a4ba84a16471648693a983b24384a2a6726372607271628132513282a19871a27185217421a32173216321432170213210)) = box17156_12_gram53_run0 := by decide +kernel

private def box17156_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram53_run0.bind (run row17156Orientation.signs 32 0xa96363a2a382a672a372a952a281a2719231a52173b963b971a9a5b8b7a891a782b5b975b6a4ba84a164b7a3b2a3a983916384a2a3827382a67263728762813287a182a1a681a9718671a2718721))).map Grid.toRows)
private def box17156_12_gram53_run32 : Option (Grid 12) := box17156_12_gram53_run32Rows.map Grid.ofRows
private theorem box17156_12_gram53_run32_eq : (box17156_12_gram53_run0.bind (run row17156Orientation.signs 32 0xa96363a2a382a672a372a952a281a2719231a52173b963b971a9a5b8b7a891a782b5b975b6a4ba84a164b7a3b2a3a983916384a2a3827382a67263728762813287a182a1a681a9718671a2718721)) = box17156_12_gram53_run32 := by decide +kernel

private def box17156_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram53_run32.bind (run row17156Orientation.signs 7 0xa96363a2a382a672a372a952a281))).map Grid.toRows)
private def box17156_12_gram53_run64 : Option (Grid 12) := box17156_12_gram53_run64Rows.map Grid.ofRows
private theorem box17156_12_gram53_run64_eq : (box17156_12_gram53_run32.bind (run row17156Orientation.signs 7 0xa96363a2a382a672a372a952a281)) = box17156_12_gram53_run64 := by decide +kernel

private theorem box17156_12_gram53_run : box17156_12_gram52_left.bind (run row17156Orientation.signs 71 0xa96363a2a382a672a372a952a281a2719231a52173b963b971a9a5b8b7a891a782b5b975b6a4ba84a164b7a3b2a3a983916384a2a3827382a67263728762813287a182a1a681a9718671a27187218521a3217321b960b3a882b5b7a4b2a4ba84a16471648693a983b24384a2a6726372607271628132513282a19871a27185217421a32173216321432170213210) = box17156_12_gram53_run64 :=
  run_from_eq row17156Orientation.signs 32 39 0xa96363a2a382a672a372a952a281a2719231a52173b963b971a9a5b8b7a891a782b5b975b6a4ba84a164b7a3b2a3a983916384a2a3827382a67263728762813287a182a1a681a9718671a27187218521a3217321b960b3a882b5b7a4b2a4ba84a16471648693a983b24384a2a6726372607271628132513282a19871a27185217421a32173216321432170213210 box17156_12_gram53_run0_eq (run_from_eq row17156Orientation.signs 32 7 0xa96363a2a382a672a372a952a281a2719231a52173b963b971a9a5b8b7a891a782b5b975b6a4ba84a164b7a3b2a3a983916384a2a3827382a67263728762813287a182a1a681a9718671a2718721 box17156_12_gram53_run32_eq (box17156_12_gram53_run64_eq))

def box17156_12_gram53 : Tree 12 := .close 71 0xa96363a2a382a672a372a952a281a2719231a52173b963b971a9a5b8b7a891a782b5b975b6a4ba84a164b7a3b2a3a983916384a2a3827382a67263728762813287a182a1a681a9718671a27187218521a3217321b960b3a882b5b7a4b2a4ba84a16471648693a983b24384a2a6726372607271628132513282a19871a27185217421a32173216321432170213210
private theorem box17156_12_gram53_checked : box17156_12_gram53.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram53_run (by decide +kernel)

private def box17156_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram52_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_12_gram54_run0 : Option (Grid 12) := box17156_12_gram54_run0Rows.map Grid.ofRows
private theorem box17156_12_gram54_run0_eq : (box17156_12_gram52_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_12_gram54_run0 := by decide +kernel

private theorem box17156_12_gram54_run : box17156_12_gram52_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_12_gram54_run0 :=
  box17156_12_gram54_run0_eq

def box17156_12_gram54 : Tree 12 := .close 1 0x6021
private theorem box17156_12_gram54_checked : box17156_12_gram54.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram54_run (by decide +kernel)

def box17156_12_gram52 : Tree 12 := .split 29 0x82b5b2a4ba8484a2b04282a1a27182b5b2a4a16491636372843270328271ba61732186a782a7b1a673a2a672a642a3428571a271a2767164a641 1 2 (85032763975842) box17156_12_gram53 box17156_12_gram54
private theorem box17156_12_gram52_checked : box17156_12_gram52.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram52_run box17156_12_gram52_left_eq box17156_12_gram52_right_eq box17156_12_gram53_checked box17156_12_gram54_checked

def box17156_12_gram50 : Tree 12 := .split 14 0x743287a17320716470647432b2437362716251326321432140213210 1 6 (-135018043297658) box17156_12_gram51 box17156_12_gram52
private theorem box17156_12_gram50_checked : box17156_12_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram50_run box17156_12_gram50_left_eq box17156_12_gram50_right_eq box17156_12_gram51_checked box17156_12_gram52_checked

private def box17156_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram49_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_12_gram55_run0 : Option (Grid 12) := box17156_12_gram55_run0Rows.map Grid.ofRows
private theorem box17156_12_gram55_run0_eq : (box17156_12_gram49_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_12_gram55_run0 := by decide +kernel

private theorem box17156_12_gram55_run : box17156_12_gram49_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_12_gram55_run0 :=
  box17156_12_gram55_run0_eq

def box17156_12_gram55 : Tree 12 := .close 1 0x6021
private theorem box17156_12_gram55_checked : box17156_12_gram55.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram55_run (by decide +kernel)

def box17156_12_gram49 : Tree 12 := .split 0 0x0 1 2 (92939117579088) box17156_12_gram50 box17156_12_gram55
private theorem box17156_12_gram49_checked : box17156_12_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram49_run box17156_12_gram49_left_eq box17156_12_gram49_right_eq box17156_12_gram50_checked box17156_12_gram55_checked

def box17156_12_gram47 : Tree 12 := .split 1 0x5142 1 6 (-150414502878112) box17156_12_gram48 box17156_12_gram49
theorem box17156_12_gram47_checked : box17156_12_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram47_run box17156_12_gram47_left_eq box17156_12_gram47_right_eq box17156_12_gram48_checked box17156_12_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
