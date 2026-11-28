module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram732_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_0_gram782_run0 : Option (Grid 12) := box27686_0_gram782_run0Rows.map Grid.ofRows
private theorem box27686_0_gram782_run0_eq : (box27686_0_gram732_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_0_gram782_run0 := by decide +kernel

private theorem box27686_0_gram782_run : box27686_0_gram732_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_0_gram782_run0 :=
  box27686_0_gram782_run0_eq

private def box27686_0_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram782_run0 0 0 1 7 (-91093771700485) false).map Grid.toRows)
private def box27686_0_gram782_left : Option (Grid 12) := box27686_0_gram782_leftRows.map Grid.ofRows
private theorem box27686_0_gram782_left_eq : splitChild? row27686Orientation.signs box27686_0_gram782_run0 0 0 1 7 (-91093771700485) false = box27686_0_gram782_left := by decide +kernel

private def box27686_0_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram782_run0 0 0 1 7 (-91093771700485) true).map Grid.toRows)
private def box27686_0_gram782_right : Option (Grid 12) := box27686_0_gram782_rightRows.map Grid.ofRows
private theorem box27686_0_gram782_right_eq : splitChild? row27686Orientation.signs box27686_0_gram782_run0 0 0 1 7 (-91093771700485) true = box27686_0_gram782_right := by decide +kernel

private def box27686_0_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram782_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_0_gram783_run0 : Option (Grid 12) := box27686_0_gram783_run0Rows.map Grid.ofRows
private theorem box27686_0_gram783_run0_eq : (box27686_0_gram782_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_0_gram783_run0 := by decide +kernel

private theorem box27686_0_gram783_run : box27686_0_gram782_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_0_gram783_run0 :=
  box27686_0_gram783_run0_eq

def box27686_0_gram783 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_0_gram783_checked : box27686_0_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram783_run (by decide +kernel)

private theorem box27686_0_gram784_run : box27686_0_gram782_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram782_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram782_right

private def box27686_0_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram782_right 0 0 3 7 (155345683772789) false).map Grid.toRows)
private def box27686_0_gram784_left : Option (Grid 12) := box27686_0_gram784_leftRows.map Grid.ofRows
private theorem box27686_0_gram784_left_eq : splitChild? row27686Orientation.signs box27686_0_gram782_right 0 0 3 7 (155345683772789) false = box27686_0_gram784_left := by decide +kernel

private def box27686_0_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram782_right 0 0 3 7 (155345683772789) true).map Grid.toRows)
private def box27686_0_gram784_right : Option (Grid 12) := box27686_0_gram784_rightRows.map Grid.ofRows
private theorem box27686_0_gram784_right_eq : splitChild? row27686Orientation.signs box27686_0_gram782_right 0 0 3 7 (155345683772789) true = box27686_0_gram784_right := by decide +kernel

private theorem box27686_0_gram785_run : box27686_0_gram784_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram784_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram784_left

private def box27686_0_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram784_left 0 0 1 10 (156381920337462) false).map Grid.toRows)
private def box27686_0_gram785_left : Option (Grid 12) := box27686_0_gram785_leftRows.map Grid.ofRows
private theorem box27686_0_gram785_left_eq : splitChild? row27686Orientation.signs box27686_0_gram784_left 0 0 1 10 (156381920337462) false = box27686_0_gram785_left := by decide +kernel

private def box27686_0_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram784_left 0 0 1 10 (156381920337462) true).map Grid.toRows)
private def box27686_0_gram785_right : Option (Grid 12) := box27686_0_gram785_rightRows.map Grid.ofRows
private theorem box27686_0_gram785_right_eq : splitChild? row27686Orientation.signs box27686_0_gram784_left 0 0 1 10 (156381920337462) true = box27686_0_gram785_right := by decide +kernel

private theorem box27686_0_gram786_run : box27686_0_gram785_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram785_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram785_left

private def box27686_0_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram785_left 0 0 1 7 (-52351824887198) false).map Grid.toRows)
private def box27686_0_gram786_left : Option (Grid 12) := box27686_0_gram786_leftRows.map Grid.ofRows
private theorem box27686_0_gram786_left_eq : splitChild? row27686Orientation.signs box27686_0_gram785_left 0 0 1 7 (-52351824887198) false = box27686_0_gram786_left := by decide +kernel

private def box27686_0_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram785_left 0 0 1 7 (-52351824887198) true).map Grid.toRows)
private def box27686_0_gram786_right : Option (Grid 12) := box27686_0_gram786_rightRows.map Grid.ofRows
private theorem box27686_0_gram786_right_eq : splitChild? row27686Orientation.signs box27686_0_gram785_left 0 0 1 7 (-52351824887198) true = box27686_0_gram786_right := by decide +kernel

private def box27686_0_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram786_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531))).map Grid.toRows)
private def box27686_0_gram787_run0 : Option (Grid 12) := box27686_0_gram787_run0Rows.map Grid.ofRows
private theorem box27686_0_gram787_run0_eq : (box27686_0_gram786_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531)) = box27686_0_gram787_run0 := by decide +kernel

private theorem box27686_0_gram787_run : box27686_0_gram786_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531) = box27686_0_gram787_run0 :=
  box27686_0_gram787_run0_eq

private def box27686_0_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram787_run0 0 0 3 7 (131032225113194) false).map Grid.toRows)
private def box27686_0_gram787_left : Option (Grid 12) := box27686_0_gram787_leftRows.map Grid.ofRows
private theorem box27686_0_gram787_left_eq : splitChild? row27686Orientation.signs box27686_0_gram787_run0 0 0 3 7 (131032225113194) false = box27686_0_gram787_left := by decide +kernel

private def box27686_0_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram787_run0 0 0 3 7 (131032225113194) true).map Grid.toRows)
private def box27686_0_gram787_right : Option (Grid 12) := box27686_0_gram787_rightRows.map Grid.ofRows
private theorem box27686_0_gram787_right_eq : splitChild? row27686Orientation.signs box27686_0_gram787_run0 0 0 3 7 (131032225113194) true = box27686_0_gram787_right := by decide +kernel

private def box27686_0_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram787_left.bind (run row27686Orientation.signs 4 0x9830a27380737031))).map Grid.toRows)
private def box27686_0_gram788_run0 : Option (Grid 12) := box27686_0_gram788_run0Rows.map Grid.ofRows
private theorem box27686_0_gram788_run0_eq : (box27686_0_gram787_left.bind (run row27686Orientation.signs 4 0x9830a27380737031)) = box27686_0_gram788_run0 := by decide +kernel

private theorem box27686_0_gram788_run : box27686_0_gram787_left.bind (run row27686Orientation.signs 4 0x9830a27380737031) = box27686_0_gram788_run0 :=
  box27686_0_gram788_run0_eq

private def box27686_0_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram788_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram788_left : Option (Grid 12) := box27686_0_gram788_leftRows.map Grid.ofRows
private theorem box27686_0_gram788_left_eq : splitChild? row27686Orientation.signs box27686_0_gram788_run0 0 0 1 10 (132586579960203) false = box27686_0_gram788_left := by decide +kernel

private def box27686_0_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram788_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram788_right : Option (Grid 12) := box27686_0_gram788_rightRows.map Grid.ofRows
private theorem box27686_0_gram788_right_eq : splitChild? row27686Orientation.signs box27686_0_gram788_run0 0 0 1 10 (132586579960203) true = box27686_0_gram788_right := by decide +kernel

private def box27686_0_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram788_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_0_gram789_run0 : Option (Grid 12) := box27686_0_gram789_run0Rows.map Grid.ofRows
private theorem box27686_0_gram789_run0_eq : (box27686_0_gram788_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_0_gram789_run0 := by decide +kernel

private theorem box27686_0_gram789_run : box27686_0_gram788_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_0_gram789_run0 :=
  box27686_0_gram789_run0_eq

private def box27686_0_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram789_run0 0 0 1 7 (-71722798293842) false).map Grid.toRows)
private def box27686_0_gram789_left : Option (Grid 12) := box27686_0_gram789_leftRows.map Grid.ofRows
private theorem box27686_0_gram789_left_eq : splitChild? row27686Orientation.signs box27686_0_gram789_run0 0 0 1 7 (-71722798293842) false = box27686_0_gram789_left := by decide +kernel

private def box27686_0_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram789_run0 0 0 1 7 (-71722798293842) true).map Grid.toRows)
private def box27686_0_gram789_right : Option (Grid 12) := box27686_0_gram789_rightRows.map Grid.ofRows
private theorem box27686_0_gram789_right_eq : splitChild? row27686Orientation.signs box27686_0_gram789_run0 0 0 1 7 (-71722798293842) true = box27686_0_gram789_right := by decide +kernel

private def box27686_0_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram789_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_0_gram790_run0 : Option (Grid 12) := box27686_0_gram790_run0Rows.map Grid.ofRows
private theorem box27686_0_gram790_run0_eq : (box27686_0_gram789_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_0_gram790_run0 := by decide +kernel

private theorem box27686_0_gram790_run : box27686_0_gram789_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_0_gram790_run0 :=
  box27686_0_gram790_run0_eq

def box27686_0_gram790 : Tree 12 := .close 2 0xa7517531
private theorem box27686_0_gram790_checked : box27686_0_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram789_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram790_run (by decide +kernel)

private def box27686_0_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram789_right.bind (run row27686Orientation.signs 32 0xa0949084804384a08490a980984080a4a0848043403184a08490984043a7807387a18741403184a0a49087a38493a983a3514351a0515031403198a0a940a375547153714351a0514031a0735073a37275a154a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_0_gram791_run0 : Option (Grid 12) := box27686_0_gram791_run0Rows.map Grid.ofRows
private theorem box27686_0_gram791_run0_eq : (box27686_0_gram789_right.bind (run row27686Orientation.signs 32 0xa0949084804384a08490a980984080a4a0848043403184a08490984043a7807387a18741403184a0a49087a38493a983a3514351a0515031403198a0a940a375547153714351a0514031a0735073a37275a154a1a471a3714371a2717031)) = box27686_0_gram791_run0 := by decide +kernel

private def box27686_0_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram791_run0.bind (run row27686Orientation.signs 15 0xa0949084804384a08490a980984080a4a0848043403184a08490984043a7))).map Grid.toRows)
private def box27686_0_gram791_run32 : Option (Grid 12) := box27686_0_gram791_run32Rows.map Grid.ofRows
private theorem box27686_0_gram791_run32_eq : (box27686_0_gram791_run0.bind (run row27686Orientation.signs 15 0xa0949084804384a08490a980984080a4a0848043403184a08490984043a7)) = box27686_0_gram791_run32 := by decide +kernel

private theorem box27686_0_gram791_run : box27686_0_gram789_right.bind (run row27686Orientation.signs 47 0xa0949084804384a08490a980984080a4a0848043403184a08490984043a7807387a18741403184a0a49087a38493a983a3514351a0515031403198a0a940a375547153714351a0514031a0735073a37275a154a1a471a3714371a2717031) = box27686_0_gram791_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa0949084804384a08490a980984080a4a0848043403184a08490984043a7807387a18741403184a0a49087a38493a983a3514351a0515031403198a0a940a375547153714351a0514031a0735073a37275a154a1a471a3714371a2717031 box27686_0_gram791_run0_eq (box27686_0_gram791_run32_eq)

def box27686_0_gram791 : Tree 12 := .close 47 0xa0949084804384a08490a980984080a4a0848043403184a08490984043a7807387a18741403184a0a49087a38493a983a3514351a0515031403198a0a940a375547153714351a0514031a0735073a37275a154a1a471a3714371a2717031
private theorem box27686_0_gram791_checked : box27686_0_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram789_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram791_run (by decide +kernel)

def box27686_0_gram789 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-71722798293842) box27686_0_gram790 box27686_0_gram791
private theorem box27686_0_gram789_checked : box27686_0_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram788_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram789_run box27686_0_gram789_left_eq box27686_0_gram789_right_eq box27686_0_gram790_checked box27686_0_gram791_checked

private def box27686_0_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram788_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_0_gram792_run0 : Option (Grid 12) := box27686_0_gram792_run0Rows.map Grid.ofRows
private theorem box27686_0_gram792_run0_eq : (box27686_0_gram788_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_0_gram792_run0 := by decide +kernel

private theorem box27686_0_gram792_run : box27686_0_gram788_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_0_gram792_run0 :=
  box27686_0_gram792_run0_eq

def box27686_0_gram792 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_0_gram792_checked : box27686_0_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram788_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram792_run (by decide +kernel)

def box27686_0_gram788 : Tree 12 := .split 4 0x9830a27380737031 1 10 (132586579960203) box27686_0_gram789 box27686_0_gram792
private theorem box27686_0_gram788_checked : box27686_0_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram787_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram788_run box27686_0_gram788_left_eq box27686_0_gram788_right_eq box27686_0_gram789_checked box27686_0_gram792_checked

private def box27686_0_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram787_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_0_gram793_run0 : Option (Grid 12) := box27686_0_gram793_run0Rows.map Grid.ofRows
private theorem box27686_0_gram793_run0_eq : (box27686_0_gram787_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_0_gram793_run0 := by decide +kernel

private theorem box27686_0_gram793_run : box27686_0_gram787_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_0_gram793_run0 :=
  box27686_0_gram793_run0_eq

def box27686_0_gram793 : Tree 12 := .close 2 0xa1757531
private theorem box27686_0_gram793_checked : box27686_0_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram787_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram793_run (by decide +kernel)

def box27686_0_gram787 : Tree 12 := .split 5 0x3210213075a132717531 3 7 (131032225113194) box27686_0_gram788 box27686_0_gram793
private theorem box27686_0_gram787_checked : box27686_0_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram786_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram787_run box27686_0_gram787_left_eq box27686_0_gram787_right_eq box27686_0_gram788_checked box27686_0_gram793_checked

private theorem box27686_0_gram794_run : box27686_0_gram786_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram786_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram786_right

private def box27686_0_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram786_right 0 0 3 7 (131032225113194) false).map Grid.toRows)
private def box27686_0_gram794_left : Option (Grid 12) := box27686_0_gram794_leftRows.map Grid.ofRows
private theorem box27686_0_gram794_left_eq : splitChild? row27686Orientation.signs box27686_0_gram786_right 0 0 3 7 (131032225113194) false = box27686_0_gram794_left := by decide +kernel

private def box27686_0_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram786_right 0 0 3 7 (131032225113194) true).map Grid.toRows)
private def box27686_0_gram794_right : Option (Grid 12) := box27686_0_gram794_rightRows.map Grid.ofRows
private theorem box27686_0_gram794_right_eq : splitChild? row27686Orientation.signs box27686_0_gram786_right 0 0 3 7 (131032225113194) true = box27686_0_gram794_right := by decide +kernel

private theorem box27686_0_gram795_run : box27686_0_gram794_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram794_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram794_left

private def box27686_0_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram794_left 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram795_left : Option (Grid 12) := box27686_0_gram795_leftRows.map Grid.ofRows
private theorem box27686_0_gram795_left_eq : splitChild? row27686Orientation.signs box27686_0_gram794_left 0 0 1 10 (132586579960203) false = box27686_0_gram795_left := by decide +kernel

private def box27686_0_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram794_left 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram795_right : Option (Grid 12) := box27686_0_gram795_rightRows.map Grid.ofRows
private theorem box27686_0_gram795_right_eq : splitChild? row27686Orientation.signs box27686_0_gram794_left 0 0 1 10 (132586579960203) true = box27686_0_gram795_right := by decide +kernel

private theorem box27686_0_gram796_run : box27686_0_gram795_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram795_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram795_left

private def box27686_0_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram795_left 0 0 1 7 (-32980851480554) false).map Grid.toRows)
private def box27686_0_gram796_left : Option (Grid 12) := box27686_0_gram796_leftRows.map Grid.ofRows
private theorem box27686_0_gram796_left_eq : splitChild? row27686Orientation.signs box27686_0_gram795_left 0 0 1 7 (-32980851480554) false = box27686_0_gram796_left := by decide +kernel

private def box27686_0_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram795_left 0 0 1 7 (-32980851480554) true).map Grid.toRows)
private def box27686_0_gram796_right : Option (Grid 12) := box27686_0_gram796_rightRows.map Grid.ofRows
private theorem box27686_0_gram796_right_eq : splitChild? row27686Orientation.signs box27686_0_gram795_left 0 0 1 7 (-32980851480554) true = box27686_0_gram796_right := by decide +kernel

private def box27686_0_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram796_left.bind (run row27686Orientation.signs 17 0xa27132709230213060725471a0517051327032a7a273507375a1a471a37187317031))).map Grid.toRows)
private def box27686_0_gram797_run0 : Option (Grid 12) := box27686_0_gram797_run0Rows.map Grid.ofRows
private theorem box27686_0_gram797_run0_eq : (box27686_0_gram796_left.bind (run row27686Orientation.signs 17 0xa27132709230213060725471a0517051327032a7a273507375a1a471a37187317031)) = box27686_0_gram797_run0 := by decide +kernel

private theorem box27686_0_gram797_run : box27686_0_gram796_left.bind (run row27686Orientation.signs 17 0xa27132709230213060725471a0517051327032a7a273507375a1a471a37187317031) = box27686_0_gram797_run0 :=
  box27686_0_gram797_run0_eq

private def box27686_0_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram797_run0 0 0 3 7 (118875495783396) false).map Grid.toRows)
private def box27686_0_gram797_left : Option (Grid 12) := box27686_0_gram797_leftRows.map Grid.ofRows
private theorem box27686_0_gram797_left_eq : splitChild? row27686Orientation.signs box27686_0_gram797_run0 0 0 3 7 (118875495783396) false = box27686_0_gram797_left := by decide +kernel

private def box27686_0_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram797_run0 0 0 3 7 (118875495783396) true).map Grid.toRows)
private def box27686_0_gram797_right : Option (Grid 12) := box27686_0_gram797_rightRows.map Grid.ofRows
private theorem box27686_0_gram797_right_eq : splitChild? row27686Orientation.signs box27686_0_gram797_run0 0 0 3 7 (118875495783396) true = box27686_0_gram797_right := by decide +kernel

private def box27686_0_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram797_left.bind (run row27686Orientation.signs 16 0x984084a08493807340319830213084a743a732a787a3a0738073a37170313270))).map Grid.toRows)
private def box27686_0_gram798_run0 : Option (Grid 12) := box27686_0_gram798_run0Rows.map Grid.ofRows
private theorem box27686_0_gram798_run0_eq : (box27686_0_gram797_left.bind (run row27686Orientation.signs 16 0x984084a08493807340319830213084a743a732a787a3a0738073a37170313270)) = box27686_0_gram798_run0 := by decide +kernel

private theorem box27686_0_gram798_run : box27686_0_gram797_left.bind (run row27686Orientation.signs 16 0x984084a08493807340319830213084a743a732a787a3a0738073a37170313270) = box27686_0_gram798_run0 :=
  box27686_0_gram798_run0_eq

private def box27686_0_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram798_run0 0 0 1 10 (120688909771574) false).map Grid.toRows)
private def box27686_0_gram798_left : Option (Grid 12) := box27686_0_gram798_leftRows.map Grid.ofRows
private theorem box27686_0_gram798_left_eq : splitChild? row27686Orientation.signs box27686_0_gram798_run0 0 0 1 10 (120688909771574) false = box27686_0_gram798_left := by decide +kernel

private def box27686_0_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram798_run0 0 0 1 10 (120688909771574) true).map Grid.toRows)
private def box27686_0_gram798_right : Option (Grid 12) := box27686_0_gram798_rightRows.map Grid.ofRows
private theorem box27686_0_gram798_right_eq : splitChild? row27686Orientation.signs box27686_0_gram798_run0 0 0 1 10 (120688909771574) true = box27686_0_gram798_right := by decide +kernel

private def box27686_0_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram798_left.bind (run row27686Orientation.signs 32 0x6054648284a042a06480824086b982a742a780739672647287a154a140818741973184a092a042a08490a980a4809174819397838273817380737692967287a14081a0518731503184a092a08490a9809840917481939783917380739753769296726072957153717051874195419731403184a092a08490a980a940984043a79174a9839783a073807387a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_0_gram799_run0 : Option (Grid 12) := box27686_0_gram799_run0Rows.map Grid.ofRows
private theorem box27686_0_gram799_run0_eq : (box27686_0_gram798_left.bind (run row27686Orientation.signs 32 0x6054648284a042a06480824086b982a742a780739672647287a154a140818741973184a092a042a08490a980a4809174819397838273817380737692967287a14081a0518731503184a092a08490a9809840917481939783917380739753769296726072957153717051874195419731403184a092a08490a980a940984043a79174a9839783a073807387a175a1a471a371a271a051)) = box27686_0_gram799_run0 := by decide +kernel

private def box27686_0_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram799_run0.bind (run row27686Orientation.signs 32 0x6054648284a042a06480824086b982a742a780739672647287a154a140818741973184a092a042a08490a980a4809174819397838273817380737692967287a14081a0518731503184a092a08490a980984091748193))).map Grid.toRows)
private def box27686_0_gram799_run32 : Option (Grid 12) := box27686_0_gram799_run32Rows.map Grid.ofRows
private theorem box27686_0_gram799_run32_eq : (box27686_0_gram799_run0.bind (run row27686Orientation.signs 32 0x6054648284a042a06480824086b982a742a780739672647287a154a140818741973184a092a042a08490a980a4809174819397838273817380737692967287a14081a0518731503184a092a08490a980984091748193)) = box27686_0_gram799_run32 := by decide +kernel

private def box27686_0_gram799_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram799_run32.bind (run row27686Orientation.signs 11 0x6054648284a042a06480824086b982a742a780739672))).map Grid.toRows)
private def box27686_0_gram799_run64 : Option (Grid 12) := box27686_0_gram799_run64Rows.map Grid.ofRows
private theorem box27686_0_gram799_run64_eq : (box27686_0_gram799_run32.bind (run row27686Orientation.signs 11 0x6054648284a042a06480824086b982a742a780739672)) = box27686_0_gram799_run64 := by decide +kernel

private theorem box27686_0_gram799_run : box27686_0_gram798_left.bind (run row27686Orientation.signs 75 0x6054648284a042a06480824086b982a742a780739672647287a154a140818741973184a092a042a08490a980a4809174819397838273817380737692967287a14081a0518731503184a092a08490a9809840917481939783917380739753769296726072957153717051874195419731403184a092a08490a980a940984043a79174a9839783a073807387a175a1a471a371a271a051) = box27686_0_gram799_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x6054648284a042a06480824086b982a742a780739672647287a154a140818741973184a092a042a08490a980a4809174819397838273817380737692967287a14081a0518731503184a092a08490a9809840917481939783917380739753769296726072957153717051874195419731403184a092a08490a980a940984043a79174a9839783a073807387a175a1a471a371a271a051 box27686_0_gram799_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x6054648284a042a06480824086b982a742a780739672647287a154a140818741973184a092a042a08490a980a4809174819397838273817380737692967287a14081a0518731503184a092a08490a980984091748193 box27686_0_gram799_run32_eq (box27686_0_gram799_run64_eq))

def box27686_0_gram799 : Tree 12 := .close 75 0x6054648284a042a06480824086b982a742a780739672647287a154a140818741973184a092a042a08490a980a4809174819397838273817380737692967287a14081a0518731503184a092a08490a9809840917481939783917380739753769296726072957153717051874195419731403184a092a08490a980a940984043a79174a9839783a073807387a175a1a471a371a271a051
private theorem box27686_0_gram799_checked : box27686_0_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram798_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram799_run (by decide +kernel)

private def box27686_0_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram798_right.bind (run row27686Orientation.signs 21 0x817661a587a3a672a372a2717621a3212130321021a761a5a271a6212130321032a721a761a5a371a271))).map Grid.toRows)
private def box27686_0_gram800_run0 : Option (Grid 12) := box27686_0_gram800_run0Rows.map Grid.ofRows
private theorem box27686_0_gram800_run0_eq : (box27686_0_gram798_right.bind (run row27686Orientation.signs 21 0x817661a587a3a672a372a2717621a3212130321021a761a5a271a6212130321032a721a761a5a371a271)) = box27686_0_gram800_run0 := by decide +kernel

private theorem box27686_0_gram800_run : box27686_0_gram798_right.bind (run row27686Orientation.signs 21 0x817661a587a3a672a372a2717621a3212130321021a761a5a271a6212130321032a721a761a5a371a271) = box27686_0_gram800_run0 :=
  box27686_0_gram800_run0_eq

def box27686_0_gram800 : Tree 12 := .close 21 0x817661a587a3a672a372a2717621a3212130321021a761a5a271a6212130321032a721a761a5a371a271
private theorem box27686_0_gram800_checked : box27686_0_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram798_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram800_run (by decide +kernel)

def box27686_0_gram798 : Tree 12 := .split 16 0x984084a08493807340319830213084a743a732a787a3a0738073a37170313270 1 10 (120688909771574) box27686_0_gram799 box27686_0_gram800
private theorem box27686_0_gram798_checked : box27686_0_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram797_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram798_run box27686_0_gram798_left_eq box27686_0_gram798_right_eq box27686_0_gram799_checked box27686_0_gram800_checked

private def box27686_0_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram797_right.bind (run row27686Orientation.signs 32 0x826182a02130321086b996b821a796a561a5a27195415431a621862182a0a980a94098402130321043a721a761a5a0738073a37287a19571a2714031a62184a08490a9802130612080739753914387a282a1a27182a0327098308230213084a743a732a78493a0738073a371437175317031))).map Grid.toRows)
private def box27686_0_gram801_run0 : Option (Grid 12) := box27686_0_gram801_run0Rows.map Grid.ofRows
private theorem box27686_0_gram801_run0_eq : (box27686_0_gram797_right.bind (run row27686Orientation.signs 32 0x826182a02130321086b996b821a796a561a5a27195415431a621862182a0a980a94098402130321043a721a761a5a0738073a37287a19571a2714031a62184a08490a9802130612080739753914387a282a1a27182a0327098308230213084a743a732a78493a0738073a371437175317031)) = box27686_0_gram801_run0 := by decide +kernel

private def box27686_0_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram801_run0.bind (run row27686Orientation.signs 25 0x826182a02130321086b996b821a796a561a5a27195415431a621862182a0a980a94098402130321043a721a761a5a0738073))).map Grid.toRows)
private def box27686_0_gram801_run32 : Option (Grid 12) := box27686_0_gram801_run32Rows.map Grid.ofRows
private theorem box27686_0_gram801_run32_eq : (box27686_0_gram801_run0.bind (run row27686Orientation.signs 25 0x826182a02130321086b996b821a796a561a5a27195415431a621862182a0a980a94098402130321043a721a761a5a0738073)) = box27686_0_gram801_run32 := by decide +kernel

private theorem box27686_0_gram801_run : box27686_0_gram797_right.bind (run row27686Orientation.signs 57 0x826182a02130321086b996b821a796a561a5a27195415431a621862182a0a980a94098402130321043a721a761a5a0738073a37287a19571a2714031a62184a08490a9802130612080739753914387a282a1a27182a0327098308230213084a743a732a78493a0738073a371437175317031) = box27686_0_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x826182a02130321086b996b821a796a561a5a27195415431a621862182a0a980a94098402130321043a721a761a5a0738073a37287a19571a2714031a62184a08490a9802130612080739753914387a282a1a27182a0327098308230213084a743a732a78493a0738073a371437175317031 box27686_0_gram801_run0_eq (box27686_0_gram801_run32_eq)

def box27686_0_gram801 : Tree 12 := .close 57 0x826182a02130321086b996b821a796a561a5a27195415431a621862182a0a980a94098402130321043a721a761a5a0738073a37287a19571a2714031a62184a08490a9802130612080739753914387a282a1a27182a0327098308230213084a743a732a78493a0738073a371437175317031
private theorem box27686_0_gram801_checked : box27686_0_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram797_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram801_run (by decide +kernel)

def box27686_0_gram797 : Tree 12 := .split 17 0xa27132709230213060725471a0517051327032a7a273507375a1a471a37187317031 3 7 (118875495783396) box27686_0_gram798 box27686_0_gram801
private theorem box27686_0_gram797_checked : box27686_0_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram796_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram797_run box27686_0_gram797_left_eq box27686_0_gram797_right_eq box27686_0_gram798_checked box27686_0_gram801_checked

private def box27686_0_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram796_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_0_gram802_run0 : Option (Grid 12) := box27686_0_gram802_run0Rows.map Grid.ofRows
private theorem box27686_0_gram802_run0_eq : (box27686_0_gram796_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_0_gram802_run0 := by decide +kernel

private theorem box27686_0_gram802_run : box27686_0_gram796_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_0_gram802_run0 :=
  box27686_0_gram802_run0_eq

def box27686_0_gram802 : Tree 12 := .close 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_0_gram802_checked : box27686_0_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram796_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram802_run (by decide +kernel)

def box27686_0_gram796 : Tree 12 := .split 0 0x0 1 7 (-32980851480554) box27686_0_gram797 box27686_0_gram802
private theorem box27686_0_gram796_checked : box27686_0_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram796_run box27686_0_gram796_left_eq box27686_0_gram796_right_eq box27686_0_gram797_checked box27686_0_gram802_checked

private def box27686_0_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram795_right.bind (run row27686Orientation.signs 12 0x2130321032a7a3515341213043a732a7a351a27354a1a471))).map Grid.toRows)
private def box27686_0_gram803_run0 : Option (Grid 12) := box27686_0_gram803_run0Rows.map Grid.ofRows
private theorem box27686_0_gram803_run0_eq : (box27686_0_gram795_right.bind (run row27686Orientation.signs 12 0x2130321032a7a3515341213043a732a7a351a27354a1a471)) = box27686_0_gram803_run0 := by decide +kernel

private theorem box27686_0_gram803_run : box27686_0_gram795_right.bind (run row27686Orientation.signs 12 0x2130321032a7a3515341213043a732a7a351a27354a1a471) = box27686_0_gram803_run0 :=
  box27686_0_gram803_run0_eq

private def box27686_0_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram803_run0 0 0 1 7 (-32980851480554) false).map Grid.toRows)
private def box27686_0_gram803_left : Option (Grid 12) := box27686_0_gram803_leftRows.map Grid.ofRows
private theorem box27686_0_gram803_left_eq : splitChild? row27686Orientation.signs box27686_0_gram803_run0 0 0 1 7 (-32980851480554) false = box27686_0_gram803_left := by decide +kernel

private def box27686_0_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram803_run0 0 0 1 7 (-32980851480554) true).map Grid.toRows)
private def box27686_0_gram803_right : Option (Grid 12) := box27686_0_gram803_rightRows.map Grid.ofRows
private theorem box27686_0_gram803_right_eq : splitChild? row27686Orientation.signs box27686_0_gram803_run0 0 0 1 7 (-32980851480554) true = box27686_0_gram803_right := by decide +kernel

private def box27686_0_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram803_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_0_gram804_run0 : Option (Grid 12) := box27686_0_gram804_run0Rows.map Grid.ofRows
private theorem box27686_0_gram804_run0_eq : (box27686_0_gram803_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210)) = box27686_0_gram804_run0 := by decide +kernel

private theorem box27686_0_gram804_run : box27686_0_gram803_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210) = box27686_0_gram804_run0 :=
  box27686_0_gram804_run0_eq

def box27686_0_gram804 : Tree 12 := .close 11 0x10a3a372a2712130321032a721a7a371a27121303210
private theorem box27686_0_gram804_checked : box27686_0_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram804_run (by decide +kernel)

private def box27686_0_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram803_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_0_gram805_run0 : Option (Grid 12) := box27686_0_gram805_run0Rows.map Grid.ofRows
private theorem box27686_0_gram805_run0_eq : (box27686_0_gram803_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_0_gram805_run0 := by decide +kernel

private theorem box27686_0_gram805_run : box27686_0_gram803_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_0_gram805_run0 :=
  box27686_0_gram805_run0_eq

def box27686_0_gram805 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_0_gram805_checked : box27686_0_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram805_run (by decide +kernel)

def box27686_0_gram803 : Tree 12 := .split 12 0x2130321032a7a3515341213043a732a7a351a27354a1a471 1 7 (-32980851480554) box27686_0_gram804 box27686_0_gram805
private theorem box27686_0_gram803_checked : box27686_0_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram803_run box27686_0_gram803_left_eq box27686_0_gram803_right_eq box27686_0_gram804_checked box27686_0_gram805_checked

def box27686_0_gram795 : Tree 12 := .split 0 0x0 1 10 (132586579960203) box27686_0_gram796 box27686_0_gram803
private theorem box27686_0_gram795_checked : box27686_0_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram794_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram795_run box27686_0_gram795_left_eq box27686_0_gram795_right_eq box27686_0_gram796_checked box27686_0_gram803_checked

private def box27686_0_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram794_right.bind (run row27686Orientation.signs 19 0x321054312130321043a7a372a271a451543121303210a273213032108273213032a743718731))).map Grid.toRows)
private def box27686_0_gram806_run0 : Option (Grid 12) := box27686_0_gram806_run0Rows.map Grid.ofRows
private theorem box27686_0_gram806_run0_eq : (box27686_0_gram794_right.bind (run row27686Orientation.signs 19 0x321054312130321043a7a372a271a451543121303210a273213032108273213032a743718731)) = box27686_0_gram806_run0 := by decide +kernel

private theorem box27686_0_gram806_run : box27686_0_gram794_right.bind (run row27686Orientation.signs 19 0x321054312130321043a7a372a271a451543121303210a273213032108273213032a743718731) = box27686_0_gram806_run0 :=
  box27686_0_gram806_run0_eq

private def box27686_0_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram806_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram806_left : Option (Grid 12) := box27686_0_gram806_leftRows.map Grid.ofRows
private theorem box27686_0_gram806_left_eq : splitChild? row27686Orientation.signs box27686_0_gram806_run0 0 0 1 10 (132586579960203) false = box27686_0_gram806_left := by decide +kernel

private def box27686_0_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram806_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram806_right : Option (Grid 12) := box27686_0_gram806_rightRows.map Grid.ofRows
private theorem box27686_0_gram806_right_eq : splitChild? row27686Orientation.signs box27686_0_gram806_run0 0 0 1 10 (132586579960203) true = box27686_0_gram806_right := by decide +kernel

private def box27686_0_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram806_left.bind (run row27686Orientation.signs 32 0x96b898b696759753867195417621532198a0a9402130321032a761a5a983405154315031a621a3215321a02198a0a980a94098302130321043a732a78073914370a2a3726152703287a152a1a271a94152314031a321a0212130321043a732a7914387a2a37282a1a2718271a32182302130321032a7a271a3212130321032a7a051a321213032a7504375a154a1a271a351))).map Grid.toRows)
private def box27686_0_gram807_run0 : Option (Grid 12) := box27686_0_gram807_run0Rows.map Grid.ofRows
private theorem box27686_0_gram807_run0_eq : (box27686_0_gram806_left.bind (run row27686Orientation.signs 32 0x96b898b696759753867195417621532198a0a9402130321032a761a5a983405154315031a621a3215321a02198a0a980a94098302130321043a732a78073914370a2a3726152703287a152a1a271a94152314031a321a0212130321043a732a7914387a2a37282a1a2718271a32182302130321032a7a271a3212130321032a7a051a321213032a7504375a154a1a271a351)) = box27686_0_gram807_run0 := by decide +kernel

private def box27686_0_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram807_run0.bind (run row27686Orientation.signs 32 0x96b898b696759753867195417621532198a0a9402130321032a761a5a983405154315031a621a3215321a02198a0a980a94098302130321043a732a78073914370a2a3726152703287a152a1a271a9415231))).map Grid.toRows)
private def box27686_0_gram807_run32 : Option (Grid 12) := box27686_0_gram807_run32Rows.map Grid.ofRows
private theorem box27686_0_gram807_run32_eq : (box27686_0_gram807_run0.bind (run row27686Orientation.signs 32 0x96b898b696759753867195417621532198a0a9402130321032a761a5a983405154315031a621a3215321a02198a0a980a94098302130321043a732a78073914370a2a3726152703287a152a1a271a9415231)) = box27686_0_gram807_run32 := by decide +kernel

private def box27686_0_gram807_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram807_run32.bind (run row27686Orientation.signs 9 0x96b898b696759753867195417621532198a0))).map Grid.toRows)
private def box27686_0_gram807_run64 : Option (Grid 12) := box27686_0_gram807_run64Rows.map Grid.ofRows
private theorem box27686_0_gram807_run64_eq : (box27686_0_gram807_run32.bind (run row27686Orientation.signs 9 0x96b898b696759753867195417621532198a0)) = box27686_0_gram807_run64 := by decide +kernel

private theorem box27686_0_gram807_run : box27686_0_gram806_left.bind (run row27686Orientation.signs 73 0x96b898b696759753867195417621532198a0a9402130321032a761a5a983405154315031a621a3215321a02198a0a980a94098302130321043a732a78073914370a2a3726152703287a152a1a271a94152314031a321a0212130321043a732a7914387a2a37282a1a2718271a32182302130321032a7a271a3212130321032a7a051a321213032a7504375a154a1a271a351) = box27686_0_gram807_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x96b898b696759753867195417621532198a0a9402130321032a761a5a983405154315031a621a3215321a02198a0a980a94098302130321043a732a78073914370a2a3726152703287a152a1a271a94152314031a321a0212130321043a732a7914387a2a37282a1a2718271a32182302130321032a7a271a3212130321032a7a051a321213032a7504375a154a1a271a351 box27686_0_gram807_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x96b898b696759753867195417621532198a0a9402130321032a761a5a983405154315031a621a3215321a02198a0a980a94098302130321043a732a78073914370a2a3726152703287a152a1a271a9415231 box27686_0_gram807_run32_eq (box27686_0_gram807_run64_eq))

def box27686_0_gram807 : Tree 12 := .close 73 0x96b898b696759753867195417621532198a0a9402130321032a761a5a983405154315031a621a3215321a02198a0a980a94098302130321043a732a78073914370a2a3726152703287a152a1a271a94152314031a321a0212130321043a732a7914387a2a37282a1a2718271a32182302130321032a7a271a3212130321032a7a051a321213032a7504375a154a1a271a351
private theorem box27686_0_gram807_checked : box27686_0_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram806_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram807_run (by decide +kernel)

private def box27686_0_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram806_right.bind (run row27686Orientation.signs 14 0xa251a2415231a4214230213043a742a732a7a372a271a451a3514031))).map Grid.toRows)
private def box27686_0_gram808_run0 : Option (Grid 12) := box27686_0_gram808_run0Rows.map Grid.ofRows
private theorem box27686_0_gram808_run0_eq : (box27686_0_gram806_right.bind (run row27686Orientation.signs 14 0xa251a2415231a4214230213043a742a732a7a372a271a451a3514031)) = box27686_0_gram808_run0 := by decide +kernel

private theorem box27686_0_gram808_run : box27686_0_gram806_right.bind (run row27686Orientation.signs 14 0xa251a2415231a4214230213043a742a732a7a372a271a451a3514031) = box27686_0_gram808_run0 :=
  box27686_0_gram808_run0_eq

def box27686_0_gram808 : Tree 12 := .close 14 0xa251a2415231a4214230213043a742a732a7a372a271a451a3514031
private theorem box27686_0_gram808_checked : box27686_0_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram806_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram808_run (by decide +kernel)

def box27686_0_gram806 : Tree 12 := .split 19 0x321054312130321043a7a372a271a451543121303210a273213032108273213032a743718731 1 10 (132586579960203) box27686_0_gram807 box27686_0_gram808
private theorem box27686_0_gram806_checked : box27686_0_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram794_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram806_run box27686_0_gram806_left_eq box27686_0_gram806_right_eq box27686_0_gram807_checked box27686_0_gram808_checked

def box27686_0_gram794 : Tree 12 := .split 0 0x0 3 7 (131032225113194) box27686_0_gram795 box27686_0_gram806
private theorem box27686_0_gram794_checked : box27686_0_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram786_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram794_run box27686_0_gram794_left_eq box27686_0_gram794_right_eq box27686_0_gram795_checked box27686_0_gram806_checked

def box27686_0_gram786 : Tree 12 := .split 0 0x0 1 7 (-52351824887198) box27686_0_gram787 box27686_0_gram794
private theorem box27686_0_gram786_checked : box27686_0_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram785_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram786_run box27686_0_gram786_left_eq box27686_0_gram786_right_eq box27686_0_gram787_checked box27686_0_gram794_checked

private def box27686_0_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram785_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_0_gram809_run0 : Option (Grid 12) := box27686_0_gram809_run0Rows.map Grid.ofRows
private theorem box27686_0_gram809_run0_eq : (box27686_0_gram785_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_0_gram809_run0 := by decide +kernel

private theorem box27686_0_gram809_run : box27686_0_gram785_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_0_gram809_run0 :=
  box27686_0_gram809_run0_eq

def box27686_0_gram809 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_0_gram809_checked : box27686_0_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram785_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram809_run (by decide +kernel)

def box27686_0_gram785 : Tree 12 := .split 0 0x0 1 10 (156381920337462) box27686_0_gram786 box27686_0_gram809
private theorem box27686_0_gram785_checked : box27686_0_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram784_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram785_run box27686_0_gram785_left_eq box27686_0_gram785_right_eq box27686_0_gram786_checked box27686_0_gram809_checked

private def box27686_0_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram784_right.bind (run row27686Orientation.signs 4 0x703171a570937531))).map Grid.toRows)
private def box27686_0_gram810_run0 : Option (Grid 12) := box27686_0_gram810_run0Rows.map Grid.ofRows
private theorem box27686_0_gram810_run0_eq : (box27686_0_gram784_right.bind (run row27686Orientation.signs 4 0x703171a570937531)) = box27686_0_gram810_run0 := by decide +kernel

private theorem box27686_0_gram810_run : box27686_0_gram784_right.bind (run row27686Orientation.signs 4 0x703171a570937531) = box27686_0_gram810_run0 :=
  box27686_0_gram810_run0_eq

def box27686_0_gram810 : Tree 12 := .close 4 0x703171a570937531
private theorem box27686_0_gram810_checked : box27686_0_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram810_run (by decide +kernel)

def box27686_0_gram784 : Tree 12 := .split 0 0x0 3 7 (155345683772789) box27686_0_gram785 box27686_0_gram810
private theorem box27686_0_gram784_checked : box27686_0_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram782_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram784_run box27686_0_gram784_left_eq box27686_0_gram784_right_eq box27686_0_gram785_checked box27686_0_gram810_checked

def box27686_0_gram782 : Tree 12 := .split 1 0xa351 1 7 (-91093771700485) box27686_0_gram783 box27686_0_gram784
theorem box27686_0_gram782_checked : box27686_0_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram782_run box27686_0_gram782_left_eq box27686_0_gram782_right_eq box27686_0_gram783_checked box27686_0_gram784_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
