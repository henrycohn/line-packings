module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram441_run : box27686_29_gram435_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram435_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram435_right

private def box27686_29_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram435_right 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram441_left : Option (Grid 12) := box27686_29_gram441_leftRows.map Grid.ofRows
private theorem box27686_29_gram441_left_eq : splitChild? row27686Orientation.signs box27686_29_gram435_right 0 0 1 7 (-96827986068340) false = box27686_29_gram441_left := by decide +kernel

private def box27686_29_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram435_right 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram441_right : Option (Grid 12) := box27686_29_gram441_rightRows.map Grid.ofRows
private theorem box27686_29_gram441_right_eq : splitChild? row27686Orientation.signs box27686_29_gram435_right 0 0 1 7 (-96827986068340) true = box27686_29_gram441_right := by decide +kernel

private def box27686_29_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram441_left.bind (run row27686Orientation.signs 5 0xa941437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram442_run0 : Option (Grid 12) := box27686_29_gram442_run0Rows.map Grid.ofRows
private theorem box27686_29_gram442_run0_eq : (box27686_29_gram441_left.bind (run row27686Orientation.signs 5 0xa941437575a154a1a471)) = box27686_29_gram442_run0 := by decide +kernel

private theorem box27686_29_gram442_run : box27686_29_gram441_left.bind (run row27686Orientation.signs 5 0xa941437575a154a1a471) = box27686_29_gram442_run0 :=
  box27686_29_gram442_run0_eq

private def box27686_29_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram442_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram442_left : Option (Grid 12) := box27686_29_gram442_leftRows.map Grid.ofRows
private theorem box27686_29_gram442_left_eq : splitChild? row27686Orientation.signs box27686_29_gram442_run0 0 0 3 7 (9634827184666) false = box27686_29_gram442_left := by decide +kernel

private def box27686_29_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram442_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram442_right : Option (Grid 12) := box27686_29_gram442_rightRows.map Grid.ofRows
private theorem box27686_29_gram442_right_eq : splitChild? row27686Orientation.signs box27686_29_gram442_run0 0 0 3 7 (9634827184666) true = box27686_29_gram442_right := by decide +kernel

private def box27686_29_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram442_left.bind (run row27686Orientation.signs 4 0x9143a37143717031))).map Grid.toRows)
private def box27686_29_gram443_run0 : Option (Grid 12) := box27686_29_gram443_run0Rows.map Grid.ofRows
private theorem box27686_29_gram443_run0_eq : (box27686_29_gram442_left.bind (run row27686Orientation.signs 4 0x9143a37143717031)) = box27686_29_gram443_run0 := by decide +kernel

private theorem box27686_29_gram443_run : box27686_29_gram442_left.bind (run row27686Orientation.signs 4 0x9143a37143717031) = box27686_29_gram443_run0 :=
  box27686_29_gram443_run0_eq

private def box27686_29_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram443_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram443_left : Option (Grid 12) := box27686_29_gram443_leftRows.map Grid.ofRows
private theorem box27686_29_gram443_left_eq : splitChild? row27686Orientation.signs box27686_29_gram443_run0 0 0 1 10 (108078129635756) false = box27686_29_gram443_left := by decide +kernel

private def box27686_29_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram443_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram443_right : Option (Grid 12) := box27686_29_gram443_rightRows.map Grid.ofRows
private theorem box27686_29_gram443_right_eq : splitChild? row27686Orientation.signs box27686_29_gram443_run0 0 0 1 10 (108078129635756) true = box27686_29_gram443_right := by decide +kernel

private def box27686_29_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram443_left.bind (run row27686Orientation.signs 19 0x7193978387a181909174978387a19810917497838173807387a198108173807387a187a3a371))).map Grid.toRows)
private def box27686_29_gram444_run0 : Option (Grid 12) := box27686_29_gram444_run0Rows.map Grid.ofRows
private theorem box27686_29_gram444_run0_eq : (box27686_29_gram443_left.bind (run row27686Orientation.signs 19 0x7193978387a181909174978387a19810917497838173807387a198108173807387a187a3a371)) = box27686_29_gram444_run0 := by decide +kernel

private theorem box27686_29_gram444_run : box27686_29_gram443_left.bind (run row27686Orientation.signs 19 0x7193978387a181909174978387a19810917497838173807387a198108173807387a187a3a371) = box27686_29_gram444_run0 :=
  box27686_29_gram444_run0_eq

def box27686_29_gram444 : Tree 12 := .close 19 0x7193978387a181909174978387a19810917497838173807387a198108173807387a187a3a371
private theorem box27686_29_gram444_checked : box27686_29_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram443_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram444_run (by decide +kernel)

private def box27686_29_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram443_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471))).map Grid.toRows)
private def box27686_29_gram445_run0 : Option (Grid 12) := box27686_29_gram445_run0Rows.map Grid.ofRows
private theorem box27686_29_gram445_run0_eq : (box27686_29_gram443_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471)) = box27686_29_gram445_run0 := by decide +kernel

private theorem box27686_29_gram445_run : box27686_29_gram443_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471) = box27686_29_gram445_run0 :=
  box27686_29_gram445_run0_eq

private def box27686_29_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram445_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram445_left : Option (Grid 12) := box27686_29_gram445_leftRows.map Grid.ofRows
private theorem box27686_29_gram445_left_eq : splitChild? row27686Orientation.signs box27686_29_gram445_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram445_left := by decide +kernel

private def box27686_29_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram445_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram445_right : Option (Grid 12) := box27686_29_gram445_rightRows.map Grid.ofRows
private theorem box27686_29_gram445_right_eq : splitChild? row27686Orientation.signs box27686_29_gram445_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram445_right := by decide +kernel

private def box27686_29_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram445_left.bind (run row27686Orientation.signs 12 0xa094a983a0739871a341974087a3a471a371437197317031))).map Grid.toRows)
private def box27686_29_gram446_run0 : Option (Grid 12) := box27686_29_gram446_run0Rows.map Grid.ofRows
private theorem box27686_29_gram446_run0_eq : (box27686_29_gram445_left.bind (run row27686Orientation.signs 12 0xa094a983a0739871a341974087a3a471a371437197317031)) = box27686_29_gram446_run0 := by decide +kernel

private theorem box27686_29_gram446_run : box27686_29_gram445_left.bind (run row27686Orientation.signs 12 0xa094a983a0739871a341974087a3a471a371437197317031) = box27686_29_gram446_run0 :=
  box27686_29_gram446_run0_eq

def box27686_29_gram446 : Tree 12 := .close 12 0xa094a983a0739871a341974087a3a471a371437197317031
private theorem box27686_29_gram446_checked : box27686_29_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram446_run (by decide +kernel)

private def box27686_29_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram445_right.bind (run row27686Orientation.signs 32 0xa98398738741a3419731a490a370a94090a4a09487a390a38493a9839783a0737051a3414031a9409810a07380735073914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram447_run0 : Option (Grid 12) := box27686_29_gram447_run0Rows.map Grid.ofRows
private theorem box27686_29_gram447_run0_eq : (box27686_29_gram445_right.bind (run row27686Orientation.signs 32 0xa98398738741a3419731a490a370a94090a4a09487a390a38493a9839783a0737051a3414031a9409810a07380735073914387a175a1a471a371537143717031)) = box27686_29_gram447_run0 := by decide +kernel

private theorem box27686_29_gram447_run : box27686_29_gram445_right.bind (run row27686Orientation.signs 32 0xa98398738741a3419731a490a370a94090a4a09487a390a38493a9839783a0737051a3414031a9409810a07380735073914387a175a1a471a371537143717031) = box27686_29_gram447_run0 :=
  box27686_29_gram447_run0_eq

def box27686_29_gram447 : Tree 12 := .close 32 0xa98398738741a3419731a490a370a94090a4a09487a390a38493a9839783a0737051a3414031a9409810a07380735073914387a175a1a471a371537143717031
private theorem box27686_29_gram447_checked : box27686_29_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram445_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram447_run (by decide +kernel)

def box27686_29_gram445 : Tree 12 := .split 4 0x87a3a34175a1a471 1 7 (-108078129635757) box27686_29_gram446 box27686_29_gram447
private theorem box27686_29_gram445_checked : box27686_29_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram443_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram445_run box27686_29_gram445_left_eq box27686_29_gram445_right_eq box27686_29_gram446_checked box27686_29_gram447_checked

def box27686_29_gram443 : Tree 12 := .split 4 0x9143a37143717031 1 10 (108078129635756) box27686_29_gram444 box27686_29_gram445
private theorem box27686_29_gram443_checked : box27686_29_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram442_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram443_run box27686_29_gram443_left_eq box27686_29_gram443_right_eq box27686_29_gram444_checked box27686_29_gram445_checked

private def box27686_29_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram442_right.bind (run row27686Orientation.signs 4 0x4031914343717031))).map Grid.toRows)
private def box27686_29_gram448_run0 : Option (Grid 12) := box27686_29_gram448_run0Rows.map Grid.ofRows
private theorem box27686_29_gram448_run0_eq : (box27686_29_gram442_right.bind (run row27686Orientation.signs 4 0x4031914343717031)) = box27686_29_gram448_run0 := by decide +kernel

private theorem box27686_29_gram448_run : box27686_29_gram442_right.bind (run row27686Orientation.signs 4 0x4031914343717031) = box27686_29_gram448_run0 :=
  box27686_29_gram448_run0_eq

private def box27686_29_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram448_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram448_left : Option (Grid 12) := box27686_29_gram448_leftRows.map Grid.ofRows
private theorem box27686_29_gram448_left_eq : splitChild? row27686Orientation.signs box27686_29_gram448_run0 0 0 1 10 (108078129635756) false = box27686_29_gram448_left := by decide +kernel

private def box27686_29_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram448_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram448_right : Option (Grid 12) := box27686_29_gram448_rightRows.map Grid.ofRows
private theorem box27686_29_gram448_right_eq : splitChild? row27686Orientation.signs box27686_29_gram448_run0 0 0 1 10 (108078129635756) true = box27686_29_gram448_right := by decide +kernel

private def box27686_29_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram448_left.bind (run row27686Orientation.signs 18 0x987387a19731819098109174978398a0a9409810a983a073807387a1a34187a3a471a371))).map Grid.toRows)
private def box27686_29_gram449_run0 : Option (Grid 12) := box27686_29_gram449_run0Rows.map Grid.ofRows
private theorem box27686_29_gram449_run0_eq : (box27686_29_gram448_left.bind (run row27686Orientation.signs 18 0x987387a19731819098109174978398a0a9409810a983a073807387a1a34187a3a471a371)) = box27686_29_gram449_run0 := by decide +kernel

private theorem box27686_29_gram449_run : box27686_29_gram448_left.bind (run row27686Orientation.signs 18 0x987387a19731819098109174978398a0a9409810a983a073807387a1a34187a3a471a371) = box27686_29_gram449_run0 :=
  box27686_29_gram449_run0_eq

def box27686_29_gram449 : Tree 12 := .close 18 0x987387a19731819098109174978398a0a9409810a983a073807387a1a34187a3a471a371
private theorem box27686_29_gram449_checked : box27686_29_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram448_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram449_run (by decide +kernel)

private def box27686_29_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram448_right.bind (run row27686Orientation.signs 32 0x9840847184a787938493984084a78793984084a787938493984097409741917497a38493a9839173984097a38493a9839840849384a09840981084a584938573807387a1a94087a3a073a0517051a341507385a175a154a1a471))).map Grid.toRows)
private def box27686_29_gram450_run0 : Option (Grid 12) := box27686_29_gram450_run0Rows.map Grid.ofRows
private theorem box27686_29_gram450_run0_eq : (box27686_29_gram448_right.bind (run row27686Orientation.signs 32 0x9840847184a787938493984084a78793984084a787938493984097409741917497a38493a9839173984097a38493a9839840849384a09840981084a584938573807387a1a94087a3a073a0517051a341507385a175a154a1a471)) = box27686_29_gram450_run0 := by decide +kernel

private def box27686_29_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram450_run0.bind (run row27686Orientation.signs 13 0x9840847184a787938493984084a78793984084a7879384939840))).map Grid.toRows)
private def box27686_29_gram450_run32 : Option (Grid 12) := box27686_29_gram450_run32Rows.map Grid.ofRows
private theorem box27686_29_gram450_run32_eq : (box27686_29_gram450_run0.bind (run row27686Orientation.signs 13 0x9840847184a787938493984084a78793984084a7879384939840)) = box27686_29_gram450_run32 := by decide +kernel

private theorem box27686_29_gram450_run : box27686_29_gram448_right.bind (run row27686Orientation.signs 45 0x9840847184a787938493984084a78793984084a787938493984097409741917497a38493a9839173984097a38493a9839840849384a09840981084a584938573807387a1a94087a3a073a0517051a341507385a175a154a1a471) = box27686_29_gram450_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9840847184a787938493984084a78793984084a787938493984097409741917497a38493a9839173984097a38493a9839840849384a09840981084a584938573807387a1a94087a3a073a0517051a341507385a175a154a1a471 box27686_29_gram450_run0_eq (box27686_29_gram450_run32_eq)

private def box27686_29_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram450_run32 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram450_left : Option (Grid 12) := box27686_29_gram450_leftRows.map Grid.ofRows
private theorem box27686_29_gram450_left_eq : splitChild? row27686Orientation.signs box27686_29_gram450_run32 0 0 1 7 (-108078129635757) false = box27686_29_gram450_left := by decide +kernel

private def box27686_29_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram450_run32 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram450_right : Option (Grid 12) := box27686_29_gram450_rightRows.map Grid.ofRows
private theorem box27686_29_gram450_right_eq : splitChild? row27686Orientation.signs box27686_29_gram450_run32 0 0 1 7 (-108078129635757) true = box27686_29_gram450_right := by decide +kernel

private def box27686_29_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram450_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_29_gram451_run0 : Option (Grid 12) := box27686_29_gram451_run0Rows.map Grid.ofRows
private theorem box27686_29_gram451_run0_eq : (box27686_29_gram450_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_29_gram451_run0 := by decide +kernel

private theorem box27686_29_gram451_run : box27686_29_gram450_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_29_gram451_run0 :=
  box27686_29_gram451_run0_eq

def box27686_29_gram451 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_29_gram451_checked : box27686_29_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram450_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram451_run (by decide +kernel)

private def box27686_29_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram450_right.bind (run row27686Orientation.signs 12 0x40a880a4a0948493a983a0738073a471a371437187417031))).map Grid.toRows)
private def box27686_29_gram452_run0 : Option (Grid 12) := box27686_29_gram452_run0Rows.map Grid.ofRows
private theorem box27686_29_gram452_run0_eq : (box27686_29_gram450_right.bind (run row27686Orientation.signs 12 0x40a880a4a0948493a983a0738073a471a371437187417031)) = box27686_29_gram452_run0 := by decide +kernel

private theorem box27686_29_gram452_run : box27686_29_gram450_right.bind (run row27686Orientation.signs 12 0x40a880a4a0948493a983a0738073a471a371437187417031) = box27686_29_gram452_run0 :=
  box27686_29_gram452_run0_eq

def box27686_29_gram452 : Tree 12 := .close 12 0x40a880a4a0948493a983a0738073a471a371437187417031
private theorem box27686_29_gram452_checked : box27686_29_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram450_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram452_run (by decide +kernel)

def box27686_29_gram450 : Tree 12 := .split 45 0x9840847184a787938493984084a78793984084a787938493984097409741917497a38493a9839173984097a38493a9839840849384a09840981084a584938573807387a1a94087a3a073a0517051a341507385a175a154a1a471 1 7 (-108078129635757) box27686_29_gram451 box27686_29_gram452
private theorem box27686_29_gram450_checked : box27686_29_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram448_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram450_run box27686_29_gram450_left_eq box27686_29_gram450_right_eq box27686_29_gram451_checked box27686_29_gram452_checked

def box27686_29_gram448 : Tree 12 := .split 4 0x4031914343717031 1 10 (108078129635756) box27686_29_gram449 box27686_29_gram450
private theorem box27686_29_gram448_checked : box27686_29_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram442_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram448_run box27686_29_gram448_left_eq box27686_29_gram448_right_eq box27686_29_gram449_checked box27686_29_gram450_checked

def box27686_29_gram442 : Tree 12 := .split 5 0xa941437575a154a1a471 3 7 (9634827184666) box27686_29_gram443 box27686_29_gram448
private theorem box27686_29_gram442_checked : box27686_29_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram441_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram442_run box27686_29_gram442_left_eq box27686_29_gram442_right_eq box27686_29_gram443_checked box27686_29_gram448_checked

private def box27686_29_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram441_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371))).map Grid.toRows)
private def box27686_29_gram453_run0 : Option (Grid 12) := box27686_29_gram453_run0Rows.map Grid.ofRows
private theorem box27686_29_gram453_run0_eq : (box27686_29_gram441_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371)) = box27686_29_gram453_run0 := by decide +kernel

private theorem box27686_29_gram453_run : box27686_29_gram441_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371) = box27686_29_gram453_run0 :=
  box27686_29_gram453_run0_eq

private def box27686_29_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram453_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram453_left : Option (Grid 12) := box27686_29_gram453_leftRows.map Grid.ofRows
private theorem box27686_29_gram453_left_eq : splitChild? row27686Orientation.signs box27686_29_gram453_run0 0 0 3 7 (9634827184666) false = box27686_29_gram453_left := by decide +kernel

private def box27686_29_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram453_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram453_right : Option (Grid 12) := box27686_29_gram453_rightRows.map Grid.ofRows
private theorem box27686_29_gram453_right_eq : splitChild? row27686Orientation.signs box27686_29_gram453_run0 0 0 3 7 (9634827184666) true = box27686_29_gram453_right := by decide +kernel

private def box27686_29_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram453_left.bind (run row27686Orientation.signs 6 0x923087a39143437170313270))).map Grid.toRows)
private def box27686_29_gram454_run0 : Option (Grid 12) := box27686_29_gram454_run0Rows.map Grid.ofRows
private theorem box27686_29_gram454_run0_eq : (box27686_29_gram453_left.bind (run row27686Orientation.signs 6 0x923087a39143437170313270)) = box27686_29_gram454_run0 := by decide +kernel

private theorem box27686_29_gram454_run : box27686_29_gram453_left.bind (run row27686Orientation.signs 6 0x923087a39143437170313270) = box27686_29_gram454_run0 :=
  box27686_29_gram454_run0_eq

private def box27686_29_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram454_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram454_left : Option (Grid 12) := box27686_29_gram454_leftRows.map Grid.ofRows
private theorem box27686_29_gram454_left_eq : splitChild? row27686Orientation.signs box27686_29_gram454_run0 0 0 1 10 (108078129635756) false = box27686_29_gram454_left := by decide +kernel

private def box27686_29_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram454_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram454_right : Option (Grid 12) := box27686_29_gram454_rightRows.map Grid.ofRows
private theorem box27686_29_gram454_right_eq : splitChild? row27686Orientation.signs box27686_29_gram454_run0 0 0 1 10 (108078129635756) true = box27686_29_gram454_right := by decide +kernel

private def box27686_29_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram454_left.bind (run row27686Orientation.signs 28 0xb19397839173817387a1b398917497839873817387a1973191749783817387a1817387a19840817384718493847387a198108173807387a1))).map Grid.toRows)
private def box27686_29_gram455_run0 : Option (Grid 12) := box27686_29_gram455_run0Rows.map Grid.ofRows
private theorem box27686_29_gram455_run0_eq : (box27686_29_gram454_left.bind (run row27686Orientation.signs 28 0xb19397839173817387a1b398917497839873817387a1973191749783817387a1817387a19840817384718493847387a198108173807387a1)) = box27686_29_gram455_run0 := by decide +kernel

private theorem box27686_29_gram455_run : box27686_29_gram454_left.bind (run row27686Orientation.signs 28 0xb19397839173817387a1b398917497839873817387a1973191749783817387a1817387a19840817384718493847387a198108173807387a1) = box27686_29_gram455_run0 :=
  box27686_29_gram455_run0_eq

private def box27686_29_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram455_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram455_left : Option (Grid 12) := box27686_29_gram455_leftRows.map Grid.ofRows
private theorem box27686_29_gram455_left_eq : splitChild? row27686Orientation.signs box27686_29_gram455_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram455_left := by decide +kernel

private def box27686_29_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram455_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram455_right : Option (Grid 12) := box27686_29_gram455_rightRows.map Grid.ofRows
private theorem box27686_29_gram455_right_eq : splitChild? row27686Orientation.signs box27686_29_gram455_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram455_right := by decide +kernel

private def box27686_29_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram455_left.bind (run row27686Orientation.signs 15 0x807387a180918190981091749783908398739173807387a1809197417031))).map Grid.toRows)
private def box27686_29_gram456_run0 : Option (Grid 12) := box27686_29_gram456_run0Rows.map Grid.ofRows
private theorem box27686_29_gram456_run0_eq : (box27686_29_gram455_left.bind (run row27686Orientation.signs 15 0x807387a180918190981091749783908398739173807387a1809197417031)) = box27686_29_gram456_run0 := by decide +kernel

private theorem box27686_29_gram456_run : box27686_29_gram455_left.bind (run row27686Orientation.signs 15 0x807387a180918190981091749783908398739173807387a1809197417031) = box27686_29_gram456_run0 :=
  box27686_29_gram456_run0_eq

def box27686_29_gram456 : Tree 12 := .close 15 0x807387a180918190981091749783908398739173807387a1809197417031
private theorem box27686_29_gram456_checked : box27686_29_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram455_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram456_run (by decide +kernel)

private def box27686_29_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram455_right.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b265b184917497839873b573b27382738173b75387a184a1b78187419731b398b198b794917497839873b57352738173217387a1b7815371874197313270b398b198b7949174849397839873817387a175a1a4718471437197417031))).map Grid.toRows)
private def box27686_29_gram457_run0 : Option (Grid 12) := box27686_29_gram457_run0Rows.map Grid.ofRows
private theorem box27686_29_gram457_run0_eq : (box27686_29_gram455_right.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b265b184917497839873b573b27382738173b75387a184a1b78187419731b398b198b794917497839873b57352738173217387a1b7815371874197313270b398b198b7949174849397839873817387a175a1a4718471437197417031)) = box27686_29_gram457_run0 := by decide +kernel

private def box27686_29_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram457_run0.bind (run row27686Orientation.signs 20 0xb562b532b281b398b19852b6b265b184917497839873b573b27382738173b75387a184a1b7818741))).map Grid.toRows)
private def box27686_29_gram457_run32 : Option (Grid 12) := box27686_29_gram457_run32Rows.map Grid.ofRows
private theorem box27686_29_gram457_run32_eq : (box27686_29_gram457_run0.bind (run row27686Orientation.signs 20 0xb562b532b281b398b19852b6b265b184917497839873b573b27382738173b75387a184a1b7818741)) = box27686_29_gram457_run32 := by decide +kernel

private theorem box27686_29_gram457_run : box27686_29_gram455_right.bind (run row27686Orientation.signs 52 0xb562b532b281b398b19852b6b265b184917497839873b573b27382738173b75387a184a1b78187419731b398b198b794917497839873b57352738173217387a1b7815371874197313270b398b198b7949174849397839873817387a175a1a4718471437197417031) = box27686_29_gram457_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb562b532b281b398b19852b6b265b184917497839873b573b27382738173b75387a184a1b78187419731b398b198b794917497839873b57352738173217387a1b7815371874197313270b398b198b7949174849397839873817387a175a1a4718471437197417031 box27686_29_gram457_run0_eq (box27686_29_gram457_run32_eq)

def box27686_29_gram457 : Tree 12 := .close 52 0xb562b532b281b398b19852b6b265b184917497839873b573b27382738173b75387a184a1b78187419731b398b198b794917497839873b57352738173217387a1b7815371874197313270b398b198b7949174849397839873817387a175a1a4718471437197417031
private theorem box27686_29_gram457_checked : box27686_29_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram455_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram457_run (by decide +kernel)

def box27686_29_gram455 : Tree 12 := .split 28 0xb19397839173817387a1b398917497839873817387a1973191749783817387a1817387a19840817384718493847387a198108173807387a1 1 7 (-85577842500924) box27686_29_gram456 box27686_29_gram457
private theorem box27686_29_gram455_checked : box27686_29_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram454_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram455_run box27686_29_gram455_left_eq box27686_29_gram455_right_eq box27686_29_gram456_checked box27686_29_gram457_checked

private def box27686_29_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram454_right.bind (run row27686Orientation.signs 4 0xa34187a3a471a341))).map Grid.toRows)
private def box27686_29_gram458_run0 : Option (Grid 12) := box27686_29_gram458_run0Rows.map Grid.ofRows
private theorem box27686_29_gram458_run0_eq : (box27686_29_gram454_right.bind (run row27686Orientation.signs 4 0xa34187a3a471a341)) = box27686_29_gram458_run0 := by decide +kernel

private theorem box27686_29_gram458_run : box27686_29_gram454_right.bind (run row27686Orientation.signs 4 0xa34187a3a471a341) = box27686_29_gram458_run0 :=
  box27686_29_gram458_run0_eq

private def box27686_29_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram458_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram458_left : Option (Grid 12) := box27686_29_gram458_leftRows.map Grid.ofRows
private theorem box27686_29_gram458_left_eq : splitChild? row27686Orientation.signs box27686_29_gram458_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram458_left := by decide +kernel

private def box27686_29_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram458_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram458_right : Option (Grid 12) := box27686_29_gram458_rightRows.map Grid.ofRows
private theorem box27686_29_gram458_right_eq : splitChild? row27686Orientation.signs box27686_29_gram458_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram458_right := by decide +kernel

private def box27686_29_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram458_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b7818741b398b198b265b794917497839873b573817387a1b78187419731b1989174b1939783817387a184a18741b398b79498a3849381738741a940984087a38493a983978352738173807384715371a34140313270981087a380a38473a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram459_run0 : Option (Grid 12) := box27686_29_gram459_run0Rows.map Grid.ofRows
private theorem box27686_29_gram459_run0_eq : (box27686_29_gram458_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b7818741b398b198b265b794917497839873b573817387a1b78187419731b1989174b1939783817387a184a18741b398b79498a3849381738741a940984087a38493a983978352738173807384715371a34140313270981087a380a38473a0738073914387a175a1a471a37143717031)) = box27686_29_gram459_run0 := by decide +kernel

private def box27686_29_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram459_run0.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b732b7818741b398b198b265b794917497839873b573817387a1b78187419731b1989174b1939783817387a184a18741b398))).map Grid.toRows)
private def box27686_29_gram459_run32 : Option (Grid 12) := box27686_29_gram459_run32Rows.map Grid.ofRows
private theorem box27686_29_gram459_run32_eq : (box27686_29_gram459_run0.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b732b7818741b398b198b265b794917497839873b573817387a1b78187419731b1989174b1939783817387a184a18741b398)) = box27686_29_gram459_run32 := by decide +kernel

private theorem box27686_29_gram459_run : box27686_29_gram458_left.bind (run row27686Orientation.signs 61 0x52b6b265b573b273b732b7818741b398b198b265b794917497839873b573817387a1b78187419731b1989174b1939783817387a184a18741b398b79498a3849381738741a940984087a38493a983978352738173807384715371a34140313270981087a380a38473a0738073914387a175a1a471a37143717031) = box27686_29_gram459_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52b6b265b573b273b732b7818741b398b198b265b794917497839873b573817387a1b78187419731b1989174b1939783817387a184a18741b398b79498a3849381738741a940984087a38493a983978352738173807384715371a34140313270981087a380a38473a0738073914387a175a1a471a37143717031 box27686_29_gram459_run0_eq (box27686_29_gram459_run32_eq)

def box27686_29_gram459 : Tree 12 := .close 61 0x52b6b265b573b273b732b7818741b398b198b265b794917497839873b573817387a1b78187419731b1989174b1939783817387a184a18741b398b79498a3849381738741a940984087a38493a983978352738173807384715371a34140313270981087a380a38473a0738073914387a175a1a471a37143717031
private theorem box27686_29_gram459_checked : box27686_29_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram458_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram459_run (by decide +kernel)

private def box27686_29_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram458_right.bind (run row27686Orientation.signs 32 0x817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a18741817387a1817387a1874181738741632084938173605287a1a940984087a352738173a07380735073847154715371a3414031327084a7a67587a387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram460_run0 : Option (Grid 12) := box27686_29_gram460_run0Rows.map Grid.ofRows
private theorem box27686_29_gram460_run0_eq : (box27686_29_gram458_right.bind (run row27686Orientation.signs 32 0x817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a18741817387a1817387a1874181738741632084938173605287a1a940984087a352738173a07380735073847154715371a3414031327084a7a67587a387a175a1a471a371637143717031)) = box27686_29_gram460_run0 := by decide +kernel

private def box27686_29_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram460_run0.bind (run row27686Orientation.signs 26 0x817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a18741817387a1817387a1))).map Grid.toRows)
private def box27686_29_gram460_run32 : Option (Grid 12) := box27686_29_gram460_run32Rows.map Grid.ofRows
private theorem box27686_29_gram460_run32_eq : (box27686_29_gram460_run0.bind (run row27686Orientation.signs 26 0x817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a18741817387a1817387a1)) = box27686_29_gram460_run32 := by decide +kernel

private theorem box27686_29_gram460_run : box27686_29_gram458_right.bind (run row27686Orientation.signs 58 0x817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a18741817387a1817387a1874181738741632084938173605287a1a940984087a352738173a07380735073847154715371a3414031327084a7a67587a387a175a1a471a371637143717031) = box27686_29_gram460_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a18741817387a1817387a1874181738741632084938173605287a1a940984087a352738173a07380735073847154715371a3414031327084a7a67587a387a175a1a471a371637143717031 box27686_29_gram460_run0_eq (box27686_29_gram460_run32_eq)

private def box27686_29_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram460_run32 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram460_left : Option (Grid 12) := box27686_29_gram460_leftRows.map Grid.ofRows
private theorem box27686_29_gram460_left_eq : splitChild? row27686Orientation.signs box27686_29_gram460_run32 0 0 3 7 (3761456756494) false = box27686_29_gram460_left := by decide +kernel

private def box27686_29_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram460_run32 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram460_right : Option (Grid 12) := box27686_29_gram460_rightRows.map Grid.ofRows
private theorem box27686_29_gram460_right_eq : splitChild? row27686Orientation.signs box27686_29_gram460_run32 0 0 3 7 (3761456756494) true = box27686_29_gram460_right := by decide +kernel

private def box27686_29_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram460_left.bind (run row27686Orientation.signs 32 0x819696a586a591a561a5a695a96595749174a693978385739562635287a186b996b898a396a392a352738173a65363529671973186213270a94061a5917487a390a3a9839783a2738273527381732173a073a6537653635287a1a3715371703132709840))).map Grid.toRows)
private def box27686_29_gram461_run0 : Option (Grid 12) := box27686_29_gram461_run0Rows.map Grid.ofRows
private theorem box27686_29_gram461_run0_eq : (box27686_29_gram460_left.bind (run row27686Orientation.signs 32 0x819696a586a591a561a5a695a96595749174a693978385739562635287a186b996b898a396a392a352738173a65363529671973186213270a94061a5917487a390a3a9839783a2738273527381732173a073a6537653635287a1a3715371703132709840)) = box27686_29_gram461_run0 := by decide +kernel

private def box27686_29_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram461_run0.bind (run row27686Orientation.signs 18 0x819696a586a591a561a5a695a96595749174a693978385739562635287a186b996b898a3))).map Grid.toRows)
private def box27686_29_gram461_run32 : Option (Grid 12) := box27686_29_gram461_run32Rows.map Grid.ofRows
private theorem box27686_29_gram461_run32_eq : (box27686_29_gram461_run0.bind (run row27686Orientation.signs 18 0x819696a586a591a561a5a695a96595749174a693978385739562635287a186b996b898a3)) = box27686_29_gram461_run32 := by decide +kernel

private theorem box27686_29_gram461_run : box27686_29_gram460_left.bind (run row27686Orientation.signs 50 0x819696a586a591a561a5a695a96595749174a693978385739562635287a186b996b898a396a392a352738173a65363529671973186213270a94061a5917487a390a3a9839783a2738273527381732173a073a6537653635287a1a3715371703132709840) = box27686_29_gram461_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x819696a586a591a561a5a695a96595749174a693978385739562635287a186b996b898a396a392a352738173a65363529671973186213270a94061a5917487a390a3a9839783a2738273527381732173a073a6537653635287a1a3715371703132709840 box27686_29_gram461_run0_eq (box27686_29_gram461_run32_eq)

def box27686_29_gram461 : Tree 12 := .close 50 0x819696a586a591a561a5a695a96595749174a693978385739562635287a186b996b898a396a392a352738173a65363529671973186213270a94061a5917487a390a3a9839783a2738273527381732173a073a6537653635287a1a3715371703132709840
private theorem box27686_29_gram461_checked : box27686_29_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram460_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram461_run (by decide +kernel)

private def box27686_29_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram460_right.bind (run row27686Orientation.signs 32 0xa9659574a69397839562635287a192a0a94096b898a352738173967187419731403186213270a94061a5917487a390a38493a9839783a273827381732173a073a65376536352a3714371703132709840))).map Grid.toRows)
private def box27686_29_gram462_run0 : Option (Grid 12) := box27686_29_gram462_run0Rows.map Grid.ofRows
private theorem box27686_29_gram462_run0_eq : (box27686_29_gram460_right.bind (run row27686Orientation.signs 32 0xa9659574a69397839562635287a192a0a94096b898a352738173967187419731403186213270a94061a5917487a390a38493a9839783a273827381732173a073a65376536352a3714371703132709840)) = box27686_29_gram462_run0 := by decide +kernel

private def box27686_29_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram462_run0.bind (run row27686Orientation.signs 8 0xa9659574a69397839562635287a192a0))).map Grid.toRows)
private def box27686_29_gram462_run32 : Option (Grid 12) := box27686_29_gram462_run32Rows.map Grid.ofRows
private theorem box27686_29_gram462_run32_eq : (box27686_29_gram462_run0.bind (run row27686Orientation.signs 8 0xa9659574a69397839562635287a192a0)) = box27686_29_gram462_run32 := by decide +kernel

private theorem box27686_29_gram462_run : box27686_29_gram460_right.bind (run row27686Orientation.signs 40 0xa9659574a69397839562635287a192a0a94096b898a352738173967187419731403186213270a94061a5917487a390a38493a9839783a273827381732173a073a65376536352a3714371703132709840) = box27686_29_gram462_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa9659574a69397839562635287a192a0a94096b898a352738173967187419731403186213270a94061a5917487a390a38493a9839783a273827381732173a073a65376536352a3714371703132709840 box27686_29_gram462_run0_eq (box27686_29_gram462_run32_eq)

def box27686_29_gram462 : Tree 12 := .close 40 0xa9659574a69397839562635287a192a0a94096b898a352738173967187419731403186213270a94061a5917487a390a38493a9839783a273827381732173a073a65376536352a3714371703132709840
private theorem box27686_29_gram462_checked : box27686_29_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram460_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram462_run (by decide +kernel)

def box27686_29_gram460 : Tree 12 := .split 58 0x817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a18741817387a1817387a1874181738741632084938173605287a1a940984087a352738173a07380735073847154715371a3414031327084a7a67587a387a175a1a471a371637143717031 3 7 (3761456756494) box27686_29_gram461 box27686_29_gram462
private theorem box27686_29_gram460_checked : box27686_29_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram458_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram460_run box27686_29_gram460_left_eq box27686_29_gram460_right_eq box27686_29_gram461_checked box27686_29_gram462_checked

def box27686_29_gram458 : Tree 12 := .split 4 0xa34187a3a471a341 1 7 (-85577842500924) box27686_29_gram459 box27686_29_gram460
private theorem box27686_29_gram458_checked : box27686_29_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram454_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram458_run box27686_29_gram458_left_eq box27686_29_gram458_right_eq box27686_29_gram459_checked box27686_29_gram460_checked

def box27686_29_gram454 : Tree 12 := .split 6 0x923087a39143437170313270 1 10 (108078129635756) box27686_29_gram455 box27686_29_gram458
private theorem box27686_29_gram454_checked : box27686_29_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram453_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram454_run box27686_29_gram454_left_eq box27686_29_gram454_right_eq box27686_29_gram455_checked box27686_29_gram458_checked

private def box27686_29_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram453_right.bind (run row27686Orientation.signs 6 0x403187a39143a37143717031))).map Grid.toRows)
private def box27686_29_gram463_run0 : Option (Grid 12) := box27686_29_gram463_run0Rows.map Grid.ofRows
private theorem box27686_29_gram463_run0_eq : (box27686_29_gram453_right.bind (run row27686Orientation.signs 6 0x403187a39143a37143717031)) = box27686_29_gram463_run0 := by decide +kernel

private theorem box27686_29_gram463_run : box27686_29_gram453_right.bind (run row27686Orientation.signs 6 0x403187a39143a37143717031) = box27686_29_gram463_run0 :=
  box27686_29_gram463_run0_eq

private def box27686_29_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram463_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram463_left : Option (Grid 12) := box27686_29_gram463_leftRows.map Grid.ofRows
private theorem box27686_29_gram463_left_eq : splitChild? row27686Orientation.signs box27686_29_gram463_run0 0 0 1 10 (108078129635756) false = box27686_29_gram463_left := by decide +kernel

private def box27686_29_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram463_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram463_right : Option (Grid 12) := box27686_29_gram463_rightRows.map Grid.ofRows
private theorem box27686_29_gram463_right_eq : splitChild? row27686Orientation.signs box27686_29_gram463_run0 0 0 1 10 (108078129635756) true = box27686_29_gram463_right := by decide +kernel

private def box27686_29_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram463_left.bind (run row27686Orientation.signs 32 0x91749783917387a18190981091749783807387a180919031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a1973191749783817387a19810917497838173807387a1984084938473817387a198108173807387a1))).map Grid.toRows)
private def box27686_29_gram464_run0 : Option (Grid 12) := box27686_29_gram464_run0Rows.map Grid.ofRows
private theorem box27686_29_gram464_run0_eq : (box27686_29_gram463_left.bind (run row27686Orientation.signs 32 0x91749783917387a18190981091749783807387a180919031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a1973191749783817387a19810917497838173807387a1984084938473817387a198108173807387a1)) = box27686_29_gram464_run0 := by decide +kernel

private def box27686_29_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram464_run0.bind (run row27686Orientation.signs 32 0x91749783917387a18190981091749783807387a180919031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174))).map Grid.toRows)
private def box27686_29_gram464_run32 : Option (Grid 12) := box27686_29_gram464_run32Rows.map Grid.ofRows
private theorem box27686_29_gram464_run32_eq : (box27686_29_gram464_run0.bind (run row27686Orientation.signs 32 0x91749783917387a18190981091749783807387a180919031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174)) = box27686_29_gram464_run32 := by decide +kernel

private def box27686_29_gram464_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram464_run32.bind (run row27686Orientation.signs 4 0x91749783917387a1))).map Grid.toRows)
private def box27686_29_gram464_run64 : Option (Grid 12) := box27686_29_gram464_run64Rows.map Grid.ofRows
private theorem box27686_29_gram464_run64_eq : (box27686_29_gram464_run32.bind (run row27686Orientation.signs 4 0x91749783917387a1)) = box27686_29_gram464_run64 := by decide +kernel

private theorem box27686_29_gram464_run : box27686_29_gram463_left.bind (run row27686Orientation.signs 68 0x91749783917387a18190981091749783807387a180919031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a1973191749783817387a19810917497838173807387a1984084938473817387a198108173807387a1) = box27686_29_gram464_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x91749783917387a18190981091749783807387a180919031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a1973191749783817387a19810917497838173807387a1984084938473817387a198108173807387a1 box27686_29_gram464_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x91749783917387a18190981091749783807387a180919031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174 box27686_29_gram464_run32_eq (box27686_29_gram464_run64_eq))

def box27686_29_gram464 : Tree 12 := .close 68 0x91749783917387a18190981091749783807387a180919031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a197319174819397839873917387a1973191749783817387a19810917497838173807387a1984084938473817387a198108173807387a1
private theorem box27686_29_gram464_checked : box27686_29_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram463_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram464_run (by decide +kernel)

private def box27686_29_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram463_right.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_29_gram465_run0 : Option (Grid 12) := box27686_29_gram465_run0Rows.map Grid.ofRows
private theorem box27686_29_gram465_run0_eq : (box27686_29_gram463_right.bind (run row27686Orientation.signs 1 0xa341)) = box27686_29_gram465_run0 := by decide +kernel

private theorem box27686_29_gram465_run : box27686_29_gram463_right.bind (run row27686Orientation.signs 1 0xa341) = box27686_29_gram465_run0 :=
  box27686_29_gram465_run0_eq

private def box27686_29_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram465_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram465_left : Option (Grid 12) := box27686_29_gram465_leftRows.map Grid.ofRows
private theorem box27686_29_gram465_left_eq : splitChild? row27686Orientation.signs box27686_29_gram465_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram465_left := by decide +kernel

private def box27686_29_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram465_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram465_right : Option (Grid 12) := box27686_29_gram465_rightRows.map Grid.ofRows
private theorem box27686_29_gram465_right_eq : splitChild? row27686Orientation.signs box27686_29_gram465_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram465_right := by decide +kernel

private def box27686_29_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram465_left.bind (run row27686Orientation.signs 32 0x93a898a3a983a341a490a940a09490a3a9839873a0737051a3415041a490a9409740a09487a390a3a983a0735471a34197314031a940981080a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram466_run0 : Option (Grid 12) := box27686_29_gram466_run0Rows.map Grid.ofRows
private theorem box27686_29_gram466_run0_eq : (box27686_29_gram465_left.bind (run row27686Orientation.signs 32 0x93a898a3a983a341a490a940a09490a3a9839873a0737051a3415041a490a9409740a09487a390a3a983a0735471a34197314031a940981080a3a073914375a1a471a37143717031)) = box27686_29_gram466_run0 := by decide +kernel

private def box27686_29_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram466_run0.bind (run row27686Orientation.signs 4 0x93a898a3a983a341))).map Grid.toRows)
private def box27686_29_gram466_run32 : Option (Grid 12) := box27686_29_gram466_run32Rows.map Grid.ofRows
private theorem box27686_29_gram466_run32_eq : (box27686_29_gram466_run0.bind (run row27686Orientation.signs 4 0x93a898a3a983a341)) = box27686_29_gram466_run32 := by decide +kernel

private theorem box27686_29_gram466_run : box27686_29_gram465_left.bind (run row27686Orientation.signs 36 0x93a898a3a983a341a490a940a09490a3a9839873a0737051a3415041a490a9409740a09487a390a3a983a0735471a34197314031a940981080a3a073914375a1a471a37143717031) = box27686_29_gram466_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x93a898a3a983a341a490a940a09490a3a9839873a0737051a3415041a490a9409740a09487a390a3a983a0735471a34197314031a940981080a3a073914375a1a471a37143717031 box27686_29_gram466_run0_eq (box27686_29_gram466_run32_eq)

def box27686_29_gram466 : Tree 12 := .close 36 0x93a898a3a983a341a490a940a09490a3a9839873a0737051a3415041a490a9409740a09487a390a3a983a0735471a34197314031a940981080a3a073914375a1a471a37143717031
private theorem box27686_29_gram466_checked : box27686_29_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram465_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram466_run (by decide +kernel)

private def box27686_29_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram465_right.bind (run row27686Orientation.signs 32 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a397838273817387a18471874186218273817387a184a18741817387a18741a940914061a590a38173a653765363528741a940632090a38493a9838173605287a15031a940984087a390a38493a983527381732173a0738073847154715371a34140313270a940981084a7a67587a380a3a073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram467_run0 : Option (Grid 12) := box27686_29_gram467_run0Rows.map Grid.ofRows
private theorem box27686_29_gram467_run0_eq : (box27686_29_gram465_right.bind (run row27686Orientation.signs 32 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a397838273817387a18471874186218273817387a184a18741817387a18741a940914061a590a38173a653765363528741a940632090a38493a9838173605287a15031a940984087a390a38493a983527381732173a0738073847154715371a34140313270a940981084a7a67587a380a3a073914387a175a1a471a37143717031)) = box27686_29_gram467_run0 := by decide +kernel

private def box27686_29_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram467_run0.bind (run row27686Orientation.signs 32 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a397838273817387a18471874186218273817387a184a18741817387a18741a940914061a590a38173a653765363528741a940632090a38493a9838173605287a1))).map Grid.toRows)
private def box27686_29_gram467_run32 : Option (Grid 12) := box27686_29_gram467_run32Rows.map Grid.ofRows
private theorem box27686_29_gram467_run32_eq : (box27686_29_gram467_run0.bind (run row27686Orientation.signs 32 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a397838273817387a18471874186218273817387a184a18741817387a18741a940914061a590a38173a653765363528741a940632090a38493a9838173605287a1)) = box27686_29_gram467_run32 := by decide +kernel

private def box27686_29_gram467_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram467_run32.bind (run row27686Orientation.signs 32 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a3))).map Grid.toRows)
private def box27686_29_gram467_run64 : Option (Grid 12) := box27686_29_gram467_run64Rows.map Grid.ofRows
private theorem box27686_29_gram467_run64_eq : (box27686_29_gram467_run32.bind (run row27686Orientation.signs 32 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a3)) = box27686_29_gram467_run64 := by decide +kernel

private def box27686_29_gram467_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram467_run64.bind (run row27686Orientation.signs 11 0x536263a996b8a695a685957497839573857387a18571))).map Grid.toRows)
private def box27686_29_gram467_run96 : Option (Grid 12) := box27686_29_gram467_run96Rows.map Grid.ofRows
private theorem box27686_29_gram467_run96_eq : (box27686_29_gram467_run64.bind (run row27686Orientation.signs 11 0x536263a996b8a695a685957497839573857387a18571)) = box27686_29_gram467_run96 := by decide +kernel

private theorem box27686_29_gram467_run : box27686_29_gram465_right.bind (run row27686Orientation.signs 107 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a397838273817387a18471874186218273817387a184a18741817387a18741a940914061a590a38173a653765363528741a940632090a38493a9838173605287a15031a940984087a390a38493a983527381732173a0738073847154715371a34140313270a940981084a7a67587a380a3a073914387a175a1a471a37143717031) = box27686_29_gram467_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a397838273817387a18471874186218273817387a184a18741817387a18741a940914061a590a38173a653765363528741a940632090a38493a9838173605287a15031a940984087a390a38493a983527381732173a0738073847154715371a34140313270a940981084a7a67587a380a3a073914387a175a1a471a37143717031 box27686_29_gram467_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a397838273817387a18471874186218273817387a184a18741817387a18741a940914061a590a38173a653765363528741a940632090a38493a9838173605287a1 box27686_29_gram467_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a3 box27686_29_gram467_run64_eq (box27686_29_gram467_run96_eq)))

def box27686_29_gram467 : Tree 12 := .close 107 0x536263a996b8a695a685957497839573857387a1857187418621984086b996b896a3978382738173807387a18621984086b963b996b896a382738173807387a180919671847187419731862163b996b8b398917498a397838273817387a18471874186218273817387a184a18741817387a18741a940914061a590a38173a653765363528741a940632090a38493a9838173605287a15031a940984087a390a38493a983527381732173a0738073847154715371a34140313270a940981084a7a67587a380a3a073914387a175a1a471a37143717031
private theorem box27686_29_gram467_checked : box27686_29_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram465_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram467_run (by decide +kernel)

def box27686_29_gram465 : Tree 12 := .split 1 0xa341 1 7 (-85577842500924) box27686_29_gram466 box27686_29_gram467
private theorem box27686_29_gram465_checked : box27686_29_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram465_run box27686_29_gram465_left_eq box27686_29_gram465_right_eq box27686_29_gram466_checked box27686_29_gram467_checked

def box27686_29_gram463 : Tree 12 := .split 6 0x403187a39143a37143717031 1 10 (108078129635756) box27686_29_gram464 box27686_29_gram465
private theorem box27686_29_gram463_checked : box27686_29_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram453_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram463_run box27686_29_gram463_left_eq box27686_29_gram463_right_eq box27686_29_gram464_checked box27686_29_gram465_checked

def box27686_29_gram453 : Tree 12 := .split 4 0xa94143a7a471a371 3 7 (9634827184666) box27686_29_gram454 box27686_29_gram463
private theorem box27686_29_gram453_checked : box27686_29_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram441_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram453_run box27686_29_gram453_left_eq box27686_29_gram453_right_eq box27686_29_gram454_checked box27686_29_gram463_checked

def box27686_29_gram441 : Tree 12 := .split 0 0x0 1 7 (-96827986068340) box27686_29_gram442 box27686_29_gram453
theorem box27686_29_gram441_checked : box27686_29_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram435_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram441_run box27686_29_gram441_left_eq box27686_29_gram441_right_eq box27686_29_gram442_checked box27686_29_gram453_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
