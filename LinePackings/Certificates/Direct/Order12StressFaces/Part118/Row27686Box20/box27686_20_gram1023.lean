module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram1023_run : box27686_20_gram1022_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1022_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1022_left

private def box27686_20_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1022_left 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram1023_left : Option (Grid 12) := box27686_20_gram1023_leftRows.map Grid.ofRows
private theorem box27686_20_gram1023_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1022_left 0 0 1 10 (93128684350646) false = box27686_20_gram1023_left := by decide +kernel

private def box27686_20_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1022_left 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram1023_right : Option (Grid 12) := box27686_20_gram1023_rightRows.map Grid.ofRows
private theorem box27686_20_gram1023_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1022_left 0 0 1 10 (93128684350646) true = box27686_20_gram1023_right := by decide +kernel

private def box27686_20_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1023_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_20_gram1024_run0 : Option (Grid 12) := box27686_20_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1024_run0_eq : (box27686_20_gram1023_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram1024_run0 := by decide +kernel

private theorem box27686_20_gram1024_run : box27686_20_gram1023_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram1024_run0 :=
  box27686_20_gram1024_run0_eq

private def box27686_20_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1024_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
private def box27686_20_gram1024_left : Option (Grid 12) := box27686_20_gram1024_leftRows.map Grid.ofRows
private theorem box27686_20_gram1024_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1024_run0 0 0 3 7 (100747079824984) false = box27686_20_gram1024_left := by decide +kernel

private def box27686_20_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1024_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
private def box27686_20_gram1024_right : Option (Grid 12) := box27686_20_gram1024_rightRows.map Grid.ofRows
private theorem box27686_20_gram1024_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1024_run0 0 0 3 7 (100747079824984) true = box27686_20_gram1024_right := by decide +kernel

private def box27686_20_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1024_left.bind (run row27686Orientation.signs 12 0x87a1873181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_20_gram1025_run0 : Option (Grid 12) := box27686_20_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1025_run0_eq : (box27686_20_gram1024_left.bind (run row27686Orientation.signs 12 0x87a1873181939173917497839830807387a187a3a3717031)) = box27686_20_gram1025_run0 := by decide +kernel

private theorem box27686_20_gram1025_run : box27686_20_gram1024_left.bind (run row27686Orientation.signs 12 0x87a1873181939173917497839830807387a187a3a3717031) = box27686_20_gram1025_run0 :=
  box27686_20_gram1025_run0_eq

def box27686_20_gram1025 : Tree 12 := .close 12 0x87a1873181939173917497839830807387a187a3a3717031
private theorem box27686_20_gram1025_checked : box27686_20_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1024_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1025_run (by decide +kernel)

private def box27686_20_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1024_right.bind (run row27686Orientation.signs 32 0x80a7a0848073a4718471874170318490a480984071949174978391838173807387a1a08140818471874184909180983084a78173807387a1a05187a35043a371437187317031))).map Grid.toRows)
private def box27686_20_gram1026_run0 : Option (Grid 12) := box27686_20_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1026_run0_eq : (box27686_20_gram1024_right.bind (run row27686Orientation.signs 32 0x80a7a0848073a4718471874170318490a480984071949174978391838173807387a1a08140818471874184909180983084a78173807387a1a05187a35043a371437187317031)) = box27686_20_gram1026_run0 := by decide +kernel

private def box27686_20_gram1026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1026_run0.bind (run row27686Orientation.signs 3 0x80a7a0848073))).map Grid.toRows)
private def box27686_20_gram1026_run32 : Option (Grid 12) := box27686_20_gram1026_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1026_run32_eq : (box27686_20_gram1026_run0.bind (run row27686Orientation.signs 3 0x80a7a0848073)) = box27686_20_gram1026_run32 := by decide +kernel

private theorem box27686_20_gram1026_run : box27686_20_gram1024_right.bind (run row27686Orientation.signs 35 0x80a7a0848073a4718471874170318490a480984071949174978391838173807387a1a08140818471874184909180983084a78173807387a1a05187a35043a371437187317031) = box27686_20_gram1026_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x80a7a0848073a4718471874170318490a480984071949174978391838173807387a1a08140818471874184909180983084a78173807387a1a05187a35043a371437187317031 box27686_20_gram1026_run0_eq (box27686_20_gram1026_run32_eq)

def box27686_20_gram1026 : Tree 12 := .close 35 0x80a7a0848073a4718471874170318490a480984071949174978391838173807387a1a08140818471874184909180983084a78173807387a1a05187a35043a371437187317031
private theorem box27686_20_gram1026_checked : box27686_20_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1024_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1026_run (by decide +kernel)

def box27686_20_gram1024 : Tree 12 := .split 1 0xa471 3 7 (100747079824984) box27686_20_gram1025 box27686_20_gram1026
private theorem box27686_20_gram1024_checked : box27686_20_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1023_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1024_run box27686_20_gram1024_left_eq box27686_20_gram1024_right_eq box27686_20_gram1025_checked box27686_20_gram1026_checked

private def box27686_20_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1023_right.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_20_gram1027_run0 : Option (Grid 12) := box27686_20_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1027_run0_eq : (box27686_20_gram1023_right.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_20_gram1027_run0 := by decide +kernel

private theorem box27686_20_gram1027_run : box27686_20_gram1023_right.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_20_gram1027_run0 :=
  box27686_20_gram1027_run0_eq

private def box27686_20_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1027_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
private def box27686_20_gram1027_left : Option (Grid 12) := box27686_20_gram1027_leftRows.map Grid.ofRows
private theorem box27686_20_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1027_run0 0 0 3 7 (100747079824984) false = box27686_20_gram1027_left := by decide +kernel

private def box27686_20_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1027_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
private def box27686_20_gram1027_right : Option (Grid 12) := box27686_20_gram1027_rightRows.map Grid.ofRows
private theorem box27686_20_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1027_run0 0 0 3 7 (100747079824984) true = box27686_20_gram1027_right := by decide +kernel

private def box27686_20_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1027_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_20_gram1028_run0 : Option (Grid 12) := box27686_20_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1028_run0_eq : (box27686_20_gram1027_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_20_gram1028_run0 := by decide +kernel

private theorem box27686_20_gram1028_run : box27686_20_gram1027_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_20_gram1028_run0 :=
  box27686_20_gram1028_run0_eq

private def box27686_20_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1028_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1028_left : Option (Grid 12) := box27686_20_gram1028_leftRows.map Grid.ofRows
private theorem box27686_20_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1028_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1028_left := by decide +kernel

private def box27686_20_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1028_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1028_right : Option (Grid 12) := box27686_20_gram1028_rightRows.map Grid.ofRows
private theorem box27686_20_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1028_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1028_right := by decide +kernel

private def box27686_20_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1028_left.bind (run row27686Orientation.signs 26 0x7193978387a197319174819397839173817387a191748193978387a19174819397839830807387a187a39143a371437187317031))).map Grid.toRows)
private def box27686_20_gram1029_run0 : Option (Grid 12) := box27686_20_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1029_run0_eq : (box27686_20_gram1028_left.bind (run row27686Orientation.signs 26 0x7193978387a197319174819397839173817387a191748193978387a19174819397839830807387a187a39143a371437187317031)) = box27686_20_gram1029_run0 := by decide +kernel

private theorem box27686_20_gram1029_run : box27686_20_gram1028_left.bind (run row27686Orientation.signs 26 0x7193978387a197319174819397839173817387a191748193978387a19174819397839830807387a187a39143a371437187317031) = box27686_20_gram1029_run0 :=
  box27686_20_gram1029_run0_eq

def box27686_20_gram1029 : Tree 12 := .close 26 0x7193978387a197319174819397839173817387a191748193978387a19174819397839830807387a187a39143a371437187317031
private theorem box27686_20_gram1029_checked : box27686_20_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1028_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1029_run (by decide +kernel)

private def box27686_20_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1028_right.bind (run row27686Orientation.signs 32 0xb3989174978387a1819398409174978387a184718731849081939174978387a181939174978387a181939174978387a1819384a09830807387a14031327084a787a3a0739143a37143717031))).map Grid.toRows)
private def box27686_20_gram1030_run0 : Option (Grid 12) := box27686_20_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1030_run0_eq : (box27686_20_gram1028_right.bind (run row27686Orientation.signs 32 0xb3989174978387a1819398409174978387a184718731849081939174978387a181939174978387a181939174978387a1819384a09830807387a14031327084a787a3a0739143a37143717031)) = box27686_20_gram1030_run0 := by decide +kernel

private def box27686_20_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1030_run0.bind (run row27686Orientation.signs 6 0xb3989174978387a181939840))).map Grid.toRows)
private def box27686_20_gram1030_run32 : Option (Grid 12) := box27686_20_gram1030_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1030_run32_eq : (box27686_20_gram1030_run0.bind (run row27686Orientation.signs 6 0xb3989174978387a181939840)) = box27686_20_gram1030_run32 := by decide +kernel

private theorem box27686_20_gram1030_run : box27686_20_gram1028_right.bind (run row27686Orientation.signs 38 0xb3989174978387a1819398409174978387a184718731849081939174978387a181939174978387a181939174978387a1819384a09830807387a14031327084a787a3a0739143a37143717031) = box27686_20_gram1030_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb3989174978387a1819398409174978387a184718731849081939174978387a181939174978387a181939174978387a1819384a09830807387a14031327084a787a3a0739143a37143717031 box27686_20_gram1030_run0_eq (box27686_20_gram1030_run32_eq)

private def box27686_20_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1030_run32 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram1030_left : Option (Grid 12) := box27686_20_gram1030_leftRows.map Grid.ofRows
private theorem box27686_20_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1030_run32 0 0 1 10 (104582511931712) false = box27686_20_gram1030_left := by decide +kernel

private def box27686_20_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1030_run32 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram1030_right : Option (Grid 12) := box27686_20_gram1030_rightRows.map Grid.ofRows
private theorem box27686_20_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1030_run32 0 0 1 10 (104582511931712) true = box27686_20_gram1030_right := by decide +kernel

private def box27686_20_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1030_left.bind (run row27686Orientation.signs 11 0xa8718731719481939183817387a191748193978387a1))).map Grid.toRows)
private def box27686_20_gram1031_run0 : Option (Grid 12) := box27686_20_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1031_run0_eq : (box27686_20_gram1030_left.bind (run row27686Orientation.signs 11 0xa8718731719481939183817387a191748193978387a1)) = box27686_20_gram1031_run0 := by decide +kernel

private theorem box27686_20_gram1031_run : box27686_20_gram1030_left.bind (run row27686Orientation.signs 11 0xa8718731719481939183817387a191748193978387a1) = box27686_20_gram1031_run0 :=
  box27686_20_gram1031_run0_eq

def box27686_20_gram1031 : Tree 12 := .close 11 0xa8718731719481939183817387a191748193978387a1
private theorem box27686_20_gram1031_checked : box27686_20_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1030_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1031_run (by decide +kernel)

private def box27686_20_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1030_right.bind (run row27686Orientation.signs 32 0x52b6b281218082a7b597b19781939783827391738173807387a1b781957197318731b197917481939783917387a1b78197318731b184917481939783b18352739173817387a184909174b79381939783807387a175a1))).map Grid.toRows)
private def box27686_20_gram1032_run0 : Option (Grid 12) := box27686_20_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1032_run0_eq : (box27686_20_gram1030_right.bind (run row27686Orientation.signs 32 0x52b6b281218082a7b597b19781939783827391738173807387a1b781957197318731b197917481939783917387a1b78197318731b184917481939783b18352739173817387a184909174b79381939783807387a175a1)) = box27686_20_gram1032_run0 := by decide +kernel

private def box27686_20_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1032_run0.bind (run row27686Orientation.signs 11 0x52b6b281218082a7b597b19781939783827391738173))).map Grid.toRows)
private def box27686_20_gram1032_run32 : Option (Grid 12) := box27686_20_gram1032_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1032_run32_eq : (box27686_20_gram1032_run0.bind (run row27686Orientation.signs 11 0x52b6b281218082a7b597b19781939783827391738173)) = box27686_20_gram1032_run32 := by decide +kernel

private theorem box27686_20_gram1032_run : box27686_20_gram1030_right.bind (run row27686Orientation.signs 43 0x52b6b281218082a7b597b19781939783827391738173807387a1b781957197318731b197917481939783917387a1b78197318731b184917481939783b18352739173817387a184909174b79381939783807387a175a1) = box27686_20_gram1032_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b281218082a7b597b19781939783827391738173807387a1b781957197318731b197917481939783917387a1b78197318731b184917481939783b18352739173817387a184909174b79381939783807387a175a1 box27686_20_gram1032_run0_eq (box27686_20_gram1032_run32_eq)

def box27686_20_gram1032 : Tree 12 := .close 43 0x52b6b281218082a7b597b19781939783827391738173807387a1b781957197318731b197917481939783917387a1b78197318731b184917481939783b18352739173817387a184909174b79381939783807387a175a1
private theorem box27686_20_gram1032_checked : box27686_20_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1030_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1032_run (by decide +kernel)

def box27686_20_gram1030 : Tree 12 := .split 38 0xb3989174978387a1819398409174978387a184718731849081939174978387a181939174978387a181939174978387a1819384a09830807387a14031327084a787a3a0739143a37143717031 1 10 (104582511931712) box27686_20_gram1031 box27686_20_gram1032
private theorem box27686_20_gram1030_checked : box27686_20_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1028_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1030_run box27686_20_gram1030_left_eq box27686_20_gram1030_right_eq box27686_20_gram1031_checked box27686_20_gram1032_checked

def box27686_20_gram1028 : Tree 12 := .split 2 0x43a7a371 1 7 (-58767201607449) box27686_20_gram1029 box27686_20_gram1030
private theorem box27686_20_gram1028_checked : box27686_20_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1027_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1028_run box27686_20_gram1028_left_eq box27686_20_gram1028_right_eq box27686_20_gram1029_checked box27686_20_gram1030_checked

private def box27686_20_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1027_right.bind (run row27686Orientation.signs 6 0xa051a2735043a37143713271))).map Grid.toRows)
private def box27686_20_gram1033_run0 : Option (Grid 12) := box27686_20_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1033_run0_eq : (box27686_20_gram1027_right.bind (run row27686Orientation.signs 6 0xa051a2735043a37143713271)) = box27686_20_gram1033_run0 := by decide +kernel

private theorem box27686_20_gram1033_run : box27686_20_gram1027_right.bind (run row27686Orientation.signs 6 0xa051a2735043a37143713271) = box27686_20_gram1033_run0 :=
  box27686_20_gram1033_run0_eq

private def box27686_20_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1033_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1033_left : Option (Grid 12) := box27686_20_gram1033_leftRows.map Grid.ofRows
private theorem box27686_20_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1033_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1033_left := by decide +kernel

private def box27686_20_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1033_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1033_right : Option (Grid 12) := box27686_20_gram1033_rightRows.map Grid.ofRows
private theorem box27686_20_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1033_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1033_right := by decide +kernel

private def box27686_20_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1033_left.bind (run row27686Orientation.signs 32 0x9084807387a14081903184a08490a4809840a0849174978391838173807387a1a081408184a08490984081939173817391749783807387a198a087a084a0a940849380734031984084a787a3a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_20_gram1034_run0 : Option (Grid 12) := box27686_20_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1034_run0_eq : (box27686_20_gram1033_left.bind (run row27686Orientation.signs 32 0x9084807387a14081903184a08490a4809840a0849174978391838173807387a1a081408184a08490984081939173817391749783807387a198a087a084a0a940849380734031984084a787a3a0738073a471a371437187317031)) = box27686_20_gram1034_run0 := by decide +kernel

private def box27686_20_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1034_run0.bind (run row27686Orientation.signs 13 0x9084807387a14081903184a08490a4809840a084917497839183))).map Grid.toRows)
private def box27686_20_gram1034_run32 : Option (Grid 12) := box27686_20_gram1034_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1034_run32_eq : (box27686_20_gram1034_run0.bind (run row27686Orientation.signs 13 0x9084807387a14081903184a08490a4809840a084917497839183)) = box27686_20_gram1034_run32 := by decide +kernel

private theorem box27686_20_gram1034_run : box27686_20_gram1033_left.bind (run row27686Orientation.signs 45 0x9084807387a14081903184a08490a4809840a0849174978391838173807387a1a081408184a08490984081939173817391749783807387a198a087a084a0a940849380734031984084a787a3a0738073a471a371437187317031) = box27686_20_gram1034_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9084807387a14081903184a08490a4809840a0849174978391838173807387a1a081408184a08490984081939173817391749783807387a198a087a084a0a940849380734031984084a787a3a0738073a471a371437187317031 box27686_20_gram1034_run0_eq (box27686_20_gram1034_run32_eq)

def box27686_20_gram1034 : Tree 12 := .close 45 0x9084807387a14081903184a08490a4809840a0849174978391838173807387a1a081408184a08490984081939173817391749783807387a198a087a084a0a940849380734031984084a787a3a0738073a471a371437187317031
private theorem box27686_20_gram1034_checked : box27686_20_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1033_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1034_run (by decide +kernel)

private def box27686_20_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1033_right.bind (run row27686Orientation.signs 9 0x98302130807387a1327087a3a37187317031))).map Grid.toRows)
private def box27686_20_gram1035_run0 : Option (Grid 12) := box27686_20_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1035_run0_eq : (box27686_20_gram1033_right.bind (run row27686Orientation.signs 9 0x98302130807387a1327087a3a37187317031)) = box27686_20_gram1035_run0 := by decide +kernel

private theorem box27686_20_gram1035_run : box27686_20_gram1033_right.bind (run row27686Orientation.signs 9 0x98302130807387a1327087a3a37187317031) = box27686_20_gram1035_run0 :=
  box27686_20_gram1035_run0_eq

private def box27686_20_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1035_run0 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram1035_left : Option (Grid 12) := box27686_20_gram1035_leftRows.map Grid.ofRows
private theorem box27686_20_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1035_run0 0 0 1 10 (104582511931712) false = box27686_20_gram1035_left := by decide +kernel

private def box27686_20_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1035_run0 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram1035_right : Option (Grid 12) := box27686_20_gram1035_rightRows.map Grid.ofRows
private theorem box27686_20_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1035_run0 0 0 1 10 (104582511931712) true = box27686_20_gram1035_right := by decide +kernel

private def box27686_20_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1035_left.bind (run row27686Orientation.signs 32 0x90848093408198718471974190318490719491748193978391838173807387a1408197318731903184a0849091748193978391738173807387a1917497838173a07387a1))).map Grid.toRows)
private def box27686_20_gram1036_run0 : Option (Grid 12) := box27686_20_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1036_run0_eq : (box27686_20_gram1035_left.bind (run row27686Orientation.signs 32 0x90848093408198718471974190318490719491748193978391838173807387a1408197318731903184a0849091748193978391738173807387a1917497838173a07387a1)) = box27686_20_gram1036_run0 := by decide +kernel

private def box27686_20_gram1036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1036_run0.bind (run row27686Orientation.signs 2 0x90848093))).map Grid.toRows)
private def box27686_20_gram1036_run32 : Option (Grid 12) := box27686_20_gram1036_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1036_run32_eq : (box27686_20_gram1036_run0.bind (run row27686Orientation.signs 2 0x90848093)) = box27686_20_gram1036_run32 := by decide +kernel

private theorem box27686_20_gram1036_run : box27686_20_gram1035_left.bind (run row27686Orientation.signs 34 0x90848093408198718471974190318490719491748193978391838173807387a1408197318731903184a0849091748193978391738173807387a1917497838173a07387a1) = box27686_20_gram1036_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x90848093408198718471974190318490719491748193978391838173807387a1408197318731903184a0849091748193978391738173807387a1917497838173a07387a1 box27686_20_gram1036_run0_eq (box27686_20_gram1036_run32_eq)

def box27686_20_gram1036 : Tree 12 := .close 34 0x90848093408198718471974190318490719491748193978391838173807387a1408197318731903184a0849091748193978391738173807387a1917497838173a07387a1
private theorem box27686_20_gram1036_checked : box27686_20_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1035_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1036_run (by decide +kernel)

private def box27686_20_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1035_right.bind (run row27686Orientation.signs 8 0x32705471705143a775a1a471a371a051))).map Grid.toRows)
private def box27686_20_gram1037_run0 : Option (Grid 12) := box27686_20_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1037_run0_eq : (box27686_20_gram1035_right.bind (run row27686Orientation.signs 8 0x32705471705143a775a1a471a371a051)) = box27686_20_gram1037_run0 := by decide +kernel

private theorem box27686_20_gram1037_run : box27686_20_gram1035_right.bind (run row27686Orientation.signs 8 0x32705471705143a775a1a471a371a051) = box27686_20_gram1037_run0 :=
  box27686_20_gram1037_run0_eq

private def box27686_20_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1037_run0 0 0 3 7 (106687073177002) false).map Grid.toRows)
private def box27686_20_gram1037_left : Option (Grid 12) := box27686_20_gram1037_leftRows.map Grid.ofRows
private theorem box27686_20_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1037_run0 0 0 3 7 (106687073177002) false = box27686_20_gram1037_left := by decide +kernel

private def box27686_20_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1037_run0 0 0 3 7 (106687073177002) true).map Grid.toRows)
private def box27686_20_gram1037_right : Option (Grid 12) := box27686_20_gram1037_rightRows.map Grid.ofRows
private theorem box27686_20_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1037_run0 0 0 3 7 (106687073177002) true = box27686_20_gram1037_right := by decide +kernel

private def box27686_20_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1037_left.bind (run row27686Orientation.signs 32 0x715252b6b281b19882a7b597b1979174b2a3b793819397838273917387a1b7819571a2719731873121a0b398917481939783b1839173817387a1a2719840b3989174819397838173807387a184a021a0849098409174819397838173807387a1a27184a021a09174849381939783914387a152a1a2714031327043a78193a07380739143a37143717031))).map Grid.toRows)
private def box27686_20_gram1038_run0 : Option (Grid 12) := box27686_20_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1038_run0_eq : (box27686_20_gram1037_left.bind (run row27686Orientation.signs 32 0x715252b6b281b19882a7b597b1979174b2a3b793819397838273917387a1b7819571a2719731873121a0b398917481939783b1839173817387a1a2719840b3989174819397838173807387a184a021a0849098409174819397838173807387a1a27184a021a09174849381939783914387a152a1a2714031327043a78193a07380739143a37143717031)) = box27686_20_gram1038_run0 := by decide +kernel

private def box27686_20_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1038_run0.bind (run row27686Orientation.signs 32 0x715252b6b281b19882a7b597b1979174b2a3b793819397838273917387a1b7819571a2719731873121a0b398917481939783b1839173817387a1a2719840b39891748193978381738073))).map Grid.toRows)
private def box27686_20_gram1038_run32 : Option (Grid 12) := box27686_20_gram1038_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1038_run32_eq : (box27686_20_gram1038_run0.bind (run row27686Orientation.signs 32 0x715252b6b281b19882a7b597b1979174b2a3b793819397838273917387a1b7819571a2719731873121a0b398917481939783b1839173817387a1a2719840b39891748193978381738073)) = box27686_20_gram1038_run32 := by decide +kernel

private def box27686_20_gram1038_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1038_run32.bind (run row27686Orientation.signs 5 0x715252b6b281b19882a7))).map Grid.toRows)
private def box27686_20_gram1038_run64 : Option (Grid 12) := box27686_20_gram1038_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1038_run64_eq : (box27686_20_gram1038_run32.bind (run row27686Orientation.signs 5 0x715252b6b281b19882a7)) = box27686_20_gram1038_run64 := by decide +kernel

private theorem box27686_20_gram1038_run : box27686_20_gram1037_left.bind (run row27686Orientation.signs 69 0x715252b6b281b19882a7b597b1979174b2a3b793819397838273917387a1b7819571a2719731873121a0b398917481939783b1839173817387a1a2719840b3989174819397838173807387a184a021a0849098409174819397838173807387a1a27184a021a09174849381939783914387a152a1a2714031327043a78193a07380739143a37143717031) = box27686_20_gram1038_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x715252b6b281b19882a7b597b1979174b2a3b793819397838273917387a1b7819571a2719731873121a0b398917481939783b1839173817387a1a2719840b3989174819397838173807387a184a021a0849098409174819397838173807387a1a27184a021a09174849381939783914387a152a1a2714031327043a78193a07380739143a37143717031 box27686_20_gram1038_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x715252b6b281b19882a7b597b1979174b2a3b793819397838273917387a1b7819571a2719731873121a0b398917481939783b1839173817387a1a2719840b39891748193978381738073 box27686_20_gram1038_run32_eq (box27686_20_gram1038_run64_eq))

def box27686_20_gram1038 : Tree 12 := .close 69 0x715252b6b281b19882a7b597b1979174b2a3b793819397838273917387a1b7819571a2719731873121a0b398917481939783b1839173817387a1a2719840b3989174819397838173807387a184a021a0849098409174819397838173807387a1a27184a021a09174849381939783914387a152a1a2714031327043a78193a07380739143a37143717031
private theorem box27686_20_gram1038_checked : box27686_20_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1037_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1038_run (by decide +kernel)

private def box27686_20_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1037_right.bind (run row27686Orientation.signs 32 0x98b6967597839753954387a186217621984096b861a590435431a621862184a082a08490984061a58173807387a19571a2719541a62184a021308493819380739753765391436372615287a152a1a27140313270213043a75273a073a371537132717031))).map Grid.toRows)
private def box27686_20_gram1039_run0 : Option (Grid 12) := box27686_20_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1039_run0_eq : (box27686_20_gram1037_right.bind (run row27686Orientation.signs 32 0x98b6967597839753954387a186217621984096b861a590435431a621862184a082a08490984061a58173807387a19571a2719541a62184a021308493819380739753765391436372615287a152a1a27140313270213043a75273a073a371537132717031)) = box27686_20_gram1039_run0 := by decide +kernel

private def box27686_20_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1039_run0.bind (run row27686Orientation.signs 18 0x98b6967597839753954387a186217621984096b861a590435431a621862184a082a08490))).map Grid.toRows)
private def box27686_20_gram1039_run32 : Option (Grid 12) := box27686_20_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1039_run32_eq : (box27686_20_gram1039_run0.bind (run row27686Orientation.signs 18 0x98b6967597839753954387a186217621984096b861a590435431a621862184a082a08490)) = box27686_20_gram1039_run32 := by decide +kernel

private theorem box27686_20_gram1039_run : box27686_20_gram1037_right.bind (run row27686Orientation.signs 50 0x98b6967597839753954387a186217621984096b861a590435431a621862184a082a08490984061a58173807387a19571a2719541a62184a021308493819380739753765391436372615287a152a1a27140313270213043a75273a073a371537132717031) = box27686_20_gram1039_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b6967597839753954387a186217621984096b861a590435431a621862184a082a08490984061a58173807387a19571a2719541a62184a021308493819380739753765391436372615287a152a1a27140313270213043a75273a073a371537132717031 box27686_20_gram1039_run0_eq (box27686_20_gram1039_run32_eq)

def box27686_20_gram1039 : Tree 12 := .close 50 0x98b6967597839753954387a186217621984096b861a590435431a621862184a082a08490984061a58173807387a19571a2719541a62184a021308493819380739753765391436372615287a152a1a27140313270213043a75273a073a371537132717031
private theorem box27686_20_gram1039_checked : box27686_20_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1037_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1039_run (by decide +kernel)

def box27686_20_gram1037 : Tree 12 := .split 8 0x32705471705143a775a1a471a371a051 3 7 (106687073177002) box27686_20_gram1038 box27686_20_gram1039
private theorem box27686_20_gram1037_checked : box27686_20_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1035_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1037_run box27686_20_gram1037_left_eq box27686_20_gram1037_right_eq box27686_20_gram1038_checked box27686_20_gram1039_checked

def box27686_20_gram1035 : Tree 12 := .split 9 0x98302130807387a1327087a3a37187317031 1 10 (104582511931712) box27686_20_gram1036 box27686_20_gram1037
private theorem box27686_20_gram1035_checked : box27686_20_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1033_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1035_run box27686_20_gram1035_left_eq box27686_20_gram1035_right_eq box27686_20_gram1036_checked box27686_20_gram1037_checked

def box27686_20_gram1033 : Tree 12 := .split 6 0xa051a2735043a37143713271 1 7 (-58767201607449) box27686_20_gram1034 box27686_20_gram1035
private theorem box27686_20_gram1033_checked : box27686_20_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1027_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1033_run box27686_20_gram1033_left_eq box27686_20_gram1033_right_eq box27686_20_gram1034_checked box27686_20_gram1035_checked

def box27686_20_gram1027 : Tree 12 := .split 2 0x54a1a471 3 7 (100747079824984) box27686_20_gram1028 box27686_20_gram1033
private theorem box27686_20_gram1027_checked : box27686_20_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1023_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1027_run box27686_20_gram1027_left_eq box27686_20_gram1027_right_eq box27686_20_gram1028_checked box27686_20_gram1033_checked

def box27686_20_gram1023 : Tree 12 := .split 0 0x0 1 10 (93128684350646) box27686_20_gram1024 box27686_20_gram1027
theorem box27686_20_gram1023_checked : box27686_20_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1022_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1023_run box27686_20_gram1023_left_eq box27686_20_gram1023_right_eq box27686_20_gram1024_checked box27686_20_gram1027_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
