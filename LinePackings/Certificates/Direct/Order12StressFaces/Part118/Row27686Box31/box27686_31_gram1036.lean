module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1035_left.bind (run row27686Orientation.signs 11 0x984084719731403184a780739143a471637143717031))).map Grid.toRows)
private def box27686_31_gram1036_run0 : Option (Grid 12) := box27686_31_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1036_run0_eq : (box27686_31_gram1035_left.bind (run row27686Orientation.signs 11 0x984084719731403184a780739143a471637143717031)) = box27686_31_gram1036_run0 := by decide +kernel

private theorem box27686_31_gram1036_run : box27686_31_gram1035_left.bind (run row27686Orientation.signs 11 0x984084719731403184a780739143a471637143717031) = box27686_31_gram1036_run0 :=
  box27686_31_gram1036_run0_eq

private def box27686_31_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1036_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram1036_left : Option (Grid 12) := box27686_31_gram1036_leftRows.map Grid.ofRows
private theorem box27686_31_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1036_run0 0 0 1 10 (152168384766561) false = box27686_31_gram1036_left := by decide +kernel

private def box27686_31_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1036_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram1036_right : Option (Grid 12) := box27686_31_gram1036_rightRows.map Grid.ofRows
private theorem box27686_31_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1036_run0 0 0 1 10 (152168384766561) true = box27686_31_gram1036_right := by decide +kernel

private def box27686_31_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1036_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_31_gram1037_run0 : Option (Grid 12) := box27686_31_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1037_run0_eq : (box27686_31_gram1036_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_31_gram1037_run0 := by decide +kernel

private theorem box27686_31_gram1037_run : box27686_31_gram1036_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_31_gram1037_run0 :=
  box27686_31_gram1037_run0_eq

private def box27686_31_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1037_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram1037_left : Option (Grid 12) := box27686_31_gram1037_leftRows.map Grid.ofRows
private theorem box27686_31_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1037_run0 0 0 3 7 (16378429726693) false = box27686_31_gram1037_left := by decide +kernel

private def box27686_31_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1037_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram1037_right : Option (Grid 12) := box27686_31_gram1037_rightRows.map Grid.ofRows
private theorem box27686_31_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1037_run0 0 0 3 7 (16378429726693) true = box27686_31_gram1037_right := by decide +kernel

private def box27686_31_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1037_left.bind (run row27686Orientation.signs 9 0x75a392a3a27363723270a940a07353717031))).map Grid.toRows)
private def box27686_31_gram1038_run0 : Option (Grid 12) := box27686_31_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1038_run0_eq : (box27686_31_gram1037_left.bind (run row27686Orientation.signs 9 0x75a392a3a27363723270a940a07353717031)) = box27686_31_gram1038_run0 := by decide +kernel

private theorem box27686_31_gram1038_run : box27686_31_gram1037_left.bind (run row27686Orientation.signs 9 0x75a392a3a27363723270a940a07353717031) = box27686_31_gram1038_run0 :=
  box27686_31_gram1038_run0_eq

private def box27686_31_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1038_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram1038_left : Option (Grid 12) := box27686_31_gram1038_leftRows.map Grid.ofRows
private theorem box27686_31_gram1038_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1038_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram1038_left := by decide +kernel

private def box27686_31_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1038_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram1038_right : Option (Grid 12) := box27686_31_gram1038_rightRows.map Grid.ofRows
private theorem box27686_31_gram1038_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1038_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram1038_right := by decide +kernel

private def box27686_31_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1038_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a590a381939873967382739173217363529671a62132a0a9409740914061a587a390a32173a073a653769263525371a341403192a032a03270a940974090a35273a073914375a1a4716371537143717031))).map Grid.toRows)
private def box27686_31_gram1039_run0 : Option (Grid 12) := box27686_31_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1039_run0_eq : (box27686_31_gram1038_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a590a381939873967382739173217363529671a62132a0a9409740914061a587a390a32173a073a653769263525371a341403192a032a03270a940974090a35273a073914375a1a4716371537143717031)) = box27686_31_gram1039_run0 := by decide +kernel

private def box27686_31_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1039_run0.bind (run row27686Orientation.signs 17 0x98b698739671862176219740914086b961a590a38193987396738273917321736352))).map Grid.toRows)
private def box27686_31_gram1039_run32 : Option (Grid 12) := box27686_31_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1039_run32_eq : (box27686_31_gram1039_run0.bind (run row27686Orientation.signs 17 0x98b698739671862176219740914086b961a590a38193987396738273917321736352)) = box27686_31_gram1039_run32 := by decide +kernel

private theorem box27686_31_gram1039_run : box27686_31_gram1038_left.bind (run row27686Orientation.signs 49 0x98b698739671862176219740914086b961a590a381939873967382739173217363529671a62132a0a9409740914061a587a390a32173a073a653769263525371a341403192a032a03270a940974090a35273a073914375a1a4716371537143717031) = box27686_31_gram1039_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b698739671862176219740914086b961a590a381939873967382739173217363529671a62132a0a9409740914061a587a390a32173a073a653769263525371a341403192a032a03270a940974090a35273a073914375a1a4716371537143717031 box27686_31_gram1039_run0_eq (box27686_31_gram1039_run32_eq)

def box27686_31_gram1039 : Tree 12 := .close 49 0x98b698739671862176219740914086b961a590a381939873967382739173217363529671a62132a0a9409740914061a587a390a32173a073a653769263525371a341403192a032a03270a940974090a35273a073914375a1a4716371537143717031
private theorem box27686_31_gram1039_checked : box27686_31_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1038_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1039_run (by decide +kernel)

private def box27686_31_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1038_right.bind (run row27686Orientation.signs 32 0x5296926592a352739562967195715371762192a0a9409740914096b861a575a392a390a398735273a6218621a940974061a587a390a3a273827381732173a073a653769263525371a341403192a03270a940974087a375a35273914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram1040_run0 : Option (Grid 12) := box27686_31_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1040_run0_eq : (box27686_31_gram1038_right.bind (run row27686Orientation.signs 32 0x5296926592a352739562967195715371762192a0a9409740914096b861a575a392a390a398735273a6218621a940974061a587a390a3a273827381732173a073a653769263525371a341403192a03270a940974087a375a35273914375a1a471a371537143717031)) = box27686_31_gram1040_run0 := by decide +kernel

private def box27686_31_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1040_run0.bind (run row27686Orientation.signs 20 0x5296926592a352739562967195715371762192a0a9409740914096b861a575a392a390a398735273))).map Grid.toRows)
private def box27686_31_gram1040_run32 : Option (Grid 12) := box27686_31_gram1040_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1040_run32_eq : (box27686_31_gram1040_run0.bind (run row27686Orientation.signs 20 0x5296926592a352739562967195715371762192a0a9409740914096b861a575a392a390a398735273)) = box27686_31_gram1040_run32 := by decide +kernel

private theorem box27686_31_gram1040_run : box27686_31_gram1038_right.bind (run row27686Orientation.signs 52 0x5296926592a352739562967195715371762192a0a9409740914096b861a575a392a390a398735273a6218621a940974061a587a390a3a273827381732173a073a653769263525371a341403192a03270a940974087a375a35273914375a1a471a371537143717031) = box27686_31_gram1040_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x5296926592a352739562967195715371762192a0a9409740914096b861a575a392a390a398735273a6218621a940974061a587a390a3a273827381732173a073a653769263525371a341403192a03270a940974087a375a35273914375a1a471a371537143717031 box27686_31_gram1040_run0_eq (box27686_31_gram1040_run32_eq)

def box27686_31_gram1040 : Tree 12 := .close 52 0x5296926592a352739562967195715371762192a0a9409740914096b861a575a392a390a398735273a6218621a940974061a587a390a3a273827381732173a073a653769263525371a341403192a03270a940974087a375a35273914375a1a471a371537143717031
private theorem box27686_31_gram1040_checked : box27686_31_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1038_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1040_run (by decide +kernel)

def box27686_31_gram1038 : Tree 12 := .split 9 0x75a392a3a27363723270a940a07353717031 1 7 (-92051113150989) box27686_31_gram1039 box27686_31_gram1040
private theorem box27686_31_gram1038_checked : box27686_31_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1037_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1038_run box27686_31_gram1038_left_eq box27686_31_gram1038_right_eq box27686_31_gram1039_checked box27686_31_gram1040_checked

private def box27686_31_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1037_right.bind (run row27686Orientation.signs 17 0x769292a3a940974090a392a0a94075a390a3a273637240313270a940a07343717031))).map Grid.toRows)
private def box27686_31_gram1041_run0 : Option (Grid 12) := box27686_31_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1041_run0_eq : (box27686_31_gram1037_right.bind (run row27686Orientation.signs 17 0x769292a3a940974090a392a0a94075a390a3a273637240313270a940a07343717031)) = box27686_31_gram1041_run0 := by decide +kernel

private theorem box27686_31_gram1041_run : box27686_31_gram1037_right.bind (run row27686Orientation.signs 17 0x769292a3a940974090a392a0a94075a390a3a273637240313270a940a07343717031) = box27686_31_gram1041_run0 :=
  box27686_31_gram1041_run0_eq

private def box27686_31_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1041_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram1041_left : Option (Grid 12) := box27686_31_gram1041_leftRows.map Grid.ofRows
private theorem box27686_31_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1041_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram1041_left := by decide +kernel

private def box27686_31_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1041_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram1041_right : Option (Grid 12) := box27686_31_gram1041_rightRows.map Grid.ofRows
private theorem box27686_31_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1041_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram1041_right := by decide +kernel

private def box27686_31_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1041_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b961a58193987396738273917363529671a62176219740914061a587a390a352732173a65363527632537140313270527375a16371537143717031))).map Grid.toRows)
private def box27686_31_gram1042_run0 : Option (Grid 12) := box27686_31_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1042_run0_eq : (box27686_31_gram1041_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b961a58193987396738273917363529671a62176219740914061a587a390a352732173a65363527632537140313270527375a16371537143717031)) = box27686_31_gram1042_run0 := by decide +kernel

private def box27686_31_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1042_run0.bind (run row27686Orientation.signs 2 0x98b69671))).map Grid.toRows)
private def box27686_31_gram1042_run32 : Option (Grid 12) := box27686_31_gram1042_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1042_run32_eq : (box27686_31_gram1042_run0.bind (run row27686Orientation.signs 2 0x98b69671)) = box27686_31_gram1042_run32 := by decide +kernel

private theorem box27686_31_gram1042_run : box27686_31_gram1041_left.bind (run row27686Orientation.signs 34 0x98b696718621762186b961a58193987396738273917363529671a62176219740914061a587a390a352732173a65363527632537140313270527375a16371537143717031) = box27686_31_gram1042_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b696718621762186b961a58193987396738273917363529671a62176219740914061a587a390a352732173a65363527632537140313270527375a16371537143717031 box27686_31_gram1042_run0_eq (box27686_31_gram1042_run32_eq)

def box27686_31_gram1042 : Tree 12 := .close 34 0x98b696718621762186b961a58193987396738273917363529671a62176219740914061a587a390a352732173a65363527632537140313270527375a16371537143717031
private theorem box27686_31_gram1042_checked : box27686_31_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1041_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1042_run (by decide +kernel)

private def box27686_31_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1041_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a5819398739571a6219740914061a587a390a3a27382732173a073a6536352537140313270a9405273914375a1a471537143717031))).map Grid.toRows)
private def box27686_31_gram1043_run0 : Option (Grid 12) := box27686_31_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1043_run0_eq : (box27686_31_gram1041_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a5819398739571a6219740914061a587a390a3a27382732173a073a6536352537140313270a9405273914375a1a471537143717031)) = box27686_31_gram1043_run0 := by decide +kernel

private def box27686_31_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1043_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_31_gram1043_run32 : Option (Grid 12) := box27686_31_gram1043_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1043_run32_eq : (box27686_31_gram1043_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_31_gram1043_run32 := by decide +kernel

private theorem box27686_31_gram1043_run : box27686_31_gram1041_right.bind (run row27686Orientation.signs 33 0x98b696718621762186b996a561a5819398739571a6219740914061a587a390a3a27382732173a073a6536352537140313270a9405273914375a1a471537143717031) = box27686_31_gram1043_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b696718621762186b996a561a5819398739571a6219740914061a587a390a3a27382732173a073a6536352537140313270a9405273914375a1a471537143717031 box27686_31_gram1043_run0_eq (box27686_31_gram1043_run32_eq)

def box27686_31_gram1043 : Tree 12 := .close 33 0x98b696718621762186b996a561a5819398739571a6219740914061a587a390a3a27382732173a073a6536352537140313270a9405273914375a1a471537143717031
private theorem box27686_31_gram1043_checked : box27686_31_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1041_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1043_run (by decide +kernel)

def box27686_31_gram1041 : Tree 12 := .split 17 0x769292a3a940974090a392a0a94075a390a3a273637240313270a940a07343717031 1 7 (-92051113150989) box27686_31_gram1042 box27686_31_gram1043
private theorem box27686_31_gram1041_checked : box27686_31_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1037_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1041_run box27686_31_gram1041_left_eq box27686_31_gram1041_right_eq box27686_31_gram1042_checked box27686_31_gram1043_checked

def box27686_31_gram1037 : Tree 12 := .split 1 0xa341 3 7 (16378429726693) box27686_31_gram1038 box27686_31_gram1041
private theorem box27686_31_gram1037_checked : box27686_31_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1036_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1037_run box27686_31_gram1037_left_eq box27686_31_gram1037_right_eq box27686_31_gram1038_checked box27686_31_gram1041_checked

private def box27686_31_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1036_right.bind (run row27686Orientation.signs 21 0x32a0a27332a0a27332a0a27332a0a94090a3a273a94075a35371a341a03132a0a273a07375a1a471a341))).map Grid.toRows)
private def box27686_31_gram1044_run0 : Option (Grid 12) := box27686_31_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1044_run0_eq : (box27686_31_gram1036_right.bind (run row27686Orientation.signs 21 0x32a0a27332a0a27332a0a27332a0a94090a3a273a94075a35371a341a03132a0a273a07375a1a471a341)) = box27686_31_gram1044_run0 := by decide +kernel

private theorem box27686_31_gram1044_run : box27686_31_gram1036_right.bind (run row27686Orientation.signs 21 0x32a0a27332a0a27332a0a27332a0a94090a3a273a94075a35371a341a03132a0a273a07375a1a471a341) = box27686_31_gram1044_run0 :=
  box27686_31_gram1044_run0_eq

private def box27686_31_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1044_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram1044_left : Option (Grid 12) := box27686_31_gram1044_leftRows.map Grid.ofRows
private theorem box27686_31_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1044_run0 0 0 3 7 (16378429726693) false = box27686_31_gram1044_left := by decide +kernel

private def box27686_31_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1044_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram1044_right : Option (Grid 12) := box27686_31_gram1044_rightRows.map Grid.ofRows
private theorem box27686_31_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1044_run0 0 0 3 7 (16378429726693) true = box27686_31_gram1044_right := by decide +kernel

private def box27686_31_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1044_left.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a5769296526052967195715031a6218621914086b961a596a392a39873957352732173a65391437692635232a09670a940974075a392a381a390a3a273827352737692637260525371a3415031403192a032a0a940974043a7a67587a375a392a390a3a2735273a073537143717031))).map Grid.toRows)
private def box27686_31_gram1045_run0 : Option (Grid 12) := box27686_31_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1045_run0_eq : (box27686_31_gram1044_left.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a5769296526052967195715031a6218621914086b961a596a392a39873957352732173a65391437692635232a09670a940974075a392a381a390a3a273827352737692637260525371a3415031403192a032a0a940974043a7a67587a375a392a390a3a2735273a073537143717031)) = box27686_31_gram1045_run0 := by decide +kernel

private def box27686_31_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1045_run0.bind (run row27686Orientation.signs 29 0x9761769060a996b898b661a5769296526052967195715031a6218621914086b961a596a392a39873957352732173a65391437692635232a09670))).map Grid.toRows)
private def box27686_31_gram1045_run32 : Option (Grid 12) := box27686_31_gram1045_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1045_run32_eq : (box27686_31_gram1045_run0.bind (run row27686Orientation.signs 29 0x9761769060a996b898b661a5769296526052967195715031a6218621914086b961a596a392a39873957352732173a65391437692635232a09670)) = box27686_31_gram1045_run32 := by decide +kernel

private theorem box27686_31_gram1045_run : box27686_31_gram1044_left.bind (run row27686Orientation.signs 61 0x9761769060a996b898b661a5769296526052967195715031a6218621914086b961a596a392a39873957352732173a65391437692635232a09670a940974075a392a381a390a3a273827352737692637260525371a3415031403192a032a0a940974043a7a67587a375a392a390a3a2735273a073537143717031) = box27686_31_gram1045_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x9761769060a996b898b661a5769296526052967195715031a6218621914086b961a596a392a39873957352732173a65391437692635232a09670a940974075a392a381a390a3a273827352737692637260525371a3415031403192a032a0a940974043a7a67587a375a392a390a3a2735273a073537143717031 box27686_31_gram1045_run0_eq (box27686_31_gram1045_run32_eq)

def box27686_31_gram1045 : Tree 12 := .close 61 0x9761769060a996b898b661a5769296526052967195715031a6218621914086b961a596a392a39873957352732173a65391437692635232a09670a940974075a392a381a390a3a273827352737692637260525371a3415031403192a032a0a940974043a7a67587a375a392a390a3a2735273a073537143717031
private theorem box27686_31_gram1045_checked : box27686_31_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1044_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1045_run (by decide +kernel)

private def box27686_31_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1044_right.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a5827321739671a6218621762132a0974086b961a590a398739673a2738273217391437692635296715371a62192a032a0a9409740914043a761a587a375a392a381a390a3a27352732173a073a653769263525371a341403192a032a0a940974043a775a392a390a3a2735273a0736372637153717031))).map Grid.toRows)
private def box27686_31_gram1046_run0 : Option (Grid 12) := box27686_31_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1046_run0_eq : (box27686_31_gram1044_right.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a5827321739671a6218621762132a0974086b961a590a398739673a2738273217391437692635296715371a62192a032a0a9409740914043a761a587a375a392a381a390a3a27352732173a073a653769263525371a341403192a032a0a940974043a775a392a390a3a2735273a0736372637153717031)) = box27686_31_gram1046_run0 := by decide +kernel

private def box27686_31_gram1046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1046_run0.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a5827321739671a6218621762132a0974086b961a590a398739673a2738273217391437692635296715371a62192a032a0a94097409140))).map Grid.toRows)
private def box27686_31_gram1046_run32 : Option (Grid 12) := box27686_31_gram1046_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1046_run32_eq : (box27686_31_gram1046_run0.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a5827321739671a6218621762132a0974086b961a590a398739673a2738273217391437692635296715371a62192a032a0a94097409140)) = box27686_31_gram1046_run32 := by decide +kernel

private def box27686_31_gram1046_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1046_run32.bind (run row27686Orientation.signs 2 0x86918621))).map Grid.toRows)
private def box27686_31_gram1046_run64 : Option (Grid 12) := box27686_31_gram1046_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1046_run64_eq : (box27686_31_gram1046_run32.bind (run row27686Orientation.signs 2 0x86918621)) = box27686_31_gram1046_run64 := by decide +kernel

private theorem box27686_31_gram1046_run : box27686_31_gram1044_right.bind (run row27686Orientation.signs 66 0x86918621914086b996b898b661a5827321739671a6218621762132a0974086b961a590a398739673a2738273217391437692635296715371a62192a032a0a9409740914043a761a587a375a392a381a390a3a27352732173a073a653769263525371a341403192a032a0a940974043a775a392a390a3a2735273a0736372637153717031) = box27686_31_gram1046_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x86918621914086b996b898b661a5827321739671a6218621762132a0974086b961a590a398739673a2738273217391437692635296715371a62192a032a0a9409740914043a761a587a375a392a381a390a3a27352732173a073a653769263525371a341403192a032a0a940974043a775a392a390a3a2735273a0736372637153717031 box27686_31_gram1046_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x86918621914086b996b898b661a5827321739671a6218621762132a0974086b961a590a398739673a2738273217391437692635296715371a62192a032a0a94097409140 box27686_31_gram1046_run32_eq (box27686_31_gram1046_run64_eq))

def box27686_31_gram1046 : Tree 12 := .close 66 0x86918621914086b996b898b661a5827321739671a6218621762132a0974086b961a590a398739673a2738273217391437692635296715371a62192a032a0a9409740914043a761a587a375a392a381a390a3a27352732173a073a653769263525371a341403192a032a0a940974043a775a392a390a3a2735273a0736372637153717031
private theorem box27686_31_gram1046_checked : box27686_31_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1044_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1046_run (by decide +kernel)

def box27686_31_gram1044 : Tree 12 := .split 21 0x32a0a27332a0a27332a0a27332a0a94090a3a273a94075a35371a341a03132a0a273a07375a1a471a341 3 7 (16378429726693) box27686_31_gram1045 box27686_31_gram1046
private theorem box27686_31_gram1044_checked : box27686_31_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1036_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1044_run box27686_31_gram1044_left_eq box27686_31_gram1044_right_eq box27686_31_gram1045_checked box27686_31_gram1046_checked

def box27686_31_gram1036 : Tree 12 := .split 11 0x984084719731403184a780739143a471637143717031 1 10 (152168384766561) box27686_31_gram1037 box27686_31_gram1044
theorem box27686_31_gram1036_checked : box27686_31_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1035_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1036_run box27686_31_gram1036_left_eq box27686_31_gram1036_right_eq box27686_31_gram1037_checked box27686_31_gram1044_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
