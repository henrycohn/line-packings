module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1108_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_14_gram1109_run0 : Option (Grid 12) := box27686_14_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1109_run0_eq : (box27686_14_gram1108_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_14_gram1109_run0 := by decide +kernel

private theorem box27686_14_gram1109_run : box27686_14_gram1108_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_14_gram1109_run0 :=
  box27686_14_gram1109_run0_eq

private def box27686_14_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1109_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1109_left : Option (Grid 12) := box27686_14_gram1109_leftRows.map Grid.ofRows
private theorem box27686_14_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1109_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1109_left := by decide +kernel

private def box27686_14_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1109_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1109_right : Option (Grid 12) := box27686_14_gram1109_rightRows.map Grid.ofRows
private theorem box27686_14_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1109_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1109_right := by decide +kernel

private def box27686_14_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1109_left.bind (run row27686Orientation.signs 3 0x403191734371))).map Grid.toRows)
private def box27686_14_gram1110_run0 : Option (Grid 12) := box27686_14_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1110_run0_eq : (box27686_14_gram1109_left.bind (run row27686Orientation.signs 3 0x403191734371)) = box27686_14_gram1110_run0 := by decide +kernel

private theorem box27686_14_gram1110_run : box27686_14_gram1109_left.bind (run row27686Orientation.signs 3 0x403191734371) = box27686_14_gram1110_run0 :=
  box27686_14_gram1110_run0_eq

private def box27686_14_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1110_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram1110_left : Option (Grid 12) := box27686_14_gram1110_leftRows.map Grid.ofRows
private theorem box27686_14_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1110_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram1110_left := by decide +kernel

private def box27686_14_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1110_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram1110_right : Option (Grid 12) := box27686_14_gram1110_rightRows.map Grid.ofRows
private theorem box27686_14_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1110_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram1110_right := by decide +kernel

private def box27686_14_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1110_left.bind (run row27686Orientation.signs 32 0xa1848193917397a198a084a091a0a4908490a98090a880a4a08491749783807387a18741a940a08484938193984398a084a0a9409840914087a38493a0738073a341403184a787a39143a471a37143717031))).map Grid.toRows)
private def box27686_14_gram1111_run0 : Option (Grid 12) := box27686_14_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1111_run0_eq : (box27686_14_gram1110_left.bind (run row27686Orientation.signs 32 0xa1848193917397a198a084a091a0a4908490a98090a880a4a08491749783807387a18741a940a08484938193984398a084a0a9409840914087a38493a0738073a341403184a787a39143a471a37143717031)) = box27686_14_gram1111_run0 := by decide +kernel

private def box27686_14_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1111_run0.bind (run row27686Orientation.signs 9 0xa1848193917397a198a084a091a0a4908490))).map Grid.toRows)
private def box27686_14_gram1111_run32 : Option (Grid 12) := box27686_14_gram1111_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1111_run32_eq : (box27686_14_gram1111_run0.bind (run row27686Orientation.signs 9 0xa1848193917397a198a084a091a0a4908490)) = box27686_14_gram1111_run32 := by decide +kernel

private theorem box27686_14_gram1111_run : box27686_14_gram1110_left.bind (run row27686Orientation.signs 41 0xa1848193917397a198a084a091a0a4908490a98090a880a4a08491749783807387a18741a940a08484938193984398a084a0a9409840914087a38493a0738073a341403184a787a39143a471a37143717031) = box27686_14_gram1111_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa1848193917397a198a084a091a0a4908490a98090a880a4a08491749783807387a18741a940a08484938193984398a084a0a9409840914087a38493a0738073a341403184a787a39143a471a37143717031 box27686_14_gram1111_run0_eq (box27686_14_gram1111_run32_eq)

def box27686_14_gram1111 : Tree 12 := .close 41 0xa1848193917397a198a084a091a0a4908490a98090a880a4a08491749783807387a18741a940a08484938193984398a084a0a9409840914087a38493a0738073a341403184a787a39143a471a37143717031
private theorem box27686_14_gram1111_checked : box27686_14_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1110_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1111_run (by decide +kernel)

private def box27686_14_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1110_right.bind (run row27686Orientation.signs 32 0x973191a871a881a7a18771949174819397839873917387a1a971874197318490a98091748193978398739173807387a1847187419031917481939783917387a198409174819397839173807387a1847181939783987387a1849381939873874198a084a0a940974091408493807398714031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram1112_run0 : Option (Grid 12) := box27686_14_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1112_run0_eq : (box27686_14_gram1110_right.bind (run row27686Orientation.signs 32 0x973191a871a881a7a18771949174819397839873917387a1a971874197318490a98091748193978398739173807387a1847187419031917481939783917387a198409174819397839173807387a1847181939783987387a1849381939873874198a084a0a940974091408493807398714031974087a3a0739143a471a371437197417031)) = box27686_14_gram1112_run0 := by decide +kernel

private def box27686_14_gram1112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1112_run0.bind (run row27686Orientation.signs 32 0x973191a871a881a7a18771949174819397839873917387a1a971874197318490a98091748193978398739173807387a1847187419031917481939783917387a198409174))).map Grid.toRows)
private def box27686_14_gram1112_run32 : Option (Grid 12) := box27686_14_gram1112_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1112_run32_eq : (box27686_14_gram1112_run0.bind (run row27686Orientation.signs 32 0x973191a871a881a7a18771949174819397839873917387a1a971874197318490a98091748193978398739173807387a1847187419031917481939783917387a198409174)) = box27686_14_gram1112_run32 := by decide +kernel

private def box27686_14_gram1112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1112_run32.bind (run row27686Orientation.signs 2 0x973191a8))).map Grid.toRows)
private def box27686_14_gram1112_run64 : Option (Grid 12) := box27686_14_gram1112_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1112_run64_eq : (box27686_14_gram1112_run32.bind (run row27686Orientation.signs 2 0x973191a8)) = box27686_14_gram1112_run64 := by decide +kernel

private theorem box27686_14_gram1112_run : box27686_14_gram1110_right.bind (run row27686Orientation.signs 66 0x973191a871a881a7a18771949174819397839873917387a1a971874197318490a98091748193978398739173807387a1847187419031917481939783917387a198409174819397839173807387a1847181939783987387a1849381939873874198a084a0a940974091408493807398714031974087a3a0739143a471a371437197417031) = box27686_14_gram1112_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x973191a871a881a7a18771949174819397839873917387a1a971874197318490a98091748193978398739173807387a1847187419031917481939783917387a198409174819397839173807387a1847181939783987387a1849381939873874198a084a0a940974091408493807398714031974087a3a0739143a471a371437197417031 box27686_14_gram1112_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x973191a871a881a7a18771949174819397839873917387a1a971874197318490a98091748193978398739173807387a1847187419031917481939783917387a198409174 box27686_14_gram1112_run32_eq (box27686_14_gram1112_run64_eq))

def box27686_14_gram1112 : Tree 12 := .close 66 0x973191a871a881a7a18771949174819397839873917387a1a971874197318490a98091748193978398739173807387a1847187419031917481939783917387a198409174819397839173807387a1847181939783987387a1849381939873874198a084a0a940974091408493807398714031974087a3a0739143a471a371437197417031
private theorem box27686_14_gram1112_checked : box27686_14_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1110_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1112_run (by decide +kernel)

def box27686_14_gram1110 : Tree 12 := .split 3 0x403191734371 1 7 (-79087867400196) box27686_14_gram1111 box27686_14_gram1112
private theorem box27686_14_gram1110_checked : box27686_14_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1109_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1110_run box27686_14_gram1110_left_eq box27686_14_gram1110_right_eq box27686_14_gram1111_checked box27686_14_gram1112_checked

private def box27686_14_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1109_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_14_gram1113_run0 : Option (Grid 12) := box27686_14_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1113_run0_eq : (box27686_14_gram1109_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_14_gram1113_run0 := by decide +kernel

private theorem box27686_14_gram1113_run : box27686_14_gram1109_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_14_gram1113_run0 :=
  box27686_14_gram1113_run0_eq

private def box27686_14_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1113_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram1113_left : Option (Grid 12) := box27686_14_gram1113_leftRows.map Grid.ofRows
private theorem box27686_14_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1113_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram1113_left := by decide +kernel

private def box27686_14_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1113_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram1113_right : Option (Grid 12) := box27686_14_gram1113_rightRows.map Grid.ofRows
private theorem box27686_14_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1113_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram1113_right := by decide +kernel

private def box27686_14_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1113_left.bind (run row27686Orientation.signs 32 0xa980a94090a880a4a0848073984387a187a084a0807387a38493819398a0a940984084a7a37584939173a0738073914375a1a471a37153714371873175317031))).map Grid.toRows)
private def box27686_14_gram1114_run0 : Option (Grid 12) := box27686_14_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1114_run0_eq : (box27686_14_gram1113_left.bind (run row27686Orientation.signs 32 0xa980a94090a880a4a0848073984387a187a084a0807387a38493819398a0a940984084a7a37584939173a0738073914375a1a471a37153714371873175317031)) = box27686_14_gram1114_run0 := by decide +kernel

private theorem box27686_14_gram1114_run : box27686_14_gram1113_left.bind (run row27686Orientation.signs 32 0xa980a94090a880a4a0848073984387a187a084a0807387a38493819398a0a940984084a7a37584939173a0738073914375a1a471a37153714371873175317031) = box27686_14_gram1114_run0 :=
  box27686_14_gram1114_run0_eq

def box27686_14_gram1114 : Tree 12 := .close 32 0xa980a94090a880a4a0848073984387a187a084a0807387a38493819398a0a940984084a7a37584939173a0738073914375a1a471a37153714371873175317031
private theorem box27686_14_gram1114_checked : box27686_14_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1113_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1114_run (by decide +kernel)

private def box27686_14_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1113_right.bind (run row27686Orientation.signs 15 0x87418493819398a084a0a940807384a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_14_gram1115_run0 : Option (Grid 12) := box27686_14_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1115_run0_eq : (box27686_14_gram1113_right.bind (run row27686Orientation.signs 15 0x87418493819398a084a0a940807384a787a3a0739143a471a37143717031)) = box27686_14_gram1115_run0 := by decide +kernel

private theorem box27686_14_gram1115_run : box27686_14_gram1113_right.bind (run row27686Orientation.signs 15 0x87418493819398a084a0a940807384a787a3a0739143a471a37143717031) = box27686_14_gram1115_run0 :=
  box27686_14_gram1115_run0_eq

private def box27686_14_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1115_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1115_left : Option (Grid 12) := box27686_14_gram1115_leftRows.map Grid.ofRows
private theorem box27686_14_gram1115_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1115_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1115_left := by decide +kernel

private def box27686_14_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1115_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1115_right : Option (Grid 12) := box27686_14_gram1115_rightRows.map Grid.ofRows
private theorem box27686_14_gram1115_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1115_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1115_right := by decide +kernel

private def box27686_14_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1115_left.bind (run row27686Orientation.signs 11 0x40a8409884a7a48780a48073984387a184a1a471a051))).map Grid.toRows)
private def box27686_14_gram1116_run0 : Option (Grid 12) := box27686_14_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1116_run0_eq : (box27686_14_gram1115_left.bind (run row27686Orientation.signs 11 0x40a8409884a7a48780a48073984387a184a1a471a051)) = box27686_14_gram1116_run0 := by decide +kernel

private theorem box27686_14_gram1116_run : box27686_14_gram1115_left.bind (run row27686Orientation.signs 11 0x40a8409884a7a48780a48073984387a184a1a471a051) = box27686_14_gram1116_run0 :=
  box27686_14_gram1116_run0_eq

def box27686_14_gram1116 : Tree 12 := .close 11 0x40a8409884a7a48780a48073984387a184a1a471a051
private theorem box27686_14_gram1116_checked : box27686_14_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1115_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1116_run (by decide +kernel)

private def box27686_14_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1115_right.bind (run row27686Orientation.signs 24 0xa9719731a9809840a08491749783807387a184a1a051874190315031819391735371984084a79174978387a175a1a471))).map Grid.toRows)
private def box27686_14_gram1117_run0 : Option (Grid 12) := box27686_14_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1117_run0_eq : (box27686_14_gram1115_right.bind (run row27686Orientation.signs 24 0xa9719731a9809840a08491749783807387a184a1a051874190315031819391735371984084a79174978387a175a1a471)) = box27686_14_gram1117_run0 := by decide +kernel

private theorem box27686_14_gram1117_run : box27686_14_gram1115_right.bind (run row27686Orientation.signs 24 0xa9719731a9809840a08491749783807387a184a1a051874190315031819391735371984084a79174978387a175a1a471) = box27686_14_gram1117_run0 :=
  box27686_14_gram1117_run0_eq

def box27686_14_gram1117 : Tree 12 := .close 24 0xa9719731a9809840a08491749783807387a184a1a051874190315031819391735371984084a79174978387a175a1a471
private theorem box27686_14_gram1117_checked : box27686_14_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1115_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1117_run (by decide +kernel)

def box27686_14_gram1115 : Tree 12 := .split 15 0x87418493819398a084a0a940807384a787a3a0739143a471a37143717031 1 10 (125440880142127) box27686_14_gram1116 box27686_14_gram1117
private theorem box27686_14_gram1115_checked : box27686_14_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1113_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1115_run box27686_14_gram1115_left_eq box27686_14_gram1115_right_eq box27686_14_gram1116_checked box27686_14_gram1117_checked

def box27686_14_gram1113 : Tree 12 := .split 2 0x40314371 1 7 (-79087867400196) box27686_14_gram1114 box27686_14_gram1115
private theorem box27686_14_gram1113_checked : box27686_14_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1109_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1113_run box27686_14_gram1113_left_eq box27686_14_gram1113_right_eq box27686_14_gram1114_checked box27686_14_gram1115_checked

def box27686_14_gram1109 : Tree 12 := .split 3 0xa051507375a1 3 7 (74934844523091) box27686_14_gram1110 box27686_14_gram1113
theorem box27686_14_gram1109_checked : box27686_14_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1108_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1109_run box27686_14_gram1109_left_eq box27686_14_gram1109_right_eq box27686_14_gram1110_checked box27686_14_gram1113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
