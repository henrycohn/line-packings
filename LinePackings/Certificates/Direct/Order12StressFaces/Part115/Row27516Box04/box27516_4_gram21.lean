module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.Bounds

/-! # Gram checks for row 27516 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_4_gram21_run0 : Option (Grid 12) := box27516_4_gram21_run0Rows.map Grid.ofRows
private theorem box27516_4_gram21_run0_eq : (box27516_4_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_4_gram21_run0 := by decide +kernel

private theorem box27516_4_gram21_run : box27516_4_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_4_gram21_run0 :=
  box27516_4_gram21_run0_eq

private def box27516_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram21_run0 0 0 5 9 (-60719668733512) false).map Grid.toRows)
private def box27516_4_gram21_left : Option (Grid 12) := box27516_4_gram21_leftRows.map Grid.ofRows
private theorem box27516_4_gram21_left_eq : splitChild? row27516Orientation.signs box27516_4_gram21_run0 0 0 5 9 (-60719668733512) false = box27516_4_gram21_left := by decide +kernel

private def box27516_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram21_run0 0 0 5 9 (-60719668733512) true).map Grid.toRows)
private def box27516_4_gram21_right : Option (Grid 12) := box27516_4_gram21_rightRows.map Grid.ofRows
private theorem box27516_4_gram21_right_eq : splitChild? row27516Orientation.signs box27516_4_gram21_run0 0 0 5 9 (-60719668733512) true = box27516_4_gram21_right := by decide +kernel

private theorem box27516_4_gram22_run : box27516_4_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_4_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_4_gram21_left

private def box27516_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram21_left 0 0 1 9 (87421111765109) false).map Grid.toRows)
private def box27516_4_gram22_left : Option (Grid 12) := box27516_4_gram22_leftRows.map Grid.ofRows
private theorem box27516_4_gram22_left_eq : splitChild? row27516Orientation.signs box27516_4_gram21_left 0 0 1 9 (87421111765109) false = box27516_4_gram22_left := by decide +kernel

private def box27516_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram21_left 0 0 1 9 (87421111765109) true).map Grid.toRows)
private def box27516_4_gram22_right : Option (Grid 12) := box27516_4_gram22_rightRows.map Grid.ofRows
private theorem box27516_4_gram22_right_eq : splitChild? row27516Orientation.signs box27516_4_gram21_left 0 0 1 9 (87421111765109) true = box27516_4_gram22_right := by decide +kernel

private def box27516_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram22_left.bind (run row27516Orientation.signs 13 0x8193706276916094874196419031403171949184849381934391))).map Grid.toRows)
private def box27516_4_gram23_run0 : Option (Grid 12) := box27516_4_gram23_run0Rows.map Grid.ofRows
private theorem box27516_4_gram23_run0_eq : (box27516_4_gram22_left.bind (run row27516Orientation.signs 13 0x8193706276916094874196419031403171949184849381934391)) = box27516_4_gram23_run0 := by decide +kernel

private theorem box27516_4_gram23_run : box27516_4_gram22_left.bind (run row27516Orientation.signs 13 0x8193706276916094874196419031403171949184849381934391) = box27516_4_gram23_run0 :=
  box27516_4_gram23_run0_eq

private def box27516_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram23_run0 0 0 5 9 (-82127033136313) false).map Grid.toRows)
private def box27516_4_gram23_left : Option (Grid 12) := box27516_4_gram23_leftRows.map Grid.ofRows
private theorem box27516_4_gram23_left_eq : splitChild? row27516Orientation.signs box27516_4_gram23_run0 0 0 5 9 (-82127033136313) false = box27516_4_gram23_left := by decide +kernel

private def box27516_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram23_run0 0 0 5 9 (-82127033136313) true).map Grid.toRows)
private def box27516_4_gram23_right : Option (Grid 12) := box27516_4_gram23_rightRows.map Grid.ofRows
private theorem box27516_4_gram23_right_eq : splitChild? row27516Orientation.signs box27516_4_gram23_run0 0 0 5 9 (-82127033136313) true = box27516_4_gram23_right := by decide +kernel

private def box27516_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram23_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_4_gram24_run0 : Option (Grid 12) := box27516_4_gram24_run0Rows.map Grid.ofRows
private theorem box27516_4_gram24_run0_eq : (box27516_4_gram23_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_4_gram24_run0 := by decide +kernel

private theorem box27516_4_gram24_run : box27516_4_gram23_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_4_gram24_run0 :=
  box27516_4_gram24_run0_eq

private def box27516_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram24_run0 0 0 1 9 (68201995047029) false).map Grid.toRows)
private def box27516_4_gram24_left : Option (Grid 12) := box27516_4_gram24_leftRows.map Grid.ofRows
private theorem box27516_4_gram24_left_eq : splitChild? row27516Orientation.signs box27516_4_gram24_run0 0 0 1 9 (68201995047029) false = box27516_4_gram24_left := by decide +kernel

private def box27516_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram24_run0 0 0 1 9 (68201995047029) true).map Grid.toRows)
private def box27516_4_gram24_right : Option (Grid 12) := box27516_4_gram24_rightRows.map Grid.ofRows
private theorem box27516_4_gram24_right_eq : splitChild? row27516Orientation.signs box27516_4_gram24_run0 0 0 1 9 (68201995047029) true = box27516_4_gram24_right := by decide +kernel

private def box27516_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram24_left.bind (run row27516Orientation.signs 16 0x70a8a095a98585938093a0837062769185915391a09180915091874190417190))).map Grid.toRows)
private def box27516_4_gram25_run0 : Option (Grid 12) := box27516_4_gram25_run0Rows.map Grid.ofRows
private theorem box27516_4_gram25_run0_eq : (box27516_4_gram24_left.bind (run row27516Orientation.signs 16 0x70a8a095a98585938093a0837062769185915391a09180915091874190417190)) = box27516_4_gram25_run0 := by decide +kernel

private theorem box27516_4_gram25_run : box27516_4_gram24_left.bind (run row27516Orientation.signs 16 0x70a8a095a98585938093a0837062769185915391a09180915091874190417190) = box27516_4_gram25_run0 :=
  box27516_4_gram25_run0_eq

def box27516_4_gram25 : Tree 12 := .close 16 0x70a8a095a98585938093a0837062769185915391a09180915091874190417190
private theorem box27516_4_gram25_checked : box27516_4_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram25_run (by decide +kernel)

private def box27516_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram24_right.bind (run row27516Orientation.signs 24 0x9570974075a870a8a095a98570627691859180915091874150317190609485938193a083706276918491539180919031))).map Grid.toRows)
private def box27516_4_gram26_run0 : Option (Grid 12) := box27516_4_gram26_run0Rows.map Grid.ofRows
private theorem box27516_4_gram26_run0_eq : (box27516_4_gram24_right.bind (run row27516Orientation.signs 24 0x9570974075a870a8a095a98570627691859180915091874150317190609485938193a083706276918491539180919031)) = box27516_4_gram26_run0 := by decide +kernel

private theorem box27516_4_gram26_run : box27516_4_gram24_right.bind (run row27516Orientation.signs 24 0x9570974075a870a8a095a98570627691859180915091874150317190609485938193a083706276918491539180919031) = box27516_4_gram26_run0 :=
  box27516_4_gram26_run0_eq

def box27516_4_gram26 : Tree 12 := .close 24 0x9570974075a870a8a095a98570627691859180915091874150317190609485938193a083706276918491539180919031
private theorem box27516_4_gram26_checked : box27516_4_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram26_run (by decide +kernel)

def box27516_4_gram24 : Tree 12 := .split 1 0x8593 1 9 (68201995047029) box27516_4_gram25 box27516_4_gram26
private theorem box27516_4_gram24_checked : box27516_4_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram24_run box27516_4_gram24_left_eq box27516_4_gram24_right_eq box27516_4_gram25_checked box27516_4_gram26_checked

private def box27516_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram23_right.bind (run row27516Orientation.signs 6 0x85a787a5759075a885935091))).map Grid.toRows)
private def box27516_4_gram27_run0 : Option (Grid 12) := box27516_4_gram27_run0Rows.map Grid.ofRows
private theorem box27516_4_gram27_run0_eq : (box27516_4_gram23_right.bind (run row27516Orientation.signs 6 0x85a787a5759075a885935091)) = box27516_4_gram27_run0 := by decide +kernel

private theorem box27516_4_gram27_run : box27516_4_gram23_right.bind (run row27516Orientation.signs 6 0x85a787a5759075a885935091) = box27516_4_gram27_run0 :=
  box27516_4_gram27_run0_eq

def box27516_4_gram27 : Tree 12 := .close 6 0x85a787a5759075a885935091
private theorem box27516_4_gram27_checked : box27516_4_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram27_run (by decide +kernel)

def box27516_4_gram23 : Tree 12 := .split 13 0x8193706276916094874196419031403171949184849381934391 5 9 (-82127033136313) box27516_4_gram24 box27516_4_gram27
private theorem box27516_4_gram23_checked : box27516_4_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram23_run box27516_4_gram23_left_eq box27516_4_gram23_right_eq box27516_4_gram24_checked box27516_4_gram27_checked

private def box27516_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram22_right.bind (run row27516Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box27516_4_gram28_run0 : Option (Grid 12) := box27516_4_gram28_run0Rows.map Grid.ofRows
private theorem box27516_4_gram28_run0_eq : (box27516_4_gram22_right.bind (run row27516Orientation.signs 2 0x40314391)) = box27516_4_gram28_run0 := by decide +kernel

private theorem box27516_4_gram28_run : box27516_4_gram22_right.bind (run row27516Orientation.signs 2 0x40314391) = box27516_4_gram28_run0 :=
  box27516_4_gram28_run0_eq

private def box27516_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram28_run0 0 0 5 9 (-82127033136313) false).map Grid.toRows)
private def box27516_4_gram28_left : Option (Grid 12) := box27516_4_gram28_leftRows.map Grid.ofRows
private theorem box27516_4_gram28_left_eq : splitChild? row27516Orientation.signs box27516_4_gram28_run0 0 0 5 9 (-82127033136313) false = box27516_4_gram28_left := by decide +kernel

private def box27516_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram28_run0 0 0 5 9 (-82127033136313) true).map Grid.toRows)
private def box27516_4_gram28_right : Option (Grid 12) := box27516_4_gram28_rightRows.map Grid.ofRows
private theorem box27516_4_gram28_right_eq : splitChild? row27516Orientation.signs box27516_4_gram28_run0 0 0 5 9 (-82127033136313) true = box27516_4_gram28_right := by decide +kernel

private theorem box27516_4_gram29_run : box27516_4_gram28_left.bind (run row27516Orientation.signs 0 0x0) = box27516_4_gram28_left :=
  run_from_zero row27516Orientation.signs 0 box27516_4_gram28_left

private def box27516_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram28_left 0 0 1 9 (107123436916453) false).map Grid.toRows)
private def box27516_4_gram29_left : Option (Grid 12) := box27516_4_gram29_leftRows.map Grid.ofRows
private theorem box27516_4_gram29_left_eq : splitChild? row27516Orientation.signs box27516_4_gram28_left 0 0 1 9 (107123436916453) false = box27516_4_gram29_left := by decide +kernel

private def box27516_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram28_left 0 0 1 9 (107123436916453) true).map Grid.toRows)
private def box27516_4_gram29_right : Option (Grid 12) := box27516_4_gram29_rightRows.map Grid.ofRows
private theorem box27516_4_gram29_right_eq : splitChild? row27516Orientation.signs box27516_4_gram28_left 0 0 1 9 (107123436916453) true = box27516_4_gram29_right := by decide +kernel

private def box27516_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram29_left.bind (run row27516Orientation.signs 22 0x7062769187417190706276916094849180914031719065b971948193a0837062769143918091609196419031))).map Grid.toRows)
private def box27516_4_gram30_run0 : Option (Grid 12) := box27516_4_gram30_run0Rows.map Grid.ofRows
private theorem box27516_4_gram30_run0_eq : (box27516_4_gram29_left.bind (run row27516Orientation.signs 22 0x7062769187417190706276916094849180914031719065b971948193a0837062769143918091609196419031)) = box27516_4_gram30_run0 := by decide +kernel

private theorem box27516_4_gram30_run : box27516_4_gram29_left.bind (run row27516Orientation.signs 22 0x7062769187417190706276916094849180914031719065b971948193a0837062769143918091609196419031) = box27516_4_gram30_run0 :=
  box27516_4_gram30_run0_eq

private def box27516_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram30_run0 0 0 5 9 (-92830715337713) false).map Grid.toRows)
private def box27516_4_gram30_left : Option (Grid 12) := box27516_4_gram30_leftRows.map Grid.ofRows
private theorem box27516_4_gram30_left_eq : splitChild? row27516Orientation.signs box27516_4_gram30_run0 0 0 5 9 (-92830715337713) false = box27516_4_gram30_left := by decide +kernel

private def box27516_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram30_run0 0 0 5 9 (-92830715337713) true).map Grid.toRows)
private def box27516_4_gram30_right : Option (Grid 12) := box27516_4_gram30_rightRows.map Grid.ofRows
private theorem box27516_4_gram30_right_eq : splitChild? row27516Orientation.signs box27516_4_gram30_run0 0 0 5 9 (-92830715337713) true = box27516_4_gram30_right := by decide +kernel

private def box27516_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram30_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_4_gram31_run0 : Option (Grid 12) := box27516_4_gram31_run0Rows.map Grid.ofRows
private theorem box27516_4_gram31_run0_eq : (box27516_4_gram30_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_4_gram31_run0 := by decide +kernel

private theorem box27516_4_gram31_run : box27516_4_gram30_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_4_gram31_run0 :=
  box27516_4_gram31_run0_eq

private def box27516_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram31_run0 0 0 1 9 (97272274340781) false).map Grid.toRows)
private def box27516_4_gram31_left : Option (Grid 12) := box27516_4_gram31_leftRows.map Grid.ofRows
private theorem box27516_4_gram31_left_eq : splitChild? row27516Orientation.signs box27516_4_gram31_run0 0 0 1 9 (97272274340781) false = box27516_4_gram31_left := by decide +kernel

private def box27516_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram31_run0 0 0 1 9 (97272274340781) true).map Grid.toRows)
private def box27516_4_gram31_right : Option (Grid 12) := box27516_4_gram31_rightRows.map Grid.ofRows
private theorem box27516_4_gram31_right_eq : splitChild? row27516Orientation.signs box27516_4_gram31_run0 0 0 1 9 (97272274340781) true = box27516_4_gram31_right := by decide +kernel

private def box27516_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram31_left.bind (run row27516Orientation.signs 31 0xa08787a5a0957095a98570628591809150917590a9709740874075a85098a095a98560948593849381937062769153914391809150918741964190317190))).map Grid.toRows)
private def box27516_4_gram32_run0 : Option (Grid 12) := box27516_4_gram32_run0Rows.map Grid.ofRows
private theorem box27516_4_gram32_run0_eq : (box27516_4_gram31_left.bind (run row27516Orientation.signs 31 0xa08787a5a0957095a98570628591809150917590a9709740874075a85098a095a98560948593849381937062769153914391809150918741964190317190)) = box27516_4_gram32_run0 := by decide +kernel

private theorem box27516_4_gram32_run : box27516_4_gram31_left.bind (run row27516Orientation.signs 31 0xa08787a5a0957095a98570628591809150917590a9709740874075a85098a095a98560948593849381937062769153914391809150918741964190317190) = box27516_4_gram32_run0 :=
  box27516_4_gram32_run0_eq

def box27516_4_gram32 : Tree 12 := .close 31 0xa08787a5a0957095a98570628591809150917590a9709740874075a85098a095a98560948593849381937062769153914391809150918741964190317190
private theorem box27516_4_gram32_checked : box27516_4_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram32_run (by decide +kernel)

private def box27516_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram31_right.bind (run row27516Orientation.signs 32 0x7064765465b3637270627651602175907190218054708270974082306120321075a873a885a7609465b36372706276918741964173417590719021808270974082306120321075a86094706276918591849180918741543140317190218082702160974063946094849381937062769154914391809140918741964190317190))).map Grid.toRows)
private def box27516_4_gram33_run0 : Option (Grid 12) := box27516_4_gram33_run0Rows.map Grid.ofRows
private theorem box27516_4_gram33_run0_eq : (box27516_4_gram31_right.bind (run row27516Orientation.signs 32 0x7064765465b3637270627651602175907190218054708270974082306120321075a873a885a7609465b36372706276918741964173417590719021808270974082306120321075a86094706276918591849180918741543140317190218082702160974063946094849381937062769154914391809140918741964190317190)) = box27516_4_gram33_run0 := by decide +kernel

private def box27516_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram33_run0.bind (run row27516Orientation.signs 32 0x7064765465b3637270627651602175907190218054708270974082306120321075a873a885a7609465b363727062769187419641734175907190218082709740))).map Grid.toRows)
private def box27516_4_gram33_run32 : Option (Grid 12) := box27516_4_gram33_run32Rows.map Grid.ofRows
private theorem box27516_4_gram33_run32_eq : (box27516_4_gram33_run0.bind (run row27516Orientation.signs 32 0x7064765465b3637270627651602175907190218054708270974082306120321075a873a885a7609465b363727062769187419641734175907190218082709740)) = box27516_4_gram33_run32 := by decide +kernel

private theorem box27516_4_gram33_run : box27516_4_gram31_right.bind (run row27516Orientation.signs 64 0x7064765465b3637270627651602175907190218054708270974082306120321075a873a885a7609465b36372706276918741964173417590719021808270974082306120321075a86094706276918591849180918741543140317190218082702160974063946094849381937062769154914391809140918741964190317190) = box27516_4_gram33_run32 :=
  run_from_eq row27516Orientation.signs 32 32 0x7064765465b3637270627651602175907190218054708270974082306120321075a873a885a7609465b36372706276918741964173417590719021808270974082306120321075a86094706276918591849180918741543140317190218082702160974063946094849381937062769154914391809140918741964190317190 box27516_4_gram33_run0_eq (box27516_4_gram33_run32_eq)

def box27516_4_gram33 : Tree 12 := .close 64 0x7064765465b3637270627651602175907190218054708270974082306120321075a873a885a7609465b36372706276918741964173417590719021808270974082306120321075a86094706276918591849180918741543140317190218082702160974063946094849381937062769154914391809140918741964190317190
private theorem box27516_4_gram33_checked : box27516_4_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram33_run (by decide +kernel)

def box27516_4_gram31 : Tree 12 := .split 1 0x8593 1 9 (97272274340781) box27516_4_gram32 box27516_4_gram33
private theorem box27516_4_gram31_checked : box27516_4_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram31_run box27516_4_gram31_left_eq box27516_4_gram31_right_eq box27516_4_gram32_checked box27516_4_gram33_checked

private def box27516_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram30_right.bind (run row27516Orientation.signs 18 0x918797a587a5715454918741759054907190a98075a8a095a98585915091503185935391))).map Grid.toRows)
private def box27516_4_gram34_run0 : Option (Grid 12) := box27516_4_gram34_run0Rows.map Grid.ofRows
private theorem box27516_4_gram34_run0_eq : (box27516_4_gram30_right.bind (run row27516Orientation.signs 18 0x918797a587a5715454918741759054907190a98075a8a095a98585915091503185935391)) = box27516_4_gram34_run0 := by decide +kernel

private theorem box27516_4_gram34_run : box27516_4_gram30_right.bind (run row27516Orientation.signs 18 0x918797a587a5715454918741759054907190a98075a8a095a98585915091503185935391) = box27516_4_gram34_run0 :=
  box27516_4_gram34_run0_eq

def box27516_4_gram34 : Tree 12 := .close 18 0x918797a587a5715454918741759054907190a98075a8a095a98585915091503185935391
private theorem box27516_4_gram34_checked : box27516_4_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram34_run (by decide +kernel)

def box27516_4_gram30 : Tree 12 := .split 22 0x7062769187417190706276916094849180914031719065b971948193a0837062769143918091609196419031 5 9 (-92830715337713) box27516_4_gram31 box27516_4_gram34
private theorem box27516_4_gram30_checked : box27516_4_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram30_run box27516_4_gram30_left_eq box27516_4_gram30_right_eq box27516_4_gram31_checked box27516_4_gram34_checked

private def box27516_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram29_right.bind (run row27516Orientation.signs 10 0x706276406120609440318493819396b143919031))).map Grid.toRows)
private def box27516_4_gram35_run0 : Option (Grid 12) := box27516_4_gram35_run0Rows.map Grid.ofRows
private theorem box27516_4_gram35_run0_eq : (box27516_4_gram29_right.bind (run row27516Orientation.signs 10 0x706276406120609440318493819396b143919031)) = box27516_4_gram35_run0 := by decide +kernel

private theorem box27516_4_gram35_run : box27516_4_gram29_right.bind (run row27516Orientation.signs 10 0x706276406120609440318493819396b143919031) = box27516_4_gram35_run0 :=
  box27516_4_gram35_run0_eq

private def box27516_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram35_run0 0 0 5 9 (-92830715337713) false).map Grid.toRows)
private def box27516_4_gram35_left : Option (Grid 12) := box27516_4_gram35_leftRows.map Grid.ofRows
private theorem box27516_4_gram35_left_eq : splitChild? row27516Orientation.signs box27516_4_gram35_run0 0 0 5 9 (-92830715337713) false = box27516_4_gram35_left := by decide +kernel

private def box27516_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram35_run0 0 0 5 9 (-92830715337713) true).map Grid.toRows)
private def box27516_4_gram35_right : Option (Grid 12) := box27516_4_gram35_rightRows.map Grid.ofRows
private theorem box27516_4_gram35_right_eq : splitChild? row27516Orientation.signs box27516_4_gram35_run0 0 0 5 9 (-92830715337713) true = box27516_4_gram35_right := by decide +kernel

private def box27516_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram35_left.bind (run row27516Orientation.signs 30 0x61206094967276429231423121909740321092b670627642b261219092b642b6b210b095b094b481b261216092303210b895b1958593509160212160))).map Grid.toRows)
private def box27516_4_gram36_run0 : Option (Grid 12) := box27516_4_gram36_run0Rows.map Grid.ofRows
private theorem box27516_4_gram36_run0_eq : (box27516_4_gram35_left.bind (run row27516Orientation.signs 30 0x61206094967276429231423121909740321092b670627642b261219092b642b6b210b095b094b481b261216092303210b895b1958593509160212160)) = box27516_4_gram36_run0 := by decide +kernel

private theorem box27516_4_gram36_run : box27516_4_gram35_left.bind (run row27516Orientation.signs 30 0x61206094967276429231423121909740321092b670627642b261219092b642b6b210b095b094b481b261216092303210b895b1958593509160212160) = box27516_4_gram36_run0 :=
  box27516_4_gram36_run0_eq

def box27516_4_gram36 : Tree 12 := .close 30 0x61206094967276429231423121909740321092b670627642b261219092b642b6b210b095b094b481b261216092303210b895b1958593509160212160
private theorem box27516_4_gram36_checked : box27516_4_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram36_run (by decide +kernel)

private def box27516_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram35_right.bind (run row27516Orientation.signs 3 0x321085932160))).map Grid.toRows)
private def box27516_4_gram37_run0 : Option (Grid 12) := box27516_4_gram37_run0Rows.map Grid.ofRows
private theorem box27516_4_gram37_run0_eq : (box27516_4_gram35_right.bind (run row27516Orientation.signs 3 0x321085932160)) = box27516_4_gram37_run0 := by decide +kernel

private theorem box27516_4_gram37_run : box27516_4_gram35_right.bind (run row27516Orientation.signs 3 0x321085932160) = box27516_4_gram37_run0 :=
  box27516_4_gram37_run0_eq

private def box27516_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram37_run0 0 0 1 9 (116974599492125) false).map Grid.toRows)
private def box27516_4_gram37_left : Option (Grid 12) := box27516_4_gram37_leftRows.map Grid.ofRows
private theorem box27516_4_gram37_left_eq : splitChild? row27516Orientation.signs box27516_4_gram37_run0 0 0 1 9 (116974599492125) false = box27516_4_gram37_left := by decide +kernel

private def box27516_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram37_run0 0 0 1 9 (116974599492125) true).map Grid.toRows)
private def box27516_4_gram37_right : Option (Grid 12) := box27516_4_gram37_rightRows.map Grid.ofRows
private theorem box27516_4_gram37_right_eq : splitChild? row27516Orientation.signs box27516_4_gram37_run0 0 0 1 9 (116974599492125) true = box27516_4_gram37_right := by decide +kernel

private def box27516_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram37_left.bind (run row27516Orientation.signs 23 0x87a5874175907190974075a885a770627691874175907190974075a8609484938193706276914391874190317190))).map Grid.toRows)
private def box27516_4_gram38_run0 : Option (Grid 12) := box27516_4_gram38_run0Rows.map Grid.ofRows
private theorem box27516_4_gram38_run0_eq : (box27516_4_gram37_left.bind (run row27516Orientation.signs 23 0x87a5874175907190974075a885a770627691874175907190974075a8609484938193706276914391874190317190)) = box27516_4_gram38_run0 := by decide +kernel

private theorem box27516_4_gram38_run : box27516_4_gram37_left.bind (run row27516Orientation.signs 23 0x87a5874175907190974075a885a770627691874175907190974075a8609484938193706276914391874190317190) = box27516_4_gram38_run0 :=
  box27516_4_gram38_run0_eq

def box27516_4_gram38 : Tree 12 := .close 23 0x87a5874175907190974075a885a770627691874175907190974075a8609484938193706276914391874190317190
private theorem box27516_4_gram38_checked : box27516_4_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram38_run (by decide +kernel)

private def box27516_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram37_right.bind (run row27516Orientation.signs 28 0x321032b621b6b395639432b1b26196415341218082708740823061206310b210b195b095b0946094b45396b1849154914391809150919031))).map Grid.toRows)
private def box27516_4_gram39_run0 : Option (Grid 12) := box27516_4_gram39_run0Rows.map Grid.ofRows
private theorem box27516_4_gram39_run0_eq : (box27516_4_gram37_right.bind (run row27516Orientation.signs 28 0x321032b621b6b395639432b1b26196415341218082708740823061206310b210b195b095b0946094b45396b1849154914391809150919031)) = box27516_4_gram39_run0 := by decide +kernel

private theorem box27516_4_gram39_run : box27516_4_gram37_right.bind (run row27516Orientation.signs 28 0x321032b621b6b395639432b1b26196415341218082708740823061206310b210b195b095b0946094b45396b1849154914391809150919031) = box27516_4_gram39_run0 :=
  box27516_4_gram39_run0_eq

def box27516_4_gram39 : Tree 12 := .close 28 0x321032b621b6b395639432b1b26196415341218082708740823061206310b210b195b095b0946094b45396b1849154914391809150919031
private theorem box27516_4_gram39_checked : box27516_4_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram39_run (by decide +kernel)

def box27516_4_gram37 : Tree 12 := .split 3 0x321085932160 1 9 (116974599492125) box27516_4_gram38 box27516_4_gram39
private theorem box27516_4_gram37_checked : box27516_4_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram37_run box27516_4_gram37_left_eq box27516_4_gram37_right_eq box27516_4_gram38_checked box27516_4_gram39_checked

def box27516_4_gram35 : Tree 12 := .split 10 0x706276406120609440318493819396b143919031 5 9 (-92830715337713) box27516_4_gram36 box27516_4_gram37
private theorem box27516_4_gram35_checked : box27516_4_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram35_run box27516_4_gram35_left_eq box27516_4_gram35_right_eq box27516_4_gram36_checked box27516_4_gram37_checked

def box27516_4_gram29 : Tree 12 := .split 0 0x0 1 9 (107123436916453) box27516_4_gram30 box27516_4_gram35
private theorem box27516_4_gram29_checked : box27516_4_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram29_run box27516_4_gram29_left_eq box27516_4_gram29_right_eq box27516_4_gram30_checked box27516_4_gram35_checked

private def box27516_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram28_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_4_gram40_run0 : Option (Grid 12) := box27516_4_gram40_run0Rows.map Grid.ofRows
private theorem box27516_4_gram40_run0_eq : (box27516_4_gram28_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_4_gram40_run0 := by decide +kernel

private theorem box27516_4_gram40_run : box27516_4_gram28_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_4_gram40_run0 :=
  box27516_4_gram40_run0_eq

private def box27516_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram40_run0 0 0 1 9 (107123436916453) false).map Grid.toRows)
private def box27516_4_gram40_left : Option (Grid 12) := box27516_4_gram40_leftRows.map Grid.ofRows
private theorem box27516_4_gram40_left_eq : splitChild? row27516Orientation.signs box27516_4_gram40_run0 0 0 1 9 (107123436916453) false = box27516_4_gram40_left := by decide +kernel

private def box27516_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram40_run0 0 0 1 9 (107123436916453) true).map Grid.toRows)
private def box27516_4_gram40_right : Option (Grid 12) := box27516_4_gram40_rightRows.map Grid.ofRows
private theorem box27516_4_gram40_right_eq : splitChild? row27516Orientation.signs box27516_4_gram40_run0 0 0 1 9 (107123436916453) true = box27516_4_gram40_right := by decide +kernel

private def box27516_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram40_left.bind (run row27516Orientation.signs 23 0x759075a885a787a58593706276918741854175905490719071946094819370627691549153916091509196419031))).map Grid.toRows)
private def box27516_4_gram41_run0 : Option (Grid 12) := box27516_4_gram41_run0Rows.map Grid.ofRows
private theorem box27516_4_gram41_run0_eq : (box27516_4_gram40_left.bind (run row27516Orientation.signs 23 0x759075a885a787a58593706276918741854175905490719071946094819370627691549153916091509196419031)) = box27516_4_gram41_run0 := by decide +kernel

private theorem box27516_4_gram41_run : box27516_4_gram40_left.bind (run row27516Orientation.signs 23 0x759075a885a787a58593706276918741854175905490719071946094819370627691549153916091509196419031) = box27516_4_gram41_run0 :=
  box27516_4_gram41_run0_eq

def box27516_4_gram41 : Tree 12 := .close 23 0x759075a885a787a58593706276918741854175905490719071946094819370627691549153916091509196419031
private theorem box27516_4_gram41_checked : box27516_4_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram41_run (by decide +kernel)

private def box27516_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram40_right.bind (run row27516Orientation.signs 15 0x879070627640609480918741403165b984938193a08396b1439180919031))).map Grid.toRows)
private def box27516_4_gram42_run0 : Option (Grid 12) := box27516_4_gram42_run0Rows.map Grid.ofRows
private theorem box27516_4_gram42_run0_eq : (box27516_4_gram40_right.bind (run row27516Orientation.signs 15 0x879070627640609480918741403165b984938193a08396b1439180919031)) = box27516_4_gram42_run0 := by decide +kernel

private theorem box27516_4_gram42_run : box27516_4_gram40_right.bind (run row27516Orientation.signs 15 0x879070627640609480918741403165b984938193a08396b1439180919031) = box27516_4_gram42_run0 :=
  box27516_4_gram42_run0_eq

private def box27516_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram42_run0 0 0 5 9 (-71423350934913) false).map Grid.toRows)
private def box27516_4_gram42_left : Option (Grid 12) := box27516_4_gram42_leftRows.map Grid.ofRows
private theorem box27516_4_gram42_left_eq : splitChild? row27516Orientation.signs box27516_4_gram42_run0 0 0 5 9 (-71423350934913) false = box27516_4_gram42_left := by decide +kernel

private def box27516_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram42_run0 0 0 5 9 (-71423350934913) true).map Grid.toRows)
private def box27516_4_gram42_right : Option (Grid 12) := box27516_4_gram42_rightRows.map Grid.ofRows
private theorem box27516_4_gram42_right_eq : splitChild? row27516Orientation.signs box27516_4_gram42_run0 0 0 5 9 (-71423350934913) true = box27516_4_gram42_right := by decide +kernel

private def box27516_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram42_left.bind (run row27516Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box27516_4_gram43_run0 : Option (Grid 12) := box27516_4_gram43_run0Rows.map Grid.ofRows
private theorem box27516_4_gram43_run0_eq : (box27516_4_gram42_left.bind (run row27516Orientation.signs 2 0x32102160)) = box27516_4_gram43_run0 := by decide +kernel

private theorem box27516_4_gram43_run : box27516_4_gram42_left.bind (run row27516Orientation.signs 2 0x32102160) = box27516_4_gram43_run0 :=
  box27516_4_gram43_run0_eq

private def box27516_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram43_run0 0 0 1 9 (116974599492125) false).map Grid.toRows)
private def box27516_4_gram43_left : Option (Grid 12) := box27516_4_gram43_leftRows.map Grid.ofRows
private theorem box27516_4_gram43_left_eq : splitChild? row27516Orientation.signs box27516_4_gram43_run0 0 0 1 9 (116974599492125) false = box27516_4_gram43_left := by decide +kernel

private def box27516_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram43_run0 0 0 1 9 (116974599492125) true).map Grid.toRows)
private def box27516_4_gram43_right : Option (Grid 12) := box27516_4_gram43_rightRows.map Grid.ofRows
private theorem box27516_4_gram43_right_eq : splitChild? row27516Orientation.signs box27516_4_gram43_run0 0 0 1 9 (116974599492125) true = box27516_4_gram43_right := by decide +kernel

private def box27516_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram43_left.bind (run row27516Orientation.signs 13 0x70a880a7a095a985859370627691859153918091509190317190))).map Grid.toRows)
private def box27516_4_gram44_run0 : Option (Grid 12) := box27516_4_gram44_run0Rows.map Grid.ofRows
private theorem box27516_4_gram44_run0_eq : (box27516_4_gram43_left.bind (run row27516Orientation.signs 13 0x70a880a7a095a985859370627691859153918091509190317190)) = box27516_4_gram44_run0 := by decide +kernel

private theorem box27516_4_gram44_run : box27516_4_gram43_left.bind (run row27516Orientation.signs 13 0x70a880a7a095a985859370627691859153918091509190317190) = box27516_4_gram44_run0 :=
  box27516_4_gram44_run0_eq

def box27516_4_gram44 : Tree 12 := .close 13 0x70a880a7a095a985859370627691859153918091509190317190
private theorem box27516_4_gram44_checked : box27516_4_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram44_run (by decide +kernel)

private def box27516_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram43_right.bind (run row27516Orientation.signs 32 0x927552b3b26192615261326196319231759021809740823063206120321075a892b6609465b38593706282b132b18091b261874196418541534154314031602121808270874076409230823061206310b1956394609484938193706296b1769154914391809190317190))).map Grid.toRows)
private def box27516_4_gram45_run0 : Option (Grid 12) := box27516_4_gram45_run0Rows.map Grid.ofRows
private theorem box27516_4_gram45_run0_eq : (box27516_4_gram43_right.bind (run row27516Orientation.signs 32 0x927552b3b26192615261326196319231759021809740823063206120321075a892b6609465b38593706282b132b18091b261874196418541534154314031602121808270874076409230823061206310b1956394609484938193706296b1769154914391809190317190)) = box27516_4_gram45_run0 := by decide +kernel

private def box27516_4_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram45_run0.bind (run row27516Orientation.signs 21 0x927552b3b26192615261326196319231759021809740823063206120321075a892b6609465b385937062))).map Grid.toRows)
private def box27516_4_gram45_run32 : Option (Grid 12) := box27516_4_gram45_run32Rows.map Grid.ofRows
private theorem box27516_4_gram45_run32_eq : (box27516_4_gram45_run0.bind (run row27516Orientation.signs 21 0x927552b3b26192615261326196319231759021809740823063206120321075a892b6609465b385937062)) = box27516_4_gram45_run32 := by decide +kernel

private theorem box27516_4_gram45_run : box27516_4_gram43_right.bind (run row27516Orientation.signs 53 0x927552b3b26192615261326196319231759021809740823063206120321075a892b6609465b38593706282b132b18091b261874196418541534154314031602121808270874076409230823061206310b1956394609484938193706296b1769154914391809190317190) = box27516_4_gram45_run32 :=
  run_from_eq row27516Orientation.signs 32 21 0x927552b3b26192615261326196319231759021809740823063206120321075a892b6609465b38593706282b132b18091b261874196418541534154314031602121808270874076409230823061206310b1956394609484938193706296b1769154914391809190317190 box27516_4_gram45_run0_eq (box27516_4_gram45_run32_eq)

def box27516_4_gram45 : Tree 12 := .close 53 0x927552b3b26192615261326196319231759021809740823063206120321075a892b6609465b38593706282b132b18091b261874196418541534154314031602121808270874076409230823061206310b1956394609484938193706296b1769154914391809190317190
private theorem box27516_4_gram45_checked : box27516_4_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram45_run (by decide +kernel)

def box27516_4_gram43 : Tree 12 := .split 2 0x32102160 1 9 (116974599492125) box27516_4_gram44 box27516_4_gram45
private theorem box27516_4_gram43_checked : box27516_4_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram43_run box27516_4_gram43_left_eq box27516_4_gram43_right_eq box27516_4_gram44_checked box27516_4_gram45_checked

private def box27516_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram42_right.bind (run row27516Orientation.signs 22 0x80a7a097908797a587a5a0957095a9757062854175905490a980764075a870a8a095a9858593859153915091))).map Grid.toRows)
private def box27516_4_gram46_run0 : Option (Grid 12) := box27516_4_gram46_run0Rows.map Grid.ofRows
private theorem box27516_4_gram46_run0_eq : (box27516_4_gram42_right.bind (run row27516Orientation.signs 22 0x80a7a097908797a587a5a0957095a9757062854175905490a980764075a870a8a095a9858593859153915091)) = box27516_4_gram46_run0 := by decide +kernel

private theorem box27516_4_gram46_run : box27516_4_gram42_right.bind (run row27516Orientation.signs 22 0x80a7a097908797a587a5a0957095a9757062854175905490a980764075a870a8a095a9858593859153915091) = box27516_4_gram46_run0 :=
  box27516_4_gram46_run0_eq

def box27516_4_gram46 : Tree 12 := .close 22 0x80a7a097908797a587a5a0957095a9757062854175905490a980764075a870a8a095a9858593859153915091
private theorem box27516_4_gram46_checked : box27516_4_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram46_run (by decide +kernel)

def box27516_4_gram42 : Tree 12 := .split 15 0x879070627640609480918741403165b984938193a08396b1439180919031 5 9 (-71423350934913) box27516_4_gram43 box27516_4_gram46
private theorem box27516_4_gram42_checked : box27516_4_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram42_run box27516_4_gram42_left_eq box27516_4_gram42_right_eq box27516_4_gram43_checked box27516_4_gram46_checked

def box27516_4_gram40 : Tree 12 := .split 1 0x8593 1 9 (107123436916453) box27516_4_gram41 box27516_4_gram42
private theorem box27516_4_gram40_checked : box27516_4_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram40_run box27516_4_gram40_left_eq box27516_4_gram40_right_eq box27516_4_gram41_checked box27516_4_gram42_checked

def box27516_4_gram28 : Tree 12 := .split 2 0x40314391 5 9 (-82127033136313) box27516_4_gram29 box27516_4_gram40
private theorem box27516_4_gram28_checked : box27516_4_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram28_run box27516_4_gram28_left_eq box27516_4_gram28_right_eq box27516_4_gram29_checked box27516_4_gram40_checked

def box27516_4_gram22 : Tree 12 := .split 0 0x0 1 9 (87421111765109) box27516_4_gram23 box27516_4_gram28
private theorem box27516_4_gram22_checked : box27516_4_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram22_run box27516_4_gram22_left_eq box27516_4_gram22_right_eq box27516_4_gram23_checked box27516_4_gram28_checked

private theorem box27516_4_gram47_run : box27516_4_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_4_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_4_gram21_right

private def box27516_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram21_right 0 0 1 9 (87421111765109) false).map Grid.toRows)
private def box27516_4_gram47_left : Option (Grid 12) := box27516_4_gram47_leftRows.map Grid.ofRows
private theorem box27516_4_gram47_left_eq : splitChild? row27516Orientation.signs box27516_4_gram21_right 0 0 1 9 (87421111765109) false = box27516_4_gram47_left := by decide +kernel

private def box27516_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram21_right 0 0 1 9 (87421111765109) true).map Grid.toRows)
private def box27516_4_gram47_right : Option (Grid 12) := box27516_4_gram47_rightRows.map Grid.ofRows
private theorem box27516_4_gram47_right_eq : splitChild? row27516Orientation.signs box27516_4_gram21_right 0 0 1 9 (87421111765109) true = box27516_4_gram47_right := by decide +kernel

private def box27516_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram47_left.bind (run row27516Orientation.signs 15 0x60b5b0959065b05365915061965160516510609465915091409196419031))).map Grid.toRows)
private def box27516_4_gram48_run0 : Option (Grid 12) := box27516_4_gram48_run0Rows.map Grid.ofRows
private theorem box27516_4_gram48_run0_eq : (box27516_4_gram47_left.bind (run row27516Orientation.signs 15 0x60b5b0959065b05365915061965160516510609465915091409196419031)) = box27516_4_gram48_run0 := by decide +kernel

private theorem box27516_4_gram48_run : box27516_4_gram47_left.bind (run row27516Orientation.signs 15 0x60b5b0959065b05365915061965160516510609465915091409196419031) = box27516_4_gram48_run0 :=
  box27516_4_gram48_run0_eq

def box27516_4_gram48 : Tree 12 := .close 15 0x60b5b0959065b05365915061965160516510609465915091409196419031
private theorem box27516_4_gram48_checked : box27516_4_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram48_run (by decide +kernel)

private def box27516_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram47_right.bind (run row27516Orientation.signs 4 0x4031819343919031))).map Grid.toRows)
private def box27516_4_gram49_run0 : Option (Grid 12) := box27516_4_gram49_run0Rows.map Grid.ofRows
private theorem box27516_4_gram49_run0_eq : (box27516_4_gram47_right.bind (run row27516Orientation.signs 4 0x4031819343919031)) = box27516_4_gram49_run0 := by decide +kernel

private theorem box27516_4_gram49_run : box27516_4_gram47_right.bind (run row27516Orientation.signs 4 0x4031819343919031) = box27516_4_gram49_run0 :=
  box27516_4_gram49_run0_eq

private def box27516_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram49_run0 0 0 5 9 (-39312304330711) false).map Grid.toRows)
private def box27516_4_gram49_left : Option (Grid 12) := box27516_4_gram49_leftRows.map Grid.ofRows
private theorem box27516_4_gram49_left_eq : splitChild? row27516Orientation.signs box27516_4_gram49_run0 0 0 5 9 (-39312304330711) false = box27516_4_gram49_left := by decide +kernel

private def box27516_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram49_run0 0 0 5 9 (-39312304330711) true).map Grid.toRows)
private def box27516_4_gram49_right : Option (Grid 12) := box27516_4_gram49_rightRows.map Grid.ofRows
private theorem box27516_4_gram49_right_eq : splitChild? row27516Orientation.signs box27516_4_gram49_run0 0 0 5 9 (-39312304330711) true = box27516_4_gram49_right := by decide +kernel

private theorem box27516_4_gram50_run : box27516_4_gram49_left.bind (run row27516Orientation.signs 0 0x0) = box27516_4_gram49_left :=
  run_from_zero row27516Orientation.signs 0 box27516_4_gram49_left

private def box27516_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram49_left 0 0 1 9 (107123436916453) false).map Grid.toRows)
private def box27516_4_gram50_left : Option (Grid 12) := box27516_4_gram50_leftRows.map Grid.ofRows
private theorem box27516_4_gram50_left_eq : splitChild? row27516Orientation.signs box27516_4_gram49_left 0 0 1 9 (107123436916453) false = box27516_4_gram50_left := by decide +kernel

private def box27516_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram49_left 0 0 1 9 (107123436916453) true).map Grid.toRows)
private def box27516_4_gram50_right : Option (Grid 12) := box27516_4_gram50_rightRows.map Grid.ofRows
private theorem box27516_4_gram50_right_eq : splitChild? row27516Orientation.signs box27516_4_gram49_left 0 0 1 9 (107123436916453) true = box27516_4_gram50_right := by decide +kernel

private def box27516_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram50_left.bind (run row27516Orientation.signs 30 0x918797a587a5a975a9818741854175905490a1907190a980a0957095a9857194859384938193a0837062769154915391439180916091509196419031))).map Grid.toRows)
private def box27516_4_gram51_run0 : Option (Grid 12) := box27516_4_gram51_run0Rows.map Grid.ofRows
private theorem box27516_4_gram51_run0_eq : (box27516_4_gram50_left.bind (run row27516Orientation.signs 30 0x918797a587a5a975a9818741854175905490a1907190a980a0957095a9857194859384938193a0837062769154915391439180916091509196419031)) = box27516_4_gram51_run0 := by decide +kernel

private theorem box27516_4_gram51_run : box27516_4_gram50_left.bind (run row27516Orientation.signs 30 0x918797a587a5a975a9818741854175905490a1907190a980a0957095a9857194859384938193a0837062769154915391439180916091509196419031) = box27516_4_gram51_run0 :=
  box27516_4_gram51_run0_eq

def box27516_4_gram51 : Tree 12 := .close 30 0x918797a587a5a975a9818741854175905490a1907190a980a0957095a9857194859384938193a0837062769154915391439180916091509196419031
private theorem box27516_4_gram51_checked : box27516_4_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram51_run (by decide +kernel)

private def box27516_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram50_right.bind (run row27516Orientation.signs 31 0x5074706254617640612075a870a887a5a095a98560949654859354918091605187418541754153414031549084938193a083549143918091509140919031))).map Grid.toRows)
private def box27516_4_gram52_run0 : Option (Grid 12) := box27516_4_gram52_run0Rows.map Grid.ofRows
private theorem box27516_4_gram52_run0_eq : (box27516_4_gram50_right.bind (run row27516Orientation.signs 31 0x5074706254617640612075a870a887a5a095a98560949654859354918091605187418541754153414031549084938193a083549143918091509140919031)) = box27516_4_gram52_run0 := by decide +kernel

private theorem box27516_4_gram52_run : box27516_4_gram50_right.bind (run row27516Orientation.signs 31 0x5074706254617640612075a870a887a5a095a98560949654859354918091605187418541754153414031549084938193a083549143918091509140919031) = box27516_4_gram52_run0 :=
  box27516_4_gram52_run0_eq

def box27516_4_gram52 : Tree 12 := .close 31 0x5074706254617640612075a870a887a5a095a98560949654859354918091605187418541754153414031549084938193a083549143918091509140919031
private theorem box27516_4_gram52_checked : box27516_4_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram52_run (by decide +kernel)

def box27516_4_gram50 : Tree 12 := .split 0 0x0 1 9 (107123436916453) box27516_4_gram51 box27516_4_gram52
private theorem box27516_4_gram50_checked : box27516_4_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram50_run box27516_4_gram50_left_eq box27516_4_gram50_right_eq box27516_4_gram51_checked box27516_4_gram52_checked

private def box27516_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram49_right.bind (run row27516Orientation.signs 10 0x9460965065106094965460515031549053b95091))).map Grid.toRows)
private def box27516_4_gram53_run0 : Option (Grid 12) := box27516_4_gram53_run0Rows.map Grid.ofRows
private theorem box27516_4_gram53_run0_eq : (box27516_4_gram49_right.bind (run row27516Orientation.signs 10 0x9460965065106094965460515031549053b95091)) = box27516_4_gram53_run0 := by decide +kernel

private theorem box27516_4_gram53_run : box27516_4_gram49_right.bind (run row27516Orientation.signs 10 0x9460965065106094965460515031549053b95091) = box27516_4_gram53_run0 :=
  box27516_4_gram53_run0_eq

def box27516_4_gram53 : Tree 12 := .close 10 0x9460965065106094965460515031549053b95091
private theorem box27516_4_gram53_checked : box27516_4_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram53_run (by decide +kernel)

def box27516_4_gram49 : Tree 12 := .split 4 0x4031819343919031 5 9 (-39312304330711) box27516_4_gram50 box27516_4_gram53
private theorem box27516_4_gram49_checked : box27516_4_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram47_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram49_run box27516_4_gram49_left_eq box27516_4_gram49_right_eq box27516_4_gram50_checked box27516_4_gram53_checked

def box27516_4_gram47 : Tree 12 := .split 0 0x0 1 9 (87421111765109) box27516_4_gram48 box27516_4_gram49
private theorem box27516_4_gram47_checked : box27516_4_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram47_run box27516_4_gram47_left_eq box27516_4_gram47_right_eq box27516_4_gram48_checked box27516_4_gram49_checked

def box27516_4_gram21 : Tree 12 := .split 1 0x7194 5 9 (-60719668733512) box27516_4_gram22 box27516_4_gram47
theorem box27516_4_gram21_checked : box27516_4_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram21_run box27516_4_gram21_left_eq box27516_4_gram21_right_eq box27516_4_gram22_checked box27516_4_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
