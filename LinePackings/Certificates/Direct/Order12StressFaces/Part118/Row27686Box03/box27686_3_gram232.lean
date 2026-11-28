module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram231_left.bind (run row27686Orientation.signs 7 0x983191404031a9749143a4714371))).map Grid.toRows)
private def box27686_3_gram232_run0 : Option (Grid 12) := box27686_3_gram232_run0Rows.map Grid.ofRows
private theorem box27686_3_gram232_run0_eq : (box27686_3_gram231_left.bind (run row27686Orientation.signs 7 0x983191404031a9749143a4714371)) = box27686_3_gram232_run0 := by decide +kernel

private theorem box27686_3_gram232_run : box27686_3_gram231_left.bind (run row27686Orientation.signs 7 0x983191404031a9749143a4714371) = box27686_3_gram232_run0 :=
  box27686_3_gram232_run0_eq

private def box27686_3_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram232_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram232_left : Option (Grid 12) := box27686_3_gram232_leftRows.map Grid.ofRows
private theorem box27686_3_gram232_left_eq : splitChild? row27686Orientation.signs box27686_3_gram232_run0 0 0 1 10 (133535555458154) false = box27686_3_gram232_left := by decide +kernel

private def box27686_3_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram232_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram232_right : Option (Grid 12) := box27686_3_gram232_rightRows.map Grid.ofRows
private theorem box27686_3_gram232_right_eq : splitChild? row27686Orientation.signs box27686_3_gram232_run0 0 0 1 10 (133535555458154) true = box27686_3_gram232_right := by decide +kernel

private def box27686_3_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram232_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_3_gram233_run0 : Option (Grid 12) := box27686_3_gram233_run0Rows.map Grid.ofRows
private theorem box27686_3_gram233_run0_eq : (box27686_3_gram232_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_3_gram233_run0 := by decide +kernel

private theorem box27686_3_gram233_run : box27686_3_gram232_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_3_gram233_run0 :=
  box27686_3_gram233_run0_eq

private def box27686_3_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram233_run0 0 0 3 7 (-1460664603161) false).map Grid.toRows)
private def box27686_3_gram233_left : Option (Grid 12) := box27686_3_gram233_leftRows.map Grid.ofRows
private theorem box27686_3_gram233_left_eq : splitChild? row27686Orientation.signs box27686_3_gram233_run0 0 0 3 7 (-1460664603161) false = box27686_3_gram233_left := by decide +kernel

private def box27686_3_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram233_run0 0 0 3 7 (-1460664603161) true).map Grid.toRows)
private def box27686_3_gram233_right : Option (Grid 12) := box27686_3_gram233_rightRows.map Grid.ofRows
private theorem box27686_3_gram233_right_eq : splitChild? row27686Orientation.signs box27686_3_gram233_run0 0 0 3 7 (-1460664603161) true = box27686_3_gram233_right := by decide +kernel

private def box27686_3_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram233_left.bind (run row27686Orientation.signs 19 0x84939840849398408493847184a787939871974080739741a041403187a39143a37143717031))).map Grid.toRows)
private def box27686_3_gram234_run0 : Option (Grid 12) := box27686_3_gram234_run0Rows.map Grid.ofRows
private theorem box27686_3_gram234_run0_eq : (box27686_3_gram233_left.bind (run row27686Orientation.signs 19 0x84939840849398408493847184a787939871974080739741a041403187a39143a37143717031)) = box27686_3_gram234_run0 := by decide +kernel

private theorem box27686_3_gram234_run : box27686_3_gram233_left.bind (run row27686Orientation.signs 19 0x84939840849398408493847184a787939871974080739741a041403187a39143a37143717031) = box27686_3_gram234_run0 :=
  box27686_3_gram234_run0_eq

private def box27686_3_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram234_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram234_left : Option (Grid 12) := box27686_3_gram234_leftRows.map Grid.ofRows
private theorem box27686_3_gram234_left_eq : splitChild? row27686Orientation.signs box27686_3_gram234_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram234_left := by decide +kernel

private def box27686_3_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram234_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram234_right : Option (Grid 12) := box27686_3_gram234_rightRows.map Grid.ofRows
private theorem box27686_3_gram234_right_eq : splitChild? row27686Orientation.signs box27686_3_gram234_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram234_right := by decide +kernel

private def box27686_3_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram234_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a3a983a083a471a37187417031))).map Grid.toRows)
private def box27686_3_gram235_run0 : Option (Grid 12) := box27686_3_gram235_run0Rows.map Grid.ofRows
private theorem box27686_3_gram235_run0_eq : (box27686_3_gram234_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a3a983a083a471a37187417031)) = box27686_3_gram235_run0 := by decide +kernel

private theorem box27686_3_gram235_run : box27686_3_gram234_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a3a983a083a471a37187417031) = box27686_3_gram235_run0 :=
  box27686_3_gram235_run0_eq

def box27686_3_gram235 : Tree 12 := .close 10 0x30a7a387a09487a3a983a083a471a37187417031
private theorem box27686_3_gram235_checked : box27686_3_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram235_run (by decide +kernel)

private def box27686_3_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram234_right.bind (run row27686Orientation.signs 16 0x314040a880a4a0948493a98390839873a073807387a1a471a371437187417031))).map Grid.toRows)
private def box27686_3_gram236_run0 : Option (Grid 12) := box27686_3_gram236_run0Rows.map Grid.ofRows
private theorem box27686_3_gram236_run0_eq : (box27686_3_gram234_right.bind (run row27686Orientation.signs 16 0x314040a880a4a0948493a98390839873a073807387a1a471a371437187417031)) = box27686_3_gram236_run0 := by decide +kernel

private theorem box27686_3_gram236_run : box27686_3_gram234_right.bind (run row27686Orientation.signs 16 0x314040a880a4a0948493a98390839873a073807387a1a471a371437187417031) = box27686_3_gram236_run0 :=
  box27686_3_gram236_run0_eq

def box27686_3_gram236 : Tree 12 := .close 16 0x314040a880a4a0948493a98390839873a073807387a1a471a371437187417031
private theorem box27686_3_gram236_checked : box27686_3_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram236_run (by decide +kernel)

def box27686_3_gram234 : Tree 12 := .split 19 0x84939840849398408493847184a787939871974080739741a041403187a39143a37143717031 1 7 (-98039955711044) box27686_3_gram235 box27686_3_gram236
private theorem box27686_3_gram234_checked : box27686_3_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram234_run box27686_3_gram234_left_eq box27686_3_gram234_right_eq box27686_3_gram235_checked box27686_3_gram236_checked

private theorem box27686_3_gram237_run : box27686_3_gram233_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram233_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram233_right

private def box27686_3_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram233_right 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram237_left : Option (Grid 12) := box27686_3_gram237_leftRows.map Grid.ofRows
private theorem box27686_3_gram237_left_eq : splitChild? row27686Orientation.signs box27686_3_gram233_right 0 0 1 7 (-98039955711044) false = box27686_3_gram237_left := by decide +kernel

private def box27686_3_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram233_right 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram237_right : Option (Grid 12) := box27686_3_gram237_rightRows.map Grid.ofRows
private theorem box27686_3_gram237_right_eq : splitChild? row27686Orientation.signs box27686_3_gram233_right 0 0 1 7 (-98039955711044) true = box27686_3_gram237_right := by decide +kernel

private def box27686_3_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram237_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091981087a380a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_3_gram238_run0 : Option (Grid 12) := box27686_3_gram238_run0Rows.map Grid.ofRows
private theorem box27686_3_gram238_run0_eq : (box27686_3_gram237_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091981087a380a3a0739143a471a371437197417031)) = box27686_3_gram238_run0 := by decide +kernel

private theorem box27686_3_gram238_run : box27686_3_gram237_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091981087a380a3a0739143a471a371437197417031) = box27686_3_gram238_run0 :=
  box27686_3_gram238_run0_eq

def box27686_3_gram238 : Tree 12 := .close 17 0xa094a0848493a983987380738091981087a380a3a0739143a471a371437197417031
private theorem box27686_3_gram238_checked : box27686_3_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram237_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram238_run (by decide +kernel)

private def box27686_3_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram237_right.bind (run row27686Orientation.signs 17 0x40a880a7a087a09487938493a983987380739871974087a3a073a471a37197417031))).map Grid.toRows)
private def box27686_3_gram239_run0 : Option (Grid 12) := box27686_3_gram239_run0Rows.map Grid.ofRows
private theorem box27686_3_gram239_run0_eq : (box27686_3_gram237_right.bind (run row27686Orientation.signs 17 0x40a880a7a087a09487938493a983987380739871974087a3a073a471a37197417031)) = box27686_3_gram239_run0 := by decide +kernel

private theorem box27686_3_gram239_run : box27686_3_gram237_right.bind (run row27686Orientation.signs 17 0x40a880a7a087a09487938493a983987380739871974087a3a073a471a37197417031) = box27686_3_gram239_run0 :=
  box27686_3_gram239_run0_eq

def box27686_3_gram239 : Tree 12 := .close 17 0x40a880a7a087a09487938493a983987380739871974087a3a073a471a37197417031
private theorem box27686_3_gram239_checked : box27686_3_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram237_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram239_run (by decide +kernel)

def box27686_3_gram237 : Tree 12 := .split 0 0x0 1 7 (-98039955711044) box27686_3_gram238 box27686_3_gram239
private theorem box27686_3_gram237_checked : box27686_3_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram233_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram237_run box27686_3_gram237_left_eq box27686_3_gram237_right_eq box27686_3_gram238_checked box27686_3_gram239_checked

def box27686_3_gram233 : Tree 12 := .split 1 0xa471 3 7 (-1460664603161) box27686_3_gram234 box27686_3_gram237
private theorem box27686_3_gram233_checked : box27686_3_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram233_run box27686_3_gram233_left_eq box27686_3_gram233_right_eq box27686_3_gram234_checked box27686_3_gram237_checked

private def box27686_3_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram232_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_3_gram240_run0 : Option (Grid 12) := box27686_3_gram240_run0Rows.map Grid.ofRows
private theorem box27686_3_gram240_run0_eq : (box27686_3_gram232_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_3_gram240_run0 := by decide +kernel

private theorem box27686_3_gram240_run : box27686_3_gram232_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_3_gram240_run0 :=
  box27686_3_gram240_run0_eq

private def box27686_3_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram240_run0 0 0 3 7 (-1460664603161) false).map Grid.toRows)
private def box27686_3_gram240_left : Option (Grid 12) := box27686_3_gram240_leftRows.map Grid.ofRows
private theorem box27686_3_gram240_left_eq : splitChild? row27686Orientation.signs box27686_3_gram240_run0 0 0 3 7 (-1460664603161) false = box27686_3_gram240_left := by decide +kernel

private def box27686_3_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram240_run0 0 0 3 7 (-1460664603161) true).map Grid.toRows)
private def box27686_3_gram240_right : Option (Grid 12) := box27686_3_gram240_rightRows.map Grid.ofRows
private theorem box27686_3_gram240_right_eq : splitChild? row27686Orientation.signs box27686_3_gram240_run0 0 0 3 7 (-1460664603161) true = box27686_3_gram240_right := by decide +kernel

private def box27686_3_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram240_left.bind (run row27686Orientation.signs 13 0x847184a78793987197409741403187a375a39143a37143717031))).map Grid.toRows)
private def box27686_3_gram241_run0 : Option (Grid 12) := box27686_3_gram241_run0Rows.map Grid.ofRows
private theorem box27686_3_gram241_run0_eq : (box27686_3_gram240_left.bind (run row27686Orientation.signs 13 0x847184a78793987197409741403187a375a39143a37143717031)) = box27686_3_gram241_run0 := by decide +kernel

private theorem box27686_3_gram241_run : box27686_3_gram240_left.bind (run row27686Orientation.signs 13 0x847184a78793987197409741403187a375a39143a37143717031) = box27686_3_gram241_run0 :=
  box27686_3_gram241_run0_eq

private def box27686_3_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram241_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram241_left : Option (Grid 12) := box27686_3_gram241_leftRows.map Grid.ofRows
private theorem box27686_3_gram241_left_eq : splitChild? row27686Orientation.signs box27686_3_gram241_run0 0 0 1 10 (145367422040525) false = box27686_3_gram241_left := by decide +kernel

private def box27686_3_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram241_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram241_right : Option (Grid 12) := box27686_3_gram241_rightRows.map Grid.ofRows
private theorem box27686_3_gram241_right_eq : splitChild? row27686Orientation.signs box27686_3_gram241_run0 0 0 1 10 (145367422040525) true = box27686_3_gram241_right := by decide +kernel

private def box27686_3_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram241_left.bind (run row27686Orientation.signs 19 0xb39887939873a940984087a380a3849380738471a341a041984087a38493a471a371a051a341))).map Grid.toRows)
private def box27686_3_gram242_run0 : Option (Grid 12) := box27686_3_gram242_run0Rows.map Grid.ofRows
private theorem box27686_3_gram242_run0_eq : (box27686_3_gram241_left.bind (run row27686Orientation.signs 19 0xb39887939873a940984087a380a3849380738471a341a041984087a38493a471a371a051a341)) = box27686_3_gram242_run0 := by decide +kernel

private theorem box27686_3_gram242_run : box27686_3_gram241_left.bind (run row27686Orientation.signs 19 0xb39887939873a940984087a380a3849380738471a341a041984087a38493a471a371a051a341) = box27686_3_gram242_run0 :=
  box27686_3_gram242_run0_eq

private def box27686_3_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram242_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram242_left : Option (Grid 12) := box27686_3_gram242_leftRows.map Grid.ofRows
private theorem box27686_3_gram242_left_eq : splitChild? row27686Orientation.signs box27686_3_gram242_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram242_left := by decide +kernel

private def box27686_3_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram242_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram242_right : Option (Grid 12) := box27686_3_gram242_rightRows.map Grid.ofRows
private theorem box27686_3_gram242_right_eq : splitChild? row27686Orientation.signs box27686_3_gram242_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram242_right := by decide +kernel

private def box27686_3_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram242_left.bind (run row27686Orientation.signs 8 0xa094a08480a38493a983a471a3714371))).map Grid.toRows)
private def box27686_3_gram243_run0 : Option (Grid 12) := box27686_3_gram243_run0Rows.map Grid.ofRows
private theorem box27686_3_gram243_run0_eq : (box27686_3_gram242_left.bind (run row27686Orientation.signs 8 0xa094a08480a38493a983a471a3714371)) = box27686_3_gram243_run0 := by decide +kernel

private theorem box27686_3_gram243_run : box27686_3_gram242_left.bind (run row27686Orientation.signs 8 0xa094a08480a38493a983a471a3714371) = box27686_3_gram243_run0 :=
  box27686_3_gram243_run0_eq

def box27686_3_gram243 : Tree 12 := .close 8 0xa094a08480a38493a983a471a3714371
private theorem box27686_3_gram243_checked : box27686_3_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram243_run (by decide +kernel)

private def box27686_3_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram242_right.bind (run row27686Orientation.signs 32 0xb753b732b781874132a0b3a9b398b19884a7b265a094917498a387a3b193a98397839873b573a273527353718741a341a0414031a4903270a94084a7b7949174817497a387a375a390a38493a983b783a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram244_run0 : Option (Grid 12) := box27686_3_gram244_run0Rows.map Grid.ofRows
private theorem box27686_3_gram244_run0_eq : (box27686_3_gram242_right.bind (run row27686Orientation.signs 32 0xb753b732b781874132a0b3a9b398b19884a7b265a094917498a387a3b193a98397839873b573a273527353718741a341a0414031a4903270a94084a7b7949174817497a387a375a390a38493a983b783a07375a1a471a37143717031)) = box27686_3_gram244_run0 := by decide +kernel

private def box27686_3_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram244_run0.bind (run row27686Orientation.signs 14 0xb753b732b781874132a0b3a9b398b19884a7b265a094917498a387a3))).map Grid.toRows)
private def box27686_3_gram244_run32 : Option (Grid 12) := box27686_3_gram244_run32Rows.map Grid.ofRows
private theorem box27686_3_gram244_run32_eq : (box27686_3_gram244_run0.bind (run row27686Orientation.signs 14 0xb753b732b781874132a0b3a9b398b19884a7b265a094917498a387a3)) = box27686_3_gram244_run32 := by decide +kernel

private theorem box27686_3_gram244_run : box27686_3_gram242_right.bind (run row27686Orientation.signs 46 0xb753b732b781874132a0b3a9b398b19884a7b265a094917498a387a3b193a98397839873b573a273527353718741a341a0414031a4903270a94084a7b7949174817497a387a375a390a38493a983b783a07375a1a471a37143717031) = box27686_3_gram244_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb753b732b781874132a0b3a9b398b19884a7b265a094917498a387a3b193a98397839873b573a273527353718741a341a0414031a4903270a94084a7b7949174817497a387a375a390a38493a983b783a07375a1a471a37143717031 box27686_3_gram244_run0_eq (box27686_3_gram244_run32_eq)

def box27686_3_gram244 : Tree 12 := .close 46 0xb753b732b781874132a0b3a9b398b19884a7b265a094917498a387a3b193a98397839873b573a273527353718741a341a0414031a4903270a94084a7b7949174817497a387a375a390a38493a983b783a07375a1a471a37143717031
private theorem box27686_3_gram244_checked : box27686_3_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram244_run (by decide +kernel)

def box27686_3_gram242 : Tree 12 := .split 19 0xb39887939873a940984087a380a3849380738471a341a041984087a38493a471a371a051a341 1 7 (-98039955711044) box27686_3_gram243 box27686_3_gram244
private theorem box27686_3_gram242_checked : box27686_3_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram241_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram242_run box27686_3_gram242_left_eq box27686_3_gram242_right_eq box27686_3_gram243_checked box27686_3_gram244_checked

private def box27686_3_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram241_right.bind (run row27686Orientation.signs 4 0x984080a38493a041))).map Grid.toRows)
private def box27686_3_gram245_run0 : Option (Grid 12) := box27686_3_gram245_run0Rows.map Grid.ofRows
private theorem box27686_3_gram245_run0_eq : (box27686_3_gram241_right.bind (run row27686Orientation.signs 4 0x984080a38493a041)) = box27686_3_gram245_run0 := by decide +kernel

private theorem box27686_3_gram245_run : box27686_3_gram241_right.bind (run row27686Orientation.signs 4 0x984080a38493a041) = box27686_3_gram245_run0 :=
  box27686_3_gram245_run0_eq

private def box27686_3_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram245_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram245_left : Option (Grid 12) := box27686_3_gram245_leftRows.map Grid.ofRows
private theorem box27686_3_gram245_left_eq : splitChild? row27686Orientation.signs box27686_3_gram245_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram245_left := by decide +kernel

private def box27686_3_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram245_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram245_right : Option (Grid 12) := box27686_3_gram245_rightRows.map Grid.ofRows
private theorem box27686_3_gram245_right_eq : splitChild? row27686Orientation.signs box27686_3_gram245_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram245_right := by decide +kernel

private def box27686_3_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram245_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b5735273b398b794b7839873a27387413270974087a3849375a1a37153717031))).map Grid.toRows)
private def box27686_3_gram246_run0 : Option (Grid 12) := box27686_3_gram246_run0Rows.map Grid.ofRows
private theorem box27686_3_gram246_run0_eq : (box27686_3_gram245_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b5735273b398b794b7839873a27387413270974087a3849375a1a37153717031)) = box27686_3_gram246_run0 := by decide +kernel

private theorem box27686_3_gram246_run : box27686_3_gram245_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b5735273b398b794b7839873a27387413270974087a3849375a1a37153717031) = box27686_3_gram246_run0 :=
  box27686_3_gram246_run0_eq

def box27686_3_gram246 : Tree 12 := .close 18 0x52b6b2a3b5735273b398b794b7839873a27387413270974087a3849375a1a37153717031
private theorem box27686_3_gram246_checked : box27686_3_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram245_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram246_run (by decide +kernel)

private def box27686_3_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram245_right.bind (run row27686Orientation.signs 32 0x43b9b3a9a9b8a3b8b375b584ba93b793b493b7838573b7a2b3a2ba32857132a0a940b39884a7b265879390839873b573a2735273537132a09740b398b79475a380a3b78397839873a2735371a0518741a04180415041503140313270974087a3849375a154a1a4718471a3715371437197317031))).map Grid.toRows)
private def box27686_3_gram247_run0 : Option (Grid 12) := box27686_3_gram247_run0Rows.map Grid.ofRows
private theorem box27686_3_gram247_run0_eq : (box27686_3_gram245_right.bind (run row27686Orientation.signs 32 0x43b9b3a9a9b8a3b8b375b584ba93b793b493b7838573b7a2b3a2ba32857132a0a940b39884a7b265879390839873b573a2735273537132a09740b398b79475a380a3b78397839873a2735371a0518741a04180415041503140313270974087a3849375a154a1a4718471a3715371437197317031)) = box27686_3_gram247_run0 := by decide +kernel

private def box27686_3_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram247_run0.bind (run row27686Orientation.signs 26 0x43b9b3a9a9b8a3b8b375b584ba93b793b493b7838573b7a2b3a2ba32857132a0a940b39884a7b265879390839873b573a2735273))).map Grid.toRows)
private def box27686_3_gram247_run32 : Option (Grid 12) := box27686_3_gram247_run32Rows.map Grid.ofRows
private theorem box27686_3_gram247_run32_eq : (box27686_3_gram247_run0.bind (run row27686Orientation.signs 26 0x43b9b3a9a9b8a3b8b375b584ba93b793b493b7838573b7a2b3a2ba32857132a0a940b39884a7b265879390839873b573a2735273)) = box27686_3_gram247_run32 := by decide +kernel

private theorem box27686_3_gram247_run : box27686_3_gram245_right.bind (run row27686Orientation.signs 58 0x43b9b3a9a9b8a3b8b375b584ba93b793b493b7838573b7a2b3a2ba32857132a0a940b39884a7b265879390839873b573a2735273537132a09740b398b79475a380a3b78397839873a2735371a0518741a04180415041503140313270974087a3849375a154a1a4718471a3715371437197317031) = box27686_3_gram247_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x43b9b3a9a9b8a3b8b375b584ba93b793b493b7838573b7a2b3a2ba32857132a0a940b39884a7b265879390839873b573a2735273537132a09740b398b79475a380a3b78397839873a2735371a0518741a04180415041503140313270974087a3849375a154a1a4718471a3715371437197317031 box27686_3_gram247_run0_eq (box27686_3_gram247_run32_eq)

def box27686_3_gram247 : Tree 12 := .close 58 0x43b9b3a9a9b8a3b8b375b584ba93b793b493b7838573b7a2b3a2ba32857132a0a940b39884a7b265879390839873b573a2735273537132a09740b398b79475a380a3b78397839873a2735371a0518741a04180415041503140313270974087a3849375a154a1a4718471a3715371437197317031
private theorem box27686_3_gram247_checked : box27686_3_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram247_run (by decide +kernel)

def box27686_3_gram245 : Tree 12 := .split 4 0x984080a38493a041 1 7 (-98039955711044) box27686_3_gram246 box27686_3_gram247
private theorem box27686_3_gram245_checked : box27686_3_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram241_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram245_run box27686_3_gram245_left_eq box27686_3_gram245_right_eq box27686_3_gram246_checked box27686_3_gram247_checked

def box27686_3_gram241 : Tree 12 := .split 13 0x847184a78793987197409741403187a375a39143a37143717031 1 10 (145367422040525) box27686_3_gram242 box27686_3_gram245
private theorem box27686_3_gram241_checked : box27686_3_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram240_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram241_run box27686_3_gram241_left_eq box27686_3_gram241_right_eq box27686_3_gram242_checked box27686_3_gram245_checked

private def box27686_3_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram240_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_3_gram248_run0 : Option (Grid 12) := box27686_3_gram248_run0Rows.map Grid.ofRows
private theorem box27686_3_gram248_run0_eq : (box27686_3_gram240_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_3_gram248_run0 := by decide +kernel

private theorem box27686_3_gram248_run : box27686_3_gram240_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_3_gram248_run0 :=
  box27686_3_gram248_run0_eq

private def box27686_3_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram248_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram248_left : Option (Grid 12) := box27686_3_gram248_leftRows.map Grid.ofRows
private theorem box27686_3_gram248_left_eq : splitChild? row27686Orientation.signs box27686_3_gram248_run0 0 0 1 10 (145367422040525) false = box27686_3_gram248_left := by decide +kernel

private def box27686_3_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram248_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram248_right : Option (Grid 12) := box27686_3_gram248_rightRows.map Grid.ofRows
private theorem box27686_3_gram248_right_eq : splitChild? row27686Orientation.signs box27686_3_gram248_run0 0 0 1 10 (145367422040525) true = box27686_3_gram248_right := by decide +kernel

private def box27686_3_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram248_left.bind (run row27686Orientation.signs 14 0x98408493984084308073a94087a38493a04175a1a471a371a051a341))).map Grid.toRows)
private def box27686_3_gram249_run0 : Option (Grid 12) := box27686_3_gram249_run0Rows.map Grid.ofRows
private theorem box27686_3_gram249_run0_eq : (box27686_3_gram248_left.bind (run row27686Orientation.signs 14 0x98408493984084308073a94087a38493a04175a1a471a371a051a341)) = box27686_3_gram249_run0 := by decide +kernel

private theorem box27686_3_gram249_run : box27686_3_gram248_left.bind (run row27686Orientation.signs 14 0x98408493984084308073a94087a38493a04175a1a471a371a051a341) = box27686_3_gram249_run0 :=
  box27686_3_gram249_run0_eq

private def box27686_3_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram249_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram249_left : Option (Grid 12) := box27686_3_gram249_leftRows.map Grid.ofRows
private theorem box27686_3_gram249_left_eq : splitChild? row27686Orientation.signs box27686_3_gram249_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram249_left := by decide +kernel

private def box27686_3_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram249_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram249_right : Option (Grid 12) := box27686_3_gram249_rightRows.map Grid.ofRows
private theorem box27686_3_gram249_right_eq : splitChild? row27686Orientation.signs box27686_3_gram249_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram249_right := by decide +kernel

private def box27686_3_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram249_left.bind (run row27686Orientation.signs 11 0xa094a9839871a341a04197409143a471437197417031))).map Grid.toRows)
private def box27686_3_gram250_run0 : Option (Grid 12) := box27686_3_gram250_run0Rows.map Grid.ofRows
private theorem box27686_3_gram250_run0_eq : (box27686_3_gram249_left.bind (run row27686Orientation.signs 11 0xa094a9839871a341a04197409143a471437197417031)) = box27686_3_gram250_run0 := by decide +kernel

private theorem box27686_3_gram250_run : box27686_3_gram249_left.bind (run row27686Orientation.signs 11 0xa094a9839871a341a04197409143a471437197417031) = box27686_3_gram250_run0 :=
  box27686_3_gram250_run0_eq

def box27686_3_gram250 : Tree 12 := .close 11 0xa094a9839871a341a04197409143a471437197417031
private theorem box27686_3_gram250_checked : box27686_3_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram249_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram250_run (by decide +kernel)

private def box27686_3_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram249_right.bind (run row27686Orientation.signs 32 0xb273b763b753b7926352763297a1973192a032a0a940914063b8b398b794a094917498a390a3a98397839873a273927352737653637298715371a051a341a041503140313270a940974097a387a390a3a983a073507375a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram251_run0 : Option (Grid 12) := box27686_3_gram251_run0Rows.map Grid.ofRows
private theorem box27686_3_gram251_run0_eq : (box27686_3_gram249_right.bind (run row27686Orientation.signs 32 0xb273b763b753b7926352763297a1973192a032a0a940914063b8b398b794a094917498a390a3a98397839873a273927352737653637298715371a051a341a041503140313270a940974097a387a390a3a983a073507375a1a471a371537143717031)) = box27686_3_gram251_run0 := by decide +kernel

private def box27686_3_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram251_run0.bind (run row27686Orientation.signs 17 0xb273b763b753b7926352763297a1973192a032a0a940914063b8b398b794a0949174))).map Grid.toRows)
private def box27686_3_gram251_run32 : Option (Grid 12) := box27686_3_gram251_run32Rows.map Grid.ofRows
private theorem box27686_3_gram251_run32_eq : (box27686_3_gram251_run0.bind (run row27686Orientation.signs 17 0xb273b763b753b7926352763297a1973192a032a0a940914063b8b398b794a0949174)) = box27686_3_gram251_run32 := by decide +kernel

private theorem box27686_3_gram251_run : box27686_3_gram249_right.bind (run row27686Orientation.signs 49 0xb273b763b753b7926352763297a1973192a032a0a940914063b8b398b794a094917498a390a3a98397839873a273927352737653637298715371a051a341a041503140313270a940974097a387a390a3a983a073507375a1a471a371537143717031) = box27686_3_gram251_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb273b763b753b7926352763297a1973192a032a0a940914063b8b398b794a094917498a390a3a98397839873a273927352737653637298715371a051a341a041503140313270a940974097a387a390a3a983a073507375a1a471a371537143717031 box27686_3_gram251_run0_eq (box27686_3_gram251_run32_eq)

def box27686_3_gram251 : Tree 12 := .close 49 0xb273b763b753b7926352763297a1973192a032a0a940914063b8b398b794a094917498a390a3a98397839873a273927352737653637298715371a051a341a041503140313270a940974097a387a390a3a983a073507375a1a471a371537143717031
private theorem box27686_3_gram251_checked : box27686_3_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram249_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram251_run (by decide +kernel)

def box27686_3_gram249 : Tree 12 := .split 14 0x98408493984084308073a94087a38493a04175a1a471a371a051a341 1 7 (-98039955711044) box27686_3_gram250 box27686_3_gram251
private theorem box27686_3_gram249_checked : box27686_3_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram249_run box27686_3_gram249_left_eq box27686_3_gram249_right_eq box27686_3_gram250_checked box27686_3_gram251_checked

private def box27686_3_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram248_right.bind (run row27686Orientation.signs 13 0x849398408493984084a787a38073a34187a3849387a1a471a341))).map Grid.toRows)
private def box27686_3_gram252_run0 : Option (Grid 12) := box27686_3_gram252_run0Rows.map Grid.ofRows
private theorem box27686_3_gram252_run0_eq : (box27686_3_gram248_right.bind (run row27686Orientation.signs 13 0x849398408493984084a787a38073a34187a3849387a1a471a341)) = box27686_3_gram252_run0 := by decide +kernel

private theorem box27686_3_gram252_run : box27686_3_gram248_right.bind (run row27686Orientation.signs 13 0x849398408493984084a787a38073a34187a3849387a1a471a341) = box27686_3_gram252_run0 :=
  box27686_3_gram252_run0_eq

private def box27686_3_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram252_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram252_left : Option (Grid 12) := box27686_3_gram252_leftRows.map Grid.ofRows
private theorem box27686_3_gram252_left_eq : splitChild? row27686Orientation.signs box27686_3_gram252_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram252_left := by decide +kernel

private def box27686_3_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram252_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram252_right : Option (Grid 12) := box27686_3_gram252_rightRows.map Grid.ofRows
private theorem box27686_3_gram252_right_eq : splitChild? row27686Orientation.signs box27686_3_gram252_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram252_right := by decide +kernel

private def box27686_3_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram252_left.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573b792b3a9b398b79497a392a3a9839873a27392733270a9409840974087a35273a07375a1a4718471a371974187417031))).map Grid.toRows)
private def box27686_3_gram253_run0 : Option (Grid 12) := box27686_3_gram253_run0Rows.map Grid.ofRows
private theorem box27686_3_gram253_run0_eq : (box27686_3_gram252_left.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573b792b3a9b398b79497a392a3a9839873a27392733270a9409840974087a35273a07375a1a4718471a371974187417031)) = box27686_3_gram253_run0 := by decide +kernel

private theorem box27686_3_gram253_run : box27686_3_gram252_left.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573b792b3a9b398b79497a392a3a9839873a27392733270a9409840974087a35273a07375a1a4718471a371974187417031) = box27686_3_gram253_run0 :=
  box27686_3_gram253_run0_eq

def box27686_3_gram253 : Tree 12 := .close 28 0x52b6b265b2a3b573b792b3a9b398b79497a392a3a9839873a27392733270a9409840974087a35273a07375a1a4718471a371974187417031
private theorem box27686_3_gram253_checked : box27686_3_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram253_run (by decide +kernel)

private def box27686_3_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram252_right.bind (run row27686Orientation.signs 32 0x70627691609196b861a5a621862161a5a67597a3a983987382739173a621a9409840974061a587a38793a27321738471a051a341403132709840974087a175a1a471a371437197417031))).map Grid.toRows)
private def box27686_3_gram254_run0 : Option (Grid 12) := box27686_3_gram254_run0Rows.map Grid.ofRows
private theorem box27686_3_gram254_run0_eq : (box27686_3_gram252_right.bind (run row27686Orientation.signs 32 0x70627691609196b861a5a621862161a5a67597a3a983987382739173a621a9409840974061a587a38793a27321738471a051a341403132709840974087a175a1a471a371437197417031)) = box27686_3_gram254_run0 := by decide +kernel

private def box27686_3_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram254_run0.bind (run row27686Orientation.signs 5 0x70627691609196b861a5))).map Grid.toRows)
private def box27686_3_gram254_run32 : Option (Grid 12) := box27686_3_gram254_run32Rows.map Grid.ofRows
private theorem box27686_3_gram254_run32_eq : (box27686_3_gram254_run0.bind (run row27686Orientation.signs 5 0x70627691609196b861a5)) = box27686_3_gram254_run32 := by decide +kernel

private theorem box27686_3_gram254_run : box27686_3_gram252_right.bind (run row27686Orientation.signs 37 0x70627691609196b861a5a621862161a5a67597a3a983987382739173a621a9409840974061a587a38793a27321738471a051a341403132709840974087a175a1a471a371437197417031) = box27686_3_gram254_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x70627691609196b861a5a621862161a5a67597a3a983987382739173a621a9409840974061a587a38793a27321738471a051a341403132709840974087a175a1a471a371437197417031 box27686_3_gram254_run0_eq (box27686_3_gram254_run32_eq)

def box27686_3_gram254 : Tree 12 := .close 37 0x70627691609196b861a5a621862161a5a67597a3a983987382739173a621a9409840974061a587a38793a27321738471a051a341403132709840974087a175a1a471a371437197417031
private theorem box27686_3_gram254_checked : box27686_3_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram254_run (by decide +kernel)

def box27686_3_gram252 : Tree 12 := .split 13 0x849398408493984084a787a38073a34187a3849387a1a471a341 1 7 (-98039955711044) box27686_3_gram253 box27686_3_gram254
private theorem box27686_3_gram252_checked : box27686_3_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram248_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram252_run box27686_3_gram252_left_eq box27686_3_gram252_right_eq box27686_3_gram253_checked box27686_3_gram254_checked

def box27686_3_gram248 : Tree 12 := .split 2 0x50737031 1 10 (145367422040525) box27686_3_gram249 box27686_3_gram252
private theorem box27686_3_gram248_checked : box27686_3_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram240_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram248_run box27686_3_gram248_left_eq box27686_3_gram248_right_eq box27686_3_gram249_checked box27686_3_gram252_checked

def box27686_3_gram240 : Tree 12 := .split 1 0xa471 3 7 (-1460664603161) box27686_3_gram241 box27686_3_gram248
private theorem box27686_3_gram240_checked : box27686_3_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram240_run box27686_3_gram240_left_eq box27686_3_gram240_right_eq box27686_3_gram241_checked box27686_3_gram248_checked

def box27686_3_gram232 : Tree 12 := .split 7 0x983191404031a9749143a4714371 1 10 (133535555458154) box27686_3_gram233 box27686_3_gram240
theorem box27686_3_gram232_checked : box27686_3_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram231_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram232_run box27686_3_gram232_left_eq box27686_3_gram232_right_eq box27686_3_gram233_checked box27686_3_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
