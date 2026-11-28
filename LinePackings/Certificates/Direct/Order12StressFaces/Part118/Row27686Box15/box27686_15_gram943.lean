module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram942_left.bind (run row27686Orientation.signs 11 0x43714351a941974195419173507375a1a47154717031))).map Grid.toRows)
private def box27686_15_gram943_run0 : Option (Grid 12) := box27686_15_gram943_run0Rows.map Grid.ofRows
private theorem box27686_15_gram943_run0_eq : (box27686_15_gram942_left.bind (run row27686Orientation.signs 11 0x43714351a941974195419173507375a1a47154717031)) = box27686_15_gram943_run0 := by decide +kernel

private theorem box27686_15_gram943_run : box27686_15_gram942_left.bind (run row27686Orientation.signs 11 0x43714351a941974195419173507375a1a47154717031) = box27686_15_gram943_run0 :=
  box27686_15_gram943_run0_eq

private def box27686_15_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram943_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram943_left : Option (Grid 12) := box27686_15_gram943_leftRows.map Grid.ofRows
private theorem box27686_15_gram943_left_eq : splitChild? row27686Orientation.signs box27686_15_gram943_run0 0 0 1 10 (137347822306155) false = box27686_15_gram943_left := by decide +kernel

private def box27686_15_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram943_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram943_right : Option (Grid 12) := box27686_15_gram943_rightRows.map Grid.ofRows
private theorem box27686_15_gram943_right_eq : splitChild? row27686Orientation.signs box27686_15_gram943_run0 0 0 1 10 (137347822306155) true = box27686_15_gram943_right := by decide +kernel

private def box27686_15_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram943_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051))).map Grid.toRows)
private def box27686_15_gram944_run0 : Option (Grid 12) := box27686_15_gram944_run0Rows.map Grid.ofRows
private theorem box27686_15_gram944_run0_eq : (box27686_15_gram943_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051)) = box27686_15_gram944_run0 := by decide +kernel

private theorem box27686_15_gram944_run : box27686_15_gram943_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051) = box27686_15_gram944_run0 :=
  box27686_15_gram944_run0_eq

private def box27686_15_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram944_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram944_left : Option (Grid 12) := box27686_15_gram944_leftRows.map Grid.ofRows
private theorem box27686_15_gram944_left_eq : splitChild? row27686Orientation.signs box27686_15_gram944_run0 0 0 3 7 (51371721832347) false = box27686_15_gram944_left := by decide +kernel

private def box27686_15_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram944_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram944_right : Option (Grid 12) := box27686_15_gram944_rightRows.map Grid.ofRows
private theorem box27686_15_gram944_right_eq : splitChild? row27686Orientation.signs box27686_15_gram944_run0 0 0 3 7 (51371721832347) true = box27686_15_gram944_right := by decide +kernel

private def box27686_15_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram944_left.bind (run row27686Orientation.signs 22 0x81939173917497839873874198a084a0849084308493a98380739871a940974087a3a3414031914343717031))).map Grid.toRows)
private def box27686_15_gram945_run0 : Option (Grid 12) := box27686_15_gram945_run0Rows.map Grid.ofRows
private theorem box27686_15_gram945_run0_eq : (box27686_15_gram944_left.bind (run row27686Orientation.signs 22 0x81939173917497839873874198a084a0849084308493a98380739871a940974087a3a3414031914343717031)) = box27686_15_gram945_run0 := by decide +kernel

private theorem box27686_15_gram945_run : box27686_15_gram944_left.bind (run row27686Orientation.signs 22 0x81939173917497839873874198a084a0849084308493a98380739871a940974087a3a3414031914343717031) = box27686_15_gram945_run0 :=
  box27686_15_gram945_run0_eq

private def box27686_15_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram945_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram945_left : Option (Grid 12) := box27686_15_gram945_leftRows.map Grid.ofRows
private theorem box27686_15_gram945_left_eq : splitChild? row27686Orientation.signs box27686_15_gram945_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram945_left := by decide +kernel

private def box27686_15_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram945_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram945_right : Option (Grid 12) := box27686_15_gram945_rightRows.map Grid.ofRows
private theorem box27686_15_gram945_right_eq : splitChild? row27686Orientation.signs box27686_15_gram945_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram945_right := by decide +kernel

private def box27686_15_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram945_left.bind (run row27686Orientation.signs 9 0x913090a4a08491748493a983a073a4718471))).map Grid.toRows)
private def box27686_15_gram946_run0 : Option (Grid 12) := box27686_15_gram946_run0Rows.map Grid.ofRows
private theorem box27686_15_gram946_run0_eq : (box27686_15_gram945_left.bind (run row27686Orientation.signs 9 0x913090a4a08491748493a983a073a4718471)) = box27686_15_gram946_run0 := by decide +kernel

private theorem box27686_15_gram946_run : box27686_15_gram945_left.bind (run row27686Orientation.signs 9 0x913090a4a08491748493a983a073a4718471) = box27686_15_gram946_run0 :=
  box27686_15_gram946_run0_eq

def box27686_15_gram946 : Tree 12 := .close 9 0x913090a4a08491748493a983a073a4718471
private theorem box27686_15_gram946_checked : box27686_15_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram946_run (by decide +kernel)

private def box27686_15_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram945_right.bind (run row27686Orientation.signs 17 0xa084a083807387a18091a34191748493819397839873914387a1a471847143717031))).map Grid.toRows)
private def box27686_15_gram947_run0 : Option (Grid 12) := box27686_15_gram947_run0Rows.map Grid.ofRows
private theorem box27686_15_gram947_run0_eq : (box27686_15_gram945_right.bind (run row27686Orientation.signs 17 0xa084a083807387a18091a34191748493819397839873914387a1a471847143717031)) = box27686_15_gram947_run0 := by decide +kernel

private theorem box27686_15_gram947_run : box27686_15_gram945_right.bind (run row27686Orientation.signs 17 0xa084a083807387a18091a34191748493819397839873914387a1a471847143717031) = box27686_15_gram947_run0 :=
  box27686_15_gram947_run0_eq

def box27686_15_gram947 : Tree 12 := .close 17 0xa084a083807387a18091a34191748493819397839873914387a1a471847143717031
private theorem box27686_15_gram947_checked : box27686_15_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram945_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram947_run (by decide +kernel)

def box27686_15_gram945 : Tree 12 := .split 22 0x81939173917497839873874198a084a0849084308493a98380739871a940974087a3a3414031914343717031 1 7 (-102650048262245) box27686_15_gram946 box27686_15_gram947
private theorem box27686_15_gram945_checked : box27686_15_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram944_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram945_run box27686_15_gram945_left_eq box27686_15_gram945_right_eq box27686_15_gram946_checked box27686_15_gram947_checked

private def box27686_15_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram944_right.bind (run row27686Orientation.signs 4 0x9173403187a34371))).map Grid.toRows)
private def box27686_15_gram948_run0 : Option (Grid 12) := box27686_15_gram948_run0Rows.map Grid.ofRows
private theorem box27686_15_gram948_run0_eq : (box27686_15_gram944_right.bind (run row27686Orientation.signs 4 0x9173403187a34371)) = box27686_15_gram948_run0 := by decide +kernel

private theorem box27686_15_gram948_run : box27686_15_gram944_right.bind (run row27686Orientation.signs 4 0x9173403187a34371) = box27686_15_gram948_run0 :=
  box27686_15_gram948_run0_eq

private def box27686_15_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram948_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram948_left : Option (Grid 12) := box27686_15_gram948_leftRows.map Grid.ofRows
private theorem box27686_15_gram948_left_eq : splitChild? row27686Orientation.signs box27686_15_gram948_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram948_left := by decide +kernel

private def box27686_15_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram948_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram948_right : Option (Grid 12) := box27686_15_gram948_rightRows.map Grid.ofRows
private theorem box27686_15_gram948_right_eq : splitChild? row27686Orientation.signs box27686_15_gram948_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram948_right := by decide +kernel

private def box27686_15_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram948_left.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a3a983a073807398539543a4715471a37153714371705175317031))).map Grid.toRows)
private def box27686_15_gram949_run0 : Option (Grid 12) := box27686_15_gram949_run0Rows.map Grid.ofRows
private theorem box27686_15_gram949_run0_eq : (box27686_15_gram948_left.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a3a983a073807398539543a4715471a37153714371705175317031)) = box27686_15_gram949_run0 := by decide +kernel

private theorem box27686_15_gram949_run : box27686_15_gram948_left.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a3a983a073807398539543a4715471a37153714371705175317031) = box27686_15_gram949_run0 :=
  box27686_15_gram949_run0_eq

def box27686_15_gram949 : Tree 12 := .close 22 0xa094a983a34198a09870a9409740a37587a3a983a073807398539543a4715471a37153714371705175317031
private theorem box27686_15_gram949_checked : box27686_15_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram948_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram949_run (by decide +kernel)

private def box27686_15_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram948_right.bind (run row27686Orientation.signs 19 0x917497839873913090a4a09487a3a983a0739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram950_run0 : Option (Grid 12) := box27686_15_gram950_run0Rows.map Grid.ofRows
private theorem box27686_15_gram950_run0_eq : (box27686_15_gram948_right.bind (run row27686Orientation.signs 19 0x917497839873913090a4a09487a3a983a0739871a3414031974087a39143a471a37143717031)) = box27686_15_gram950_run0 := by decide +kernel

private theorem box27686_15_gram950_run : box27686_15_gram948_right.bind (run row27686Orientation.signs 19 0x917497839873913090a4a09487a3a983a0739871a3414031974087a39143a471a37143717031) = box27686_15_gram950_run0 :=
  box27686_15_gram950_run0_eq

def box27686_15_gram950 : Tree 12 := .close 19 0x917497839873913090a4a09487a3a983a0739871a3414031974087a39143a471a37143717031
private theorem box27686_15_gram950_checked : box27686_15_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram948_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram950_run (by decide +kernel)

def box27686_15_gram948 : Tree 12 := .split 4 0x9173403187a34371 1 7 (-102650048262245) box27686_15_gram949 box27686_15_gram950
private theorem box27686_15_gram948_checked : box27686_15_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram944_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram948_run box27686_15_gram948_left_eq box27686_15_gram948_right_eq box27686_15_gram949_checked box27686_15_gram950_checked

def box27686_15_gram944 : Tree 12 := .split 4 0xa34175a1a471a051 3 7 (51371721832347) box27686_15_gram945 box27686_15_gram948
private theorem box27686_15_gram944_checked : box27686_15_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram943_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram944_run box27686_15_gram944_left_eq box27686_15_gram944_right_eq box27686_15_gram945_checked box27686_15_gram948_checked

private def box27686_15_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram943_right.bind (run row27686Orientation.signs 2 0xa051a341))).map Grid.toRows)
private def box27686_15_gram951_run0 : Option (Grid 12) := box27686_15_gram951_run0Rows.map Grid.ofRows
private theorem box27686_15_gram951_run0_eq : (box27686_15_gram943_right.bind (run row27686Orientation.signs 2 0xa051a341)) = box27686_15_gram951_run0 := by decide +kernel

private theorem box27686_15_gram951_run : box27686_15_gram943_right.bind (run row27686Orientation.signs 2 0xa051a341) = box27686_15_gram951_run0 :=
  box27686_15_gram951_run0_eq

private def box27686_15_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram951_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram951_left : Option (Grid 12) := box27686_15_gram951_leftRows.map Grid.ofRows
private theorem box27686_15_gram951_left_eq : splitChild? row27686Orientation.signs box27686_15_gram951_run0 0 0 3 7 (51371721832347) false = box27686_15_gram951_left := by decide +kernel

private def box27686_15_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram951_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram951_right : Option (Grid 12) := box27686_15_gram951_rightRows.map Grid.ofRows
private theorem box27686_15_gram951_right_eq : splitChild? row27686Orientation.signs box27686_15_gram951_run0 0 0 3 7 (51371721832347) true = box27686_15_gram951_right := by decide +kernel

private def box27686_15_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram951_left.bind (run row27686Orientation.signs 14 0x8493984084a7849398a387a38073a3414031a94087a3a07343717031))).map Grid.toRows)
private def box27686_15_gram952_run0 : Option (Grid 12) := box27686_15_gram952_run0Rows.map Grid.ofRows
private theorem box27686_15_gram952_run0_eq : (box27686_15_gram951_left.bind (run row27686Orientation.signs 14 0x8493984084a7849398a387a38073a3414031a94087a3a07343717031)) = box27686_15_gram952_run0 := by decide +kernel

private theorem box27686_15_gram952_run : box27686_15_gram951_left.bind (run row27686Orientation.signs 14 0x8493984084a7849398a387a38073a3414031a94087a3a07343717031) = box27686_15_gram952_run0 :=
  box27686_15_gram952_run0_eq

private def box27686_15_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram952_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram952_left : Option (Grid 12) := box27686_15_gram952_leftRows.map Grid.ofRows
private theorem box27686_15_gram952_left_eq : splitChild? row27686Orientation.signs box27686_15_gram952_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram952_left := by decide +kernel

private def box27686_15_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram952_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram952_right : Option (Grid 12) := box27686_15_gram952_rightRows.map Grid.ofRows
private theorem box27686_15_gram952_right_eq : splitChild? row27686Orientation.signs box27686_15_gram952_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram952_right := by decide +kernel

private def box27686_15_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram952_left.bind (run row27686Orientation.signs 32 0x85b995b8b59895a785a797a387939873b5739573857353719740b3a9b39887a375a38793a983b783987370515031a9409740a37587a375a387935371a34140319840974084a78493a073807375a1a4714371753170319840))).map Grid.toRows)
private def box27686_15_gram953_run0 : Option (Grid 12) := box27686_15_gram953_run0Rows.map Grid.ofRows
private theorem box27686_15_gram953_run0_eq : (box27686_15_gram952_left.bind (run row27686Orientation.signs 32 0x85b995b8b59895a785a797a387939873b5739573857353719740b3a9b39887a375a38793a983b783987370515031a9409740a37587a375a387935371a34140319840974084a78493a073807375a1a4714371753170319840)) = box27686_15_gram953_run0 := by decide +kernel

private def box27686_15_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram953_run0.bind (run row27686Orientation.signs 12 0x85b995b8b59895a785a797a387939873b573957385735371))).map Grid.toRows)
private def box27686_15_gram953_run32 : Option (Grid 12) := box27686_15_gram953_run32Rows.map Grid.ofRows
private theorem box27686_15_gram953_run32_eq : (box27686_15_gram953_run0.bind (run row27686Orientation.signs 12 0x85b995b8b59895a785a797a387939873b573957385735371)) = box27686_15_gram953_run32 := by decide +kernel

private theorem box27686_15_gram953_run : box27686_15_gram952_left.bind (run row27686Orientation.signs 44 0x85b995b8b59895a785a797a387939873b5739573857353719740b3a9b39887a375a38793a983b783987370515031a9409740a37587a375a387935371a34140319840974084a78493a073807375a1a4714371753170319840) = box27686_15_gram953_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x85b995b8b59895a785a797a387939873b5739573857353719740b3a9b39887a375a38793a983b783987370515031a9409740a37587a375a387935371a34140319840974084a78493a073807375a1a4714371753170319840 box27686_15_gram953_run0_eq (box27686_15_gram953_run32_eq)

def box27686_15_gram953 : Tree 12 := .close 44 0x85b995b8b59895a785a797a387939873b5739573857353719740b3a9b39887a375a38793a983b783987370515031a9409740a37587a375a387935371a34140319840974084a78493a073807375a1a4714371753170319840
private theorem box27686_15_gram953_checked : box27686_15_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram952_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram953_run (by decide +kernel)

private def box27686_15_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram952_right.bind (run row27686Orientation.signs 8 0x9273217340313270a940a47143717031))).map Grid.toRows)
private def box27686_15_gram954_run0 : Option (Grid 12) := box27686_15_gram954_run0Rows.map Grid.ofRows
private theorem box27686_15_gram954_run0_eq : (box27686_15_gram952_right.bind (run row27686Orientation.signs 8 0x9273217340313270a940a47143717031)) = box27686_15_gram954_run0 := by decide +kernel

private theorem box27686_15_gram954_run : box27686_15_gram952_right.bind (run row27686Orientation.signs 8 0x9273217340313270a940a47143717031) = box27686_15_gram954_run0 :=
  box27686_15_gram954_run0_eq

private def box27686_15_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram954_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram954_left : Option (Grid 12) := box27686_15_gram954_leftRows.map Grid.ofRows
private theorem box27686_15_gram954_left_eq : splitChild? row27686Orientation.signs box27686_15_gram954_run0 0 0 1 10 (148913746987458) false = box27686_15_gram954_left := by decide +kernel

private def box27686_15_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram954_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram954_right : Option (Grid 12) := box27686_15_gram954_rightRows.map Grid.ofRows
private theorem box27686_15_gram954_right_eq : splitChild? row27686Orientation.signs box27686_15_gram954_run0 0 0 1 10 (148913746987458) true = box27686_15_gram954_right := by decide +kernel

private def box27686_15_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram954_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341984084a787a3a471a341))).map Grid.toRows)
private def box27686_15_gram955_run0 : Option (Grid 12) := box27686_15_gram955_run0Rows.map Grid.ofRows
private theorem box27686_15_gram955_run0_eq : (box27686_15_gram954_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341984084a787a3a471a341)) = box27686_15_gram955_run0 := by decide +kernel

private theorem box27686_15_gram955_run : box27686_15_gram954_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341984084a787a3a471a341) = box27686_15_gram955_run0 :=
  box27686_15_gram955_run0_eq

def box27686_15_gram955 : Tree 12 := .close 9 0xa09490a3a983a341984084a787a3a471a341
private theorem box27686_15_gram955_checked : box27686_15_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram954_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram955_run (by decide +kernel)

private def box27686_15_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram954_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a67575a3b2a3ba83b183b573a2732173b7925371a62192a032a0a9409740b3a9b39861a5a675b79497a375a390a38193a9839873a27391732173a0735371a341a62132a021a0a94098409740914084a761a5a67587a390a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram956_run0 : Option (Grid 12) := box27686_15_gram956_run0Rows.map Grid.ofRows
private theorem box27686_15_gram956_run0_eq : (box27686_15_gram954_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a67575a3b2a3ba83b183b573a2732173b7925371a62192a032a0a9409740b3a9b39861a5a675b79497a375a390a38193a9839873a27391732173a0735371a341a62132a021a0a94098409740914084a761a5a67587a390a3a983a273a07375a1a471a051a341)) = box27686_15_gram956_run0 := by decide +kernel

private def box27686_15_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram956_run0.bind (run row27686Orientation.signs 22 0x21b6b1a561a5a67575a3b2a3ba83b183b573a2732173b7925371a62192a032a0a9409740b3a9b39861a5a675))).map Grid.toRows)
private def box27686_15_gram956_run32 : Option (Grid 12) := box27686_15_gram956_run32Rows.map Grid.ofRows
private theorem box27686_15_gram956_run32_eq : (box27686_15_gram956_run0.bind (run row27686Orientation.signs 22 0x21b6b1a561a5a67575a3b2a3ba83b183b573a2732173b7925371a62192a032a0a9409740b3a9b39861a5a675)) = box27686_15_gram956_run32 := by decide +kernel

private theorem box27686_15_gram956_run : box27686_15_gram954_right.bind (run row27686Orientation.signs 54 0x21b6b1a561a5a67575a3b2a3ba83b183b573a2732173b7925371a62192a032a0a9409740b3a9b39861a5a675b79497a375a390a38193a9839873a27391732173a0735371a341a62132a021a0a94098409740914084a761a5a67587a390a3a983a273a07375a1a471a051a341) = box27686_15_gram956_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x21b6b1a561a5a67575a3b2a3ba83b183b573a2732173b7925371a62192a032a0a9409740b3a9b39861a5a675b79497a375a390a38193a9839873a27391732173a0735371a341a62132a021a0a94098409740914084a761a5a67587a390a3a983a273a07375a1a471a051a341 box27686_15_gram956_run0_eq (box27686_15_gram956_run32_eq)

def box27686_15_gram956 : Tree 12 := .close 54 0x21b6b1a561a5a67575a3b2a3ba83b183b573a2732173b7925371a62192a032a0a9409740b3a9b39861a5a675b79497a375a390a38193a9839873a27391732173a0735371a341a62132a021a0a94098409740914084a761a5a67587a390a3a983a273a07375a1a471a051a341
private theorem box27686_15_gram956_checked : box27686_15_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram954_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram956_run (by decide +kernel)

def box27686_15_gram954 : Tree 12 := .split 8 0x9273217340313270a940a47143717031 1 10 (148913746987458) box27686_15_gram955 box27686_15_gram956
private theorem box27686_15_gram954_checked : box27686_15_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram952_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram954_run box27686_15_gram954_left_eq box27686_15_gram954_right_eq box27686_15_gram955_checked box27686_15_gram956_checked

def box27686_15_gram952 : Tree 12 := .split 14 0x8493984084a7849398a387a38073a3414031a94087a3a07343717031 1 7 (-102650048262245) box27686_15_gram953 box27686_15_gram954
private theorem box27686_15_gram952_checked : box27686_15_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram951_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram952_run box27686_15_gram952_left_eq box27686_15_gram952_right_eq box27686_15_gram953_checked box27686_15_gram954_checked

private def box27686_15_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram951_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_15_gram957_run0 : Option (Grid 12) := box27686_15_gram957_run0Rows.map Grid.ofRows
private theorem box27686_15_gram957_run0_eq : (box27686_15_gram951_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_15_gram957_run0 := by decide +kernel

private theorem box27686_15_gram957_run : box27686_15_gram951_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_15_gram957_run0 :=
  box27686_15_gram957_run0_eq

private def box27686_15_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram957_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram957_left : Option (Grid 12) := box27686_15_gram957_leftRows.map Grid.ofRows
private theorem box27686_15_gram957_left_eq : splitChild? row27686Orientation.signs box27686_15_gram957_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram957_left := by decide +kernel

private def box27686_15_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram957_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram957_right : Option (Grid 12) := box27686_15_gram957_rightRows.map Grid.ofRows
private theorem box27686_15_gram957_right_eq : splitChild? row27686Orientation.signs box27686_15_gram957_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram957_right := by decide +kernel

private def box27686_15_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram957_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_15_gram958_run0 : Option (Grid 12) := box27686_15_gram958_run0Rows.map Grid.ofRows
private theorem box27686_15_gram958_run0_eq : (box27686_15_gram957_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_15_gram958_run0 := by decide +kernel

private theorem box27686_15_gram958_run : box27686_15_gram957_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_15_gram958_run0 :=
  box27686_15_gram958_run0_eq

def box27686_15_gram958 : Tree 12 := .close 2 0x71a57531
private theorem box27686_15_gram958_checked : box27686_15_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram958_run (by decide +kernel)

private def box27686_15_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram957_right.bind (run row27686Orientation.signs 16 0x3270a9409840974084a787a38493537140312173a073807375a1a47143717031))).map Grid.toRows)
private def box27686_15_gram959_run0 : Option (Grid 12) := box27686_15_gram959_run0Rows.map Grid.ofRows
private theorem box27686_15_gram959_run0_eq : (box27686_15_gram957_right.bind (run row27686Orientation.signs 16 0x3270a9409840974084a787a38493537140312173a073807375a1a47143717031)) = box27686_15_gram959_run0 := by decide +kernel

private theorem box27686_15_gram959_run : box27686_15_gram957_right.bind (run row27686Orientation.signs 16 0x3270a9409840974084a787a38493537140312173a073807375a1a47143717031) = box27686_15_gram959_run0 :=
  box27686_15_gram959_run0_eq

private def box27686_15_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram959_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram959_left : Option (Grid 12) := box27686_15_gram959_leftRows.map Grid.ofRows
private theorem box27686_15_gram959_left_eq : splitChild? row27686Orientation.signs box27686_15_gram959_run0 0 0 1 10 (148913746987458) false = box27686_15_gram959_left := by decide +kernel

private def box27686_15_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram959_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram959_right : Option (Grid 12) := box27686_15_gram959_rightRows.map Grid.ofRows
private theorem box27686_15_gram959_right_eq : splitChild? row27686Orientation.signs box27686_15_gram959_run0 0 0 1 10 (148913746987458) true = box27686_15_gram959_right := by decide +kernel

private def box27686_15_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram959_left.bind (run row27686Orientation.signs 15 0xa09490a3a983a341a490a940984084a787a390a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_15_gram960_run0 : Option (Grid 12) := box27686_15_gram960_run0Rows.map Grid.ofRows
private theorem box27686_15_gram960_run0_eq : (box27686_15_gram959_left.bind (run row27686Orientation.signs 15 0xa09490a3a983a341a490a940984084a787a390a3a983a073a471a051a341)) = box27686_15_gram960_run0 := by decide +kernel

private theorem box27686_15_gram960_run : box27686_15_gram959_left.bind (run row27686Orientation.signs 15 0xa09490a3a983a341a490a940984084a787a390a3a983a073a471a051a341) = box27686_15_gram960_run0 :=
  box27686_15_gram960_run0_eq

def box27686_15_gram960 : Tree 12 := .close 15 0xa09490a3a983a341a490a940984084a787a390a3a983a073a471a051a341
private theorem box27686_15_gram960_checked : box27686_15_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram959_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram960_run (by decide +kernel)

private def box27686_15_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram959_right.bind (run row27686Orientation.signs 32 0x98b696a598a395a3a98398735371a621862182a0a94082a761a5a37587a375a390a380a387938193a9839873a2732173a0735371a341a62132a021a0a94098409740914084a791a561a5a675a37587a390a370a3a9839573a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram961_run0 : Option (Grid 12) := box27686_15_gram961_run0Rows.map Grid.ofRows
private theorem box27686_15_gram961_run0_eq : (box27686_15_gram959_right.bind (run row27686Orientation.signs 32 0x98b696a598a395a3a98398735371a621862182a0a94082a761a5a37587a375a390a380a387938193a9839873a2732173a0735371a341a62132a021a0a94098409740914084a791a561a5a675a37587a390a370a3a9839573a273a07375a1a471a051a341)) = box27686_15_gram961_run0 := by decide +kernel

private def box27686_15_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram961_run0.bind (run row27686Orientation.signs 18 0x98b696a598a395a3a98398735371a621862182a0a94082a761a5a37587a375a390a380a3))).map Grid.toRows)
private def box27686_15_gram961_run32 : Option (Grid 12) := box27686_15_gram961_run32Rows.map Grid.ofRows
private theorem box27686_15_gram961_run32_eq : (box27686_15_gram961_run0.bind (run row27686Orientation.signs 18 0x98b696a598a395a3a98398735371a621862182a0a94082a761a5a37587a375a390a380a3)) = box27686_15_gram961_run32 := by decide +kernel

private theorem box27686_15_gram961_run : box27686_15_gram959_right.bind (run row27686Orientation.signs 50 0x98b696a598a395a3a98398735371a621862182a0a94082a761a5a37587a375a390a380a387938193a9839873a2732173a0735371a341a62132a021a0a94098409740914084a791a561a5a675a37587a390a370a3a9839573a273a07375a1a471a051a341) = box27686_15_gram961_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b696a598a395a3a98398735371a621862182a0a94082a761a5a37587a375a390a380a387938193a9839873a2732173a0735371a341a62132a021a0a94098409740914084a791a561a5a675a37587a390a370a3a9839573a273a07375a1a471a051a341 box27686_15_gram961_run0_eq (box27686_15_gram961_run32_eq)

def box27686_15_gram961 : Tree 12 := .close 50 0x98b696a598a395a3a98398735371a621862182a0a94082a761a5a37587a375a390a380a387938193a9839873a2732173a0735371a341a62132a021a0a94098409740914084a791a561a5a675a37587a390a370a3a9839573a273a07375a1a471a051a341
private theorem box27686_15_gram961_checked : box27686_15_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram959_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram961_run (by decide +kernel)

def box27686_15_gram959 : Tree 12 := .split 16 0x3270a9409840974084a787a38493537140312173a073807375a1a47143717031 1 10 (148913746987458) box27686_15_gram960 box27686_15_gram961
private theorem box27686_15_gram959_checked : box27686_15_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram957_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram959_run box27686_15_gram959_left_eq box27686_15_gram959_right_eq box27686_15_gram960_checked box27686_15_gram961_checked

def box27686_15_gram957 : Tree 12 := .split 1 0x7531 1 7 (-102650048262245) box27686_15_gram958 box27686_15_gram959
private theorem box27686_15_gram957_checked : box27686_15_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram951_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram957_run box27686_15_gram957_left_eq box27686_15_gram957_right_eq box27686_15_gram958_checked box27686_15_gram959_checked

def box27686_15_gram951 : Tree 12 := .split 2 0xa051a341 3 7 (51371721832347) box27686_15_gram952 box27686_15_gram957
private theorem box27686_15_gram951_checked : box27686_15_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram943_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram951_run box27686_15_gram951_left_eq box27686_15_gram951_right_eq box27686_15_gram952_checked box27686_15_gram957_checked

def box27686_15_gram943 : Tree 12 := .split 11 0x43714351a941974195419173507375a1a47154717031 1 10 (137347822306155) box27686_15_gram944 box27686_15_gram951
theorem box27686_15_gram943_checked : box27686_15_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram942_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram943_run box27686_15_gram943_left_eq box27686_15_gram943_right_eq box27686_15_gram944_checked box27686_15_gram951_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
