module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram943_left.bind (run row27686Orientation.signs 5 0x4351a941a47154717031))).map Grid.toRows)
private def box27686_16_gram944_run0 : Option (Grid 12) := box27686_16_gram944_run0Rows.map Grid.ofRows
private theorem box27686_16_gram944_run0_eq : (box27686_16_gram943_left.bind (run row27686Orientation.signs 5 0x4351a941a47154717031)) = box27686_16_gram944_run0 := by decide +kernel

private theorem box27686_16_gram944_run : box27686_16_gram943_left.bind (run row27686Orientation.signs 5 0x4351a941a47154717031) = box27686_16_gram944_run0 :=
  box27686_16_gram944_run0_eq

private def box27686_16_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram944_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram944_left : Option (Grid 12) := box27686_16_gram944_leftRows.map Grid.ofRows
private theorem box27686_16_gram944_left_eq : splitChild? row27686Orientation.signs box27686_16_gram944_run0 0 0 1 10 (137666693116435) false = box27686_16_gram944_left := by decide +kernel

private def box27686_16_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram944_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram944_right : Option (Grid 12) := box27686_16_gram944_rightRows.map Grid.ofRows
private theorem box27686_16_gram944_right_eq : splitChild? row27686Orientation.signs box27686_16_gram944_run0 0 0 1 10 (137666693116435) true = box27686_16_gram944_right := by decide +kernel

private def box27686_16_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram944_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_16_gram945_run0 : Option (Grid 12) := box27686_16_gram945_run0Rows.map Grid.ofRows
private theorem box27686_16_gram945_run0_eq : (box27686_16_gram944_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_16_gram945_run0 := by decide +kernel

private theorem box27686_16_gram945_run : box27686_16_gram944_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_16_gram945_run0 :=
  box27686_16_gram945_run0_eq

private def box27686_16_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram945_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram945_left : Option (Grid 12) := box27686_16_gram945_leftRows.map Grid.ofRows
private theorem box27686_16_gram945_left_eq : splitChild? row27686Orientation.signs box27686_16_gram945_run0 0 0 3 7 (27866141072741) false = box27686_16_gram945_left := by decide +kernel

private def box27686_16_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram945_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram945_right : Option (Grid 12) := box27686_16_gram945_rightRows.map Grid.ofRows
private theorem box27686_16_gram945_right_eq : splitChild? row27686Orientation.signs box27686_16_gram945_run0 0 0 3 7 (27866141072741) true = box27686_16_gram945_right := by decide +kernel

private def box27686_16_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram945_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_16_gram946_run0 : Option (Grid 12) := box27686_16_gram946_run0Rows.map Grid.ofRows
private theorem box27686_16_gram946_run0_eq : (box27686_16_gram945_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_16_gram946_run0 := by decide +kernel

private theorem box27686_16_gram946_run : box27686_16_gram945_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_16_gram946_run0 :=
  box27686_16_gram946_run0_eq

private def box27686_16_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram946_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram946_left : Option (Grid 12) := box27686_16_gram946_leftRows.map Grid.ofRows
private theorem box27686_16_gram946_left_eq : splitChild? row27686Orientation.signs box27686_16_gram946_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram946_left := by decide +kernel

private def box27686_16_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram946_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram946_right : Option (Grid 12) := box27686_16_gram946_rightRows.map Grid.ofRows
private theorem box27686_16_gram946_right_eq : splitChild? row27686Orientation.signs box27686_16_gram946_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram946_right := by decide +kernel

private def box27686_16_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram946_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9839873a073907380739871a341974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_16_gram947_run0 : Option (Grid 12) := box27686_16_gram947_run0Rows.map Grid.ofRows
private theorem box27686_16_gram947_run0_eq : (box27686_16_gram946_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9839873a073907380739871a341974087a39143a471a371437197417031)) = box27686_16_gram947_run0 := by decide +kernel

private theorem box27686_16_gram947_run : box27686_16_gram946_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9839873a073907380739871a341974087a39143a471a371437197417031) = box27686_16_gram947_run0 :=
  box27686_16_gram947_run0_eq

def box27686_16_gram947 : Tree 12 := .close 18 0xa094a0848493a9839873a073907380739871a341974087a39143a471a371437197417031
private theorem box27686_16_gram947_checked : box27686_16_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram946_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram947_run (by decide +kernel)

private def box27686_16_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram946_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b398b19884a7b265917498a387a3b2a3a9839783b573a2738173ba81b7818741a341a490a940b198b794a08487a3b193817390738073a0918471a341a490a9409140b398917487938493a983978398739740981087a35273a07380735371a3414031327087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_16_gram948_run0 : Option (Grid 12) := box27686_16_gram948_run0Rows.map Grid.ofRows
private theorem box27686_16_gram948_run0_eq : (box27686_16_gram946_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b398b19884a7b265917498a387a3b2a3a9839783b573a2738173ba81b7818741a341a490a940b198b794a08487a3b193817390738073a0918471a341a490a9409140b398917487938493a983978398739740981087a35273a07380735371a3414031327087a3914375a1a471a371437197417031)) = box27686_16_gram948_run0 := by decide +kernel

private def box27686_16_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram948_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b398b19884a7b265917498a387a3b2a3a9839783b573a2738173ba81b7818741a341a490a940b198b794a08487a3b19381739073))).map Grid.toRows)
private def box27686_16_gram948_run32 : Option (Grid 12) := box27686_16_gram948_run32Rows.map Grid.ofRows
private theorem box27686_16_gram948_run32_eq : (box27686_16_gram948_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b398b19884a7b265917498a387a3b2a3a9839783b573a2738173ba81b7818741a341a490a940b198b794a08487a3b19381739073)) = box27686_16_gram948_run32 := by decide +kernel

private def box27686_16_gram948_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram948_run32.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_16_gram948_run64 : Option (Grid 12) := box27686_16_gram948_run64Rows.map Grid.ofRows
private theorem box27686_16_gram948_run64_eq : (box27686_16_gram948_run32.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_16_gram948_run64 := by decide +kernel

private theorem box27686_16_gram948_run : box27686_16_gram946_right.bind (run row27686Orientation.signs 65 0x52b6b573b273b732b7818741b7a8b398b19884a7b265917498a387a3b2a3a9839783b573a2738173ba81b7818741a341a490a940b198b794a08487a3b193817390738073a0918471a341a490a9409140b398917487938493a983978398739740981087a35273a07380735371a3414031327087a3914375a1a471a371437197417031) = box27686_16_gram948_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x52b6b573b273b732b7818741b7a8b398b19884a7b265917498a387a3b2a3a9839783b573a2738173ba81b7818741a341a490a940b198b794a08487a3b193817390738073a0918471a341a490a9409140b398917487938493a983978398739740981087a35273a07380735371a3414031327087a3914375a1a471a371437197417031 box27686_16_gram948_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x52b6b573b273b732b7818741b7a8b398b19884a7b265917498a387a3b2a3a9839783b573a2738173ba81b7818741a341a490a940b198b794a08487a3b19381739073 box27686_16_gram948_run32_eq (box27686_16_gram948_run64_eq))

def box27686_16_gram948 : Tree 12 := .close 65 0x52b6b573b273b732b7818741b7a8b398b19884a7b265917498a387a3b2a3a9839783b573a2738173ba81b7818741a341a490a940b198b794a08487a3b193817390738073a0918471a341a490a9409140b398917487938493a983978398739740981087a35273a07380735371a3414031327087a3914375a1a471a371437197417031
private theorem box27686_16_gram948_checked : box27686_16_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram946_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram948_run (by decide +kernel)

def box27686_16_gram946 : Tree 12 := .split 3 0x403191434371 1 7 (-103035995500933) box27686_16_gram947 box27686_16_gram948
private theorem box27686_16_gram946_checked : box27686_16_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram945_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram946_run box27686_16_gram946_left_eq box27686_16_gram946_right_eq box27686_16_gram947_checked box27686_16_gram948_checked

private def box27686_16_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram945_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371))).map Grid.toRows)
private def box27686_16_gram949_run0 : Option (Grid 12) := box27686_16_gram949_run0Rows.map Grid.ofRows
private theorem box27686_16_gram949_run0_eq : (box27686_16_gram945_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371)) = box27686_16_gram949_run0 := by decide +kernel

private theorem box27686_16_gram949_run : box27686_16_gram945_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371) = box27686_16_gram949_run0 :=
  box27686_16_gram949_run0_eq

private def box27686_16_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram949_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram949_left : Option (Grid 12) := box27686_16_gram949_leftRows.map Grid.ofRows
private theorem box27686_16_gram949_left_eq : splitChild? row27686Orientation.signs box27686_16_gram949_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram949_left := by decide +kernel

private def box27686_16_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram949_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram949_right : Option (Grid 12) := box27686_16_gram949_rightRows.map Grid.ofRows
private theorem box27686_16_gram949_right_eq : splitChild? row27686Orientation.signs box27686_16_gram949_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram949_right := by decide +kernel

private def box27686_16_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram949_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram950_run0 : Option (Grid 12) := box27686_16_gram950_run0Rows.map Grid.ofRows
private theorem box27686_16_gram950_run0_eq : (box27686_16_gram949_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031)) = box27686_16_gram950_run0 := by decide +kernel

private theorem box27686_16_gram950_run : box27686_16_gram949_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031) = box27686_16_gram950_run0 :=
  box27686_16_gram950_run0_eq

def box27686_16_gram950 : Tree 12 := .close 12 0xa094a983a3414031981080a3a0739143a471a37143717031
private theorem box27686_16_gram950_checked : box27686_16_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram949_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram950_run (by decide +kernel)

private def box27686_16_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram949_right.bind (run row27686Orientation.signs 22 0x93a8a39898a3a341a490a940a0848493a9839873a07380739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram951_run0 : Option (Grid 12) := box27686_16_gram951_run0Rows.map Grid.ofRows
private theorem box27686_16_gram951_run0_eq : (box27686_16_gram949_right.bind (run row27686Orientation.signs 22 0x93a8a39898a3a341a490a940a0848493a9839873a07380739871a3414031974087a39143a471a37143717031)) = box27686_16_gram951_run0 := by decide +kernel

private theorem box27686_16_gram951_run : box27686_16_gram949_right.bind (run row27686Orientation.signs 22 0x93a8a39898a3a341a490a940a0848493a9839873a07380739871a3414031974087a39143a471a37143717031) = box27686_16_gram951_run0 :=
  box27686_16_gram951_run0_eq

def box27686_16_gram951 : Tree 12 := .close 22 0x93a8a39898a3a341a490a940a0848493a9839873a07380739871a3414031974087a39143a471a37143717031
private theorem box27686_16_gram951_checked : box27686_16_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram949_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram951_run (by decide +kernel)

def box27686_16_gram949 : Tree 12 := .split 5 0xa3419731403191434371 1 7 (-103035995500933) box27686_16_gram950 box27686_16_gram951
private theorem box27686_16_gram949_checked : box27686_16_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram945_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram949_run box27686_16_gram949_left_eq box27686_16_gram949_right_eq box27686_16_gram950_checked box27686_16_gram951_checked

def box27686_16_gram945 : Tree 12 := .split 3 0xa051507375a1 3 7 (27866141072741) box27686_16_gram946 box27686_16_gram949
private theorem box27686_16_gram945_checked : box27686_16_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram944_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram945_run box27686_16_gram945_left_eq box27686_16_gram945_right_eq box27686_16_gram946_checked box27686_16_gram949_checked

private def box27686_16_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram944_right.bind (run row27686Orientation.signs 4 0xa05195415073a471))).map Grid.toRows)
private def box27686_16_gram952_run0 : Option (Grid 12) := box27686_16_gram952_run0Rows.map Grid.ofRows
private theorem box27686_16_gram952_run0_eq : (box27686_16_gram944_right.bind (run row27686Orientation.signs 4 0xa05195415073a471)) = box27686_16_gram952_run0 := by decide +kernel

private theorem box27686_16_gram952_run : box27686_16_gram944_right.bind (run row27686Orientation.signs 4 0xa05195415073a471) = box27686_16_gram952_run0 :=
  box27686_16_gram952_run0_eq

private def box27686_16_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram952_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram952_left : Option (Grid 12) := box27686_16_gram952_leftRows.map Grid.ofRows
private theorem box27686_16_gram952_left_eq : splitChild? row27686Orientation.signs box27686_16_gram952_run0 0 0 3 7 (27866141072741) false = box27686_16_gram952_left := by decide +kernel

private def box27686_16_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram952_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram952_right : Option (Grid 12) := box27686_16_gram952_rightRows.map Grid.ofRows
private theorem box27686_16_gram952_right_eq : splitChild? row27686Orientation.signs box27686_16_gram952_run0 0 0 3 7 (27866141072741) true = box27686_16_gram952_right := by decide +kernel

private def box27686_16_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram952_left.bind (run row27686Orientation.signs 5 0x4031a940507343717031))).map Grid.toRows)
private def box27686_16_gram953_run0 : Option (Grid 12) := box27686_16_gram953_run0Rows.map Grid.ofRows
private theorem box27686_16_gram953_run0_eq : (box27686_16_gram952_left.bind (run row27686Orientation.signs 5 0x4031a940507343717031)) = box27686_16_gram953_run0 := by decide +kernel

private theorem box27686_16_gram953_run : box27686_16_gram952_left.bind (run row27686Orientation.signs 5 0x4031a940507343717031) = box27686_16_gram953_run0 :=
  box27686_16_gram953_run0_eq

private def box27686_16_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram953_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram953_left : Option (Grid 12) := box27686_16_gram953_leftRows.map Grid.ofRows
private theorem box27686_16_gram953_left_eq : splitChild? row27686Orientation.signs box27686_16_gram953_run0 0 0 1 10 (149210258988269) false = box27686_16_gram953_left := by decide +kernel

private def box27686_16_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram953_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram953_right : Option (Grid 12) := box27686_16_gram953_rightRows.map Grid.ofRows
private theorem box27686_16_gram953_right_eq : splitChild? row27686Orientation.signs box27686_16_gram953_run0 0 0 1 10 (149210258988269) true = box27686_16_gram953_right := by decide +kernel

private def box27686_16_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram953_left.bind (run row27686Orientation.signs 18 0x849398408493984084939840849398408493807384a798a387a3a940a073a471a051a341))).map Grid.toRows)
private def box27686_16_gram954_run0 : Option (Grid 12) := box27686_16_gram954_run0Rows.map Grid.ofRows
private theorem box27686_16_gram954_run0_eq : (box27686_16_gram953_left.bind (run row27686Orientation.signs 18 0x849398408493984084939840849398408493807384a798a387a3a940a073a471a051a341)) = box27686_16_gram954_run0 := by decide +kernel

private theorem box27686_16_gram954_run : box27686_16_gram953_left.bind (run row27686Orientation.signs 18 0x849398408493984084939840849398408493807384a798a387a3a940a073a471a051a341) = box27686_16_gram954_run0 :=
  box27686_16_gram954_run0_eq

private def box27686_16_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram954_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram954_left : Option (Grid 12) := box27686_16_gram954_leftRows.map Grid.ofRows
private theorem box27686_16_gram954_left_eq : splitChild? row27686Orientation.signs box27686_16_gram954_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram954_left := by decide +kernel

private def box27686_16_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram954_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram954_right : Option (Grid 12) := box27686_16_gram954_rightRows.map Grid.ofRows
private theorem box27686_16_gram954_right_eq : splitChild? row27686Orientation.signs box27686_16_gram954_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram954_right := by decide +kernel

private def box27686_16_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram954_left.bind (run row27686Orientation.signs 20 0xa09490a3a983a073a341403198a0a940984084a787a38493a983a0738073a471a371437170319840))).map Grid.toRows)
private def box27686_16_gram955_run0 : Option (Grid 12) := box27686_16_gram955_run0Rows.map Grid.ofRows
private theorem box27686_16_gram955_run0_eq : (box27686_16_gram954_left.bind (run row27686Orientation.signs 20 0xa09490a3a983a073a341403198a0a940984084a787a38493a983a0738073a471a371437170319840)) = box27686_16_gram955_run0 := by decide +kernel

private theorem box27686_16_gram955_run : box27686_16_gram954_left.bind (run row27686Orientation.signs 20 0xa09490a3a983a073a341403198a0a940984084a787a38493a983a0738073a471a371437170319840) = box27686_16_gram955_run0 :=
  box27686_16_gram955_run0_eq

def box27686_16_gram955 : Tree 12 := .close 20 0xa09490a3a983a073a341403198a0a940984084a787a38493a983a0738073a471a371437170319840
private theorem box27686_16_gram955_checked : box27686_16_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram954_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram955_run (by decide +kernel)

private def box27686_16_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram954_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a273b792a34192a0a4909740b3a9b398b79497a392a390a3a9839873a9409840974097a387a390a380a3a983a273927352732173a073a051a34140313270a940984084a7507375a1a47143717031))).map Grid.toRows)
private def box27686_16_gram956_run0 : Option (Grid 12) := box27686_16_gram956_run0Rows.map Grid.ofRows
private theorem box27686_16_gram956_run0_eq : (box27686_16_gram954_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a273b792a34192a0a4909740b3a9b398b79497a392a390a3a9839873a9409840974097a387a390a380a3a983a273927352732173a073a051a34140313270a940984084a7507375a1a47143717031)) = box27686_16_gram956_run0 := by decide +kernel

private def box27686_16_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram956_run0.bind (run row27686Orientation.signs 12 0xa15252b6b2a3ba83b573a273b792a34192a0a4909740b3a9))).map Grid.toRows)
private def box27686_16_gram956_run32 : Option (Grid 12) := box27686_16_gram956_run32Rows.map Grid.ofRows
private theorem box27686_16_gram956_run32_eq : (box27686_16_gram956_run0.bind (run row27686Orientation.signs 12 0xa15252b6b2a3ba83b573a273b792a34192a0a4909740b3a9)) = box27686_16_gram956_run32 := by decide +kernel

private theorem box27686_16_gram956_run : box27686_16_gram954_right.bind (run row27686Orientation.signs 44 0xa15252b6b2a3ba83b573a273b792a34192a0a4909740b3a9b398b79497a392a390a3a9839873a9409840974097a387a390a380a3a983a273927352732173a073a051a34140313270a940984084a7507375a1a47143717031) = box27686_16_gram956_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa15252b6b2a3ba83b573a273b792a34192a0a4909740b3a9b398b79497a392a390a3a9839873a9409840974097a387a390a380a3a983a273927352732173a073a051a34140313270a940984084a7507375a1a47143717031 box27686_16_gram956_run0_eq (box27686_16_gram956_run32_eq)

def box27686_16_gram956 : Tree 12 := .close 44 0xa15252b6b2a3ba83b573a273b792a34192a0a4909740b3a9b398b79497a392a390a3a9839873a9409840974097a387a390a380a3a983a273927352732173a073a051a34140313270a940984084a7507375a1a47143717031
private theorem box27686_16_gram956_checked : box27686_16_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram954_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram956_run (by decide +kernel)

def box27686_16_gram954 : Tree 12 := .split 18 0x849398408493984084939840849398408493807384a798a387a3a940a073a471a051a341 1 7 (-103035995500933) box27686_16_gram955 box27686_16_gram956
private theorem box27686_16_gram954_checked : box27686_16_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram953_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram954_run box27686_16_gram954_left_eq box27686_16_gram954_right_eq box27686_16_gram955_checked box27686_16_gram956_checked

private def box27686_16_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram953_right.bind (run row27686Orientation.signs 7 0x84a798a387a3a34197a3a471a341))).map Grid.toRows)
private def box27686_16_gram957_run0 : Option (Grid 12) := box27686_16_gram957_run0Rows.map Grid.ofRows
private theorem box27686_16_gram957_run0_eq : (box27686_16_gram953_right.bind (run row27686Orientation.signs 7 0x84a798a387a3a34197a3a471a341)) = box27686_16_gram957_run0 := by decide +kernel

private theorem box27686_16_gram957_run : box27686_16_gram953_right.bind (run row27686Orientation.signs 7 0x84a798a387a3a34197a3a471a341) = box27686_16_gram957_run0 :=
  box27686_16_gram957_run0_eq

private def box27686_16_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram957_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram957_left : Option (Grid 12) := box27686_16_gram957_leftRows.map Grid.ofRows
private theorem box27686_16_gram957_left_eq : splitChild? row27686Orientation.signs box27686_16_gram957_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram957_left := by decide +kernel

private def box27686_16_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram957_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram957_right : Option (Grid 12) := box27686_16_gram957_rightRows.map Grid.ofRows
private theorem box27686_16_gram957_right_eq : splitChild? row27686Orientation.signs box27686_16_gram957_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram957_right := by decide +kernel

private def box27686_16_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram957_left.bind (run row27686Orientation.signs 32 0x98b696a586b996b895b696a59671a621862161a5b573a273827376a2a62161a58193b783a621a9409140b39861a590a3879398732173a62132a09573a2739173217332a0a27332a0a9409740b79487a3a983a2735371a051a34140313270984061a5a67584938073507375a1a471847143717031))).map Grid.toRows)
private def box27686_16_gram958_run0 : Option (Grid 12) := box27686_16_gram958_run0Rows.map Grid.ofRows
private theorem box27686_16_gram958_run0_eq : (box27686_16_gram957_left.bind (run row27686Orientation.signs 32 0x98b696a586b996b895b696a59671a621862161a5b573a273827376a2a62161a58193b783a621a9409140b39861a590a3879398732173a62132a09573a2739173217332a0a27332a0a9409740b79487a3a983a2735371a051a34140313270984061a5a67584938073507375a1a471847143717031)) = box27686_16_gram958_run0 := by decide +kernel

private def box27686_16_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram958_run0.bind (run row27686Orientation.signs 26 0x98b696a586b996b895b696a59671a621862161a5b573a273827376a2a62161a58193b783a621a9409140b39861a590a387939873))).map Grid.toRows)
private def box27686_16_gram958_run32 : Option (Grid 12) := box27686_16_gram958_run32Rows.map Grid.ofRows
private theorem box27686_16_gram958_run32_eq : (box27686_16_gram958_run0.bind (run row27686Orientation.signs 26 0x98b696a586b996b895b696a59671a621862161a5b573a273827376a2a62161a58193b783a621a9409140b39861a590a387939873)) = box27686_16_gram958_run32 := by decide +kernel

private theorem box27686_16_gram958_run : box27686_16_gram957_left.bind (run row27686Orientation.signs 58 0x98b696a586b996b895b696a59671a621862161a5b573a273827376a2a62161a58193b783a621a9409140b39861a590a3879398732173a62132a09573a2739173217332a0a27332a0a9409740b79487a3a983a2735371a051a34140313270984061a5a67584938073507375a1a471847143717031) = box27686_16_gram958_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x98b696a586b996b895b696a59671a621862161a5b573a273827376a2a62161a58193b783a621a9409140b39861a590a3879398732173a62132a09573a2739173217332a0a27332a0a9409740b79487a3a983a2735371a051a34140313270984061a5a67584938073507375a1a471847143717031 box27686_16_gram958_run0_eq (box27686_16_gram958_run32_eq)

def box27686_16_gram958 : Tree 12 := .close 58 0x98b696a586b996b895b696a59671a621862161a5b573a273827376a2a62161a58193b783a621a9409140b39861a590a3879398732173a62132a09573a2739173217332a0a27332a0a9409740b79487a3a983a2735371a051a34140313270984061a5a67584938073507375a1a471847143717031
private theorem box27686_16_gram958_checked : box27686_16_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram958_run (by decide +kernel)

private def box27686_16_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram957_right.bind (run row27686Orientation.signs 13 0xa3414031984061a5a6758493807375a1a4718471637143717031))).map Grid.toRows)
private def box27686_16_gram959_run0 : Option (Grid 12) := box27686_16_gram959_run0Rows.map Grid.ofRows
private theorem box27686_16_gram959_run0_eq : (box27686_16_gram957_right.bind (run row27686Orientation.signs 13 0xa3414031984061a5a6758493807375a1a4718471637143717031)) = box27686_16_gram959_run0 := by decide +kernel

private theorem box27686_16_gram959_run : box27686_16_gram957_right.bind (run row27686Orientation.signs 13 0xa3414031984061a5a6758493807375a1a4718471637143717031) = box27686_16_gram959_run0 :=
  box27686_16_gram959_run0_eq

private def box27686_16_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram959_run0 0 0 3 7 (21897409496918) false).map Grid.toRows)
private def box27686_16_gram959_left : Option (Grid 12) := box27686_16_gram959_leftRows.map Grid.ofRows
private theorem box27686_16_gram959_left_eq : splitChild? row27686Orientation.signs box27686_16_gram959_run0 0 0 3 7 (21897409496918) false = box27686_16_gram959_left := by decide +kernel

private def box27686_16_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram959_run0 0 0 3 7 (21897409496918) true).map Grid.toRows)
private def box27686_16_gram959_right : Option (Grid 12) := box27686_16_gram959_rightRows.map Grid.ofRows
private theorem box27686_16_gram959_right_eq : splitChild? row27686Orientation.signs box27686_16_gram959_run0 0 0 3 7 (21897409496918) true = box27686_16_gram959_right := by decide +kernel

private def box27686_16_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram959_left.bind (run row27686Orientation.signs 32 0x97617621974096b898b661a5987396739173907376a29671a651a62186216321974061a5827391738173907376a2a62161a587a387939873a27321736372a3414031a6213270974087a3a2732173437170313270))).map Grid.toRows)
private def box27686_16_gram960_run0 : Option (Grid 12) := box27686_16_gram960_run0Rows.map Grid.ofRows
private theorem box27686_16_gram960_run0_eq : (box27686_16_gram959_left.bind (run row27686Orientation.signs 32 0x97617621974096b898b661a5987396739173907376a29671a651a62186216321974061a5827391738173907376a2a62161a587a387939873a27321736372a3414031a6213270974087a3a2732173437170313270)) = box27686_16_gram960_run0 := by decide +kernel

private def box27686_16_gram960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram960_run0.bind (run row27686Orientation.signs 10 0x97617621974096b898b661a59873967391739073))).map Grid.toRows)
private def box27686_16_gram960_run32 : Option (Grid 12) := box27686_16_gram960_run32Rows.map Grid.ofRows
private theorem box27686_16_gram960_run32_eq : (box27686_16_gram960_run0.bind (run row27686Orientation.signs 10 0x97617621974096b898b661a59873967391739073)) = box27686_16_gram960_run32 := by decide +kernel

private theorem box27686_16_gram960_run : box27686_16_gram959_left.bind (run row27686Orientation.signs 42 0x97617621974096b898b661a5987396739173907376a29671a651a62186216321974061a5827391738173907376a2a62161a587a387939873a27321736372a3414031a6213270974087a3a2732173437170313270) = box27686_16_gram960_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x97617621974096b898b661a5987396739173907376a29671a651a62186216321974061a5827391738173907376a2a62161a587a387939873a27321736372a3414031a6213270974087a3a2732173437170313270 box27686_16_gram960_run0_eq (box27686_16_gram960_run32_eq)

def box27686_16_gram960 : Tree 12 := .close 42 0x97617621974096b898b661a5987396739173907376a29671a651a62186216321974061a5827391738173907376a2a62161a587a387939873a27321736372a3414031a6213270974087a3a2732173437170313270
private theorem box27686_16_gram960_checked : box27686_16_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram959_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram960_run (by decide +kernel)

private def box27686_16_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram959_right.bind (run row27686Orientation.signs 31 0x96b898b698739671862176219740914061a5827391738173907376a2a621974061a587a387939873a27321734031a62132709740a2732173437170313270))).map Grid.toRows)
private def box27686_16_gram961_run0 : Option (Grid 12) := box27686_16_gram961_run0Rows.map Grid.ofRows
private theorem box27686_16_gram961_run0_eq : (box27686_16_gram959_right.bind (run row27686Orientation.signs 31 0x96b898b698739671862176219740914061a5827391738173907376a2a621974061a587a387939873a27321734031a62132709740a2732173437170313270)) = box27686_16_gram961_run0 := by decide +kernel

private theorem box27686_16_gram961_run : box27686_16_gram959_right.bind (run row27686Orientation.signs 31 0x96b898b698739671862176219740914061a5827391738173907376a2a621974061a587a387939873a27321734031a62132709740a2732173437170313270) = box27686_16_gram961_run0 :=
  box27686_16_gram961_run0_eq

def box27686_16_gram961 : Tree 12 := .close 31 0x96b898b698739671862176219740914061a5827391738173907376a2a621974061a587a387939873a27321734031a62132709740a2732173437170313270
private theorem box27686_16_gram961_checked : box27686_16_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram959_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram961_run (by decide +kernel)

def box27686_16_gram959 : Tree 12 := .split 13 0xa3414031984061a5a6758493807375a1a4718471637143717031 3 7 (21897409496918) box27686_16_gram960 box27686_16_gram961
private theorem box27686_16_gram959_checked : box27686_16_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram957_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram959_run box27686_16_gram959_left_eq box27686_16_gram959_right_eq box27686_16_gram960_checked box27686_16_gram961_checked

def box27686_16_gram957 : Tree 12 := .split 7 0x84a798a387a3a34197a3a471a341 1 7 (-103035995500933) box27686_16_gram958 box27686_16_gram959
private theorem box27686_16_gram957_checked : box27686_16_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram953_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram957_run box27686_16_gram957_left_eq box27686_16_gram957_right_eq box27686_16_gram958_checked box27686_16_gram959_checked

def box27686_16_gram953 : Tree 12 := .split 5 0x4031a940507343717031 1 10 (149210258988269) box27686_16_gram954 box27686_16_gram957
private theorem box27686_16_gram953_checked : box27686_16_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram952_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram953_run box27686_16_gram953_left_eq box27686_16_gram953_right_eq box27686_16_gram954_checked box27686_16_gram957_checked

private def box27686_16_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram952_right.bind (run row27686Orientation.signs 11 0x98a3a940a0739741a341403192309173507343717031))).map Grid.toRows)
private def box27686_16_gram962_run0 : Option (Grid 12) := box27686_16_gram962_run0Rows.map Grid.ofRows
private theorem box27686_16_gram962_run0_eq : (box27686_16_gram952_right.bind (run row27686Orientation.signs 11 0x98a3a940a0739741a341403192309173507343717031)) = box27686_16_gram962_run0 := by decide +kernel

private theorem box27686_16_gram962_run : box27686_16_gram952_right.bind (run row27686Orientation.signs 11 0x98a3a940a0739741a341403192309173507343717031) = box27686_16_gram962_run0 :=
  box27686_16_gram962_run0_eq

private def box27686_16_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram962_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram962_left : Option (Grid 12) := box27686_16_gram962_leftRows.map Grid.ofRows
private theorem box27686_16_gram962_left_eq : splitChild? row27686Orientation.signs box27686_16_gram962_run0 0 0 1 10 (149210258988269) false = box27686_16_gram962_left := by decide +kernel

private def box27686_16_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram962_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram962_right : Option (Grid 12) := box27686_16_gram962_rightRows.map Grid.ofRows
private theorem box27686_16_gram962_right_eq : splitChild? row27686Orientation.signs box27686_16_gram962_run0 0 0 1 10 (149210258988269) true = box27686_16_gram962_right := by decide +kernel

private def box27686_16_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram962_left.bind (run row27686Orientation.signs 17 0x984084a790a38493a983a940984087a38493a0738073a34184a787a3a471a051a341))).map Grid.toRows)
private def box27686_16_gram963_run0 : Option (Grid 12) := box27686_16_gram963_run0Rows.map Grid.ofRows
private theorem box27686_16_gram963_run0_eq : (box27686_16_gram962_left.bind (run row27686Orientation.signs 17 0x984084a790a38493a983a940984087a38493a0738073a34184a787a3a471a051a341)) = box27686_16_gram963_run0 := by decide +kernel

private theorem box27686_16_gram963_run : box27686_16_gram962_left.bind (run row27686Orientation.signs 17 0x984084a790a38493a983a940984087a38493a0738073a34184a787a3a471a051a341) = box27686_16_gram963_run0 :=
  box27686_16_gram963_run0_eq

private def box27686_16_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram963_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram963_left : Option (Grid 12) := box27686_16_gram963_leftRows.map Grid.ofRows
private theorem box27686_16_gram963_left_eq : splitChild? row27686Orientation.signs box27686_16_gram963_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram963_left := by decide +kernel

private def box27686_16_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram963_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram963_right : Option (Grid 12) := box27686_16_gram963_rightRows.map Grid.ofRows
private theorem box27686_16_gram963_right_eq : splitChild? row27686Orientation.signs box27686_16_gram963_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram963_right := by decide +kernel

private def box27686_16_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram963_left.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a94090a3a983a0738073a471a37143717031a940))).map Grid.toRows)
private def box27686_16_gram964_run0 : Option (Grid 12) := box27686_16_gram964_run0Rows.map Grid.ofRows
private theorem box27686_16_gram964_run0_eq : (box27686_16_gram963_left.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a94090a3a983a0738073a471a37143717031a940)) = box27686_16_gram964_run0 := by decide +kernel

private theorem box27686_16_gram964_run : box27686_16_gram963_left.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a94090a3a983a0738073a471a37143717031a940) = box27686_16_gram964_run0 :=
  box27686_16_gram964_run0_eq

def box27686_16_gram964 : Tree 12 := .close 14 0xa983a34198a0a490a94090a3a983a0738073a471a37143717031a940
private theorem box27686_16_gram964_checked : box27686_16_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram963_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram964_run (by decide +kernel)

private def box27686_16_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram963_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b398b79497a392a3a9839873a273a34140313270a9409840974084a787a390a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram965_run0 : Option (Grid 12) := box27686_16_gram965_run0Rows.map Grid.ofRows
private theorem box27686_16_gram965_run0_eq : (box27686_16_gram963_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b398b79497a392a3a9839873a273a34140313270a9409840974084a787a390a3a07375a1a471a37143717031)) = box27686_16_gram965_run0 := by decide +kernel

private def box27686_16_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram965_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3ba83b573))).map Grid.toRows)
private def box27686_16_gram965_run32 : Option (Grid 12) := box27686_16_gram965_run32Rows.map Grid.ofRows
private theorem box27686_16_gram965_run32_eq : (box27686_16_gram965_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3ba83b573)) = box27686_16_gram965_run32 := by decide +kernel

private theorem box27686_16_gram965_run : box27686_16_gram963_right.bind (run row27686Orientation.signs 36 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b398b79497a392a3a9839873a273a34140313270a9409840974084a787a390a3a07375a1a471a37143717031) = box27686_16_gram965_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b398b79497a392a3a9839873a273a34140313270a9409840974084a787a390a3a07375a1a471a37143717031 box27686_16_gram965_run0_eq (box27686_16_gram965_run32_eq)

def box27686_16_gram965 : Tree 12 := .close 36 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b398b79497a392a3a9839873a273a34140313270a9409840974084a787a390a3a07375a1a471a37143717031
private theorem box27686_16_gram965_checked : box27686_16_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram963_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram965_run (by decide +kernel)

def box27686_16_gram963 : Tree 12 := .split 17 0x984084a790a38493a983a940984087a38493a0738073a34184a787a3a471a051a341 1 7 (-103035995500933) box27686_16_gram964 box27686_16_gram965
private theorem box27686_16_gram963_checked : box27686_16_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram962_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram963_run box27686_16_gram963_left_eq box27686_16_gram963_right_eq box27686_16_gram964_checked box27686_16_gram965_checked

private def box27686_16_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram962_right.bind (run row27686Orientation.signs 17 0xa27332a084a7a27332a0a27332a0a27332a087a3a273a34132a0a273a471a051a341))).map Grid.toRows)
private def box27686_16_gram966_run0 : Option (Grid 12) := box27686_16_gram966_run0Rows.map Grid.ofRows
private theorem box27686_16_gram966_run0_eq : (box27686_16_gram962_right.bind (run row27686Orientation.signs 17 0xa27332a084a7a27332a0a27332a0a27332a087a3a273a34132a0a273a471a051a341)) = box27686_16_gram966_run0 := by decide +kernel

private theorem box27686_16_gram966_run : box27686_16_gram962_right.bind (run row27686Orientation.signs 17 0xa27332a084a7a27332a0a27332a0a27332a087a3a273a34132a0a273a471a051a341) = box27686_16_gram966_run0 :=
  box27686_16_gram966_run0_eq

private def box27686_16_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram966_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram966_left : Option (Grid 12) := box27686_16_gram966_leftRows.map Grid.ofRows
private theorem box27686_16_gram966_left_eq : splitChild? row27686Orientation.signs box27686_16_gram966_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram966_left := by decide +kernel

private def box27686_16_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram966_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram966_right : Option (Grid 12) := box27686_16_gram966_rightRows.map Grid.ofRows
private theorem box27686_16_gram966_right_eq : splitChild? row27686Orientation.signs box27686_16_gram966_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram966_right := by decide +kernel

private def box27686_16_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram966_left.bind (run row27686Orientation.signs 32 0x529696a5a9839873957352735371a341a62192a032a0a490a9409840974061a5a67597a375a390a3a983a2735371a3414031a62132a0a940984084a761a52173a073807375a1a471437175317031))).map Grid.toRows)
private def box27686_16_gram967_run0 : Option (Grid 12) := box27686_16_gram967_run0Rows.map Grid.ofRows
private theorem box27686_16_gram967_run0_eq : (box27686_16_gram966_left.bind (run row27686Orientation.signs 32 0x529696a5a9839873957352735371a341a62192a032a0a490a9409840974061a5a67597a375a390a3a983a2735371a3414031a62132a0a940984084a761a52173a073807375a1a471437175317031)) = box27686_16_gram967_run0 := by decide +kernel

private def box27686_16_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram967_run0.bind (run row27686Orientation.signs 7 0x529696a5a9839873957352735371))).map Grid.toRows)
private def box27686_16_gram967_run32 : Option (Grid 12) := box27686_16_gram967_run32Rows.map Grid.ofRows
private theorem box27686_16_gram967_run32_eq : (box27686_16_gram967_run0.bind (run row27686Orientation.signs 7 0x529696a5a9839873957352735371)) = box27686_16_gram967_run32 := by decide +kernel

private theorem box27686_16_gram967_run : box27686_16_gram966_left.bind (run row27686Orientation.signs 39 0x529696a5a9839873957352735371a341a62192a032a0a490a9409840974061a5a67597a375a390a3a983a2735371a3414031a62132a0a940984084a761a52173a073807375a1a471437175317031) = box27686_16_gram967_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x529696a5a9839873957352735371a341a62192a032a0a490a9409840974061a5a67597a375a390a3a983a2735371a3414031a62132a0a940984084a761a52173a073807375a1a471437175317031 box27686_16_gram967_run0_eq (box27686_16_gram967_run32_eq)

def box27686_16_gram967 : Tree 12 := .close 39 0x529696a5a9839873957352735371a341a62192a032a0a490a9409840974061a5a67597a375a390a3a983a2735371a3414031a62132a0a940984084a761a52173a073807375a1a471437175317031
private theorem box27686_16_gram967_checked : box27686_16_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram966_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram967_run (by decide +kernel)

private def box27686_16_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram966_right.bind (run row27686Orientation.signs 32 0x7693967376929762769197619261632192a0914096b861a592a390a39671a651a6218621762132a061a581939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a073a341403132a0984061a5a6758493a273807375a1a471847163714371703132a0))).map Grid.toRows)
private def box27686_16_gram968_run0 : Option (Grid 12) := box27686_16_gram968_run0Rows.map Grid.ofRows
private theorem box27686_16_gram968_run0_eq : (box27686_16_gram966_right.bind (run row27686Orientation.signs 32 0x7693967376929762769197619261632192a0914096b861a592a390a39671a651a6218621762132a061a581939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a073a341403132a0984061a5a6758493a273807375a1a471847163714371703132a0)) = box27686_16_gram968_run0 := by decide +kernel

private def box27686_16_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram968_run0.bind (run row27686Orientation.signs 32 0x7693967376929762769197619261632192a0914096b861a592a390a39671a651a6218621762132a061a581939873a27382739173217376a2a62132a0a9409740))).map Grid.toRows)
private def box27686_16_gram968_run32 : Option (Grid 12) := box27686_16_gram968_run32Rows.map Grid.ofRows
private theorem box27686_16_gram968_run32_eq : (box27686_16_gram968_run0.bind (run row27686Orientation.signs 32 0x7693967376929762769197619261632192a0914096b861a592a390a39671a651a6218621762132a061a581939873a27382739173217376a2a62132a0a9409740)) = box27686_16_gram968_run32 := by decide +kernel

private theorem box27686_16_gram968_run : box27686_16_gram966_right.bind (run row27686Orientation.signs 64 0x7693967376929762769197619261632192a0914096b861a592a390a39671a651a6218621762132a061a581939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a073a341403132a0984061a5a6758493a273807375a1a471847163714371703132a0) = box27686_16_gram968_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x7693967376929762769197619261632192a0914096b861a592a390a39671a651a6218621762132a061a581939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a073a341403132a0984061a5a6758493a273807375a1a471847163714371703132a0 box27686_16_gram968_run0_eq (box27686_16_gram968_run32_eq)

def box27686_16_gram968 : Tree 12 := .close 64 0x7693967376929762769197619261632192a0914096b861a592a390a39671a651a6218621762132a061a581939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a073a341403132a0984061a5a6758493a273807375a1a471847163714371703132a0
private theorem box27686_16_gram968_checked : box27686_16_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram966_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram968_run (by decide +kernel)

def box27686_16_gram966 : Tree 12 := .split 17 0xa27332a084a7a27332a0a27332a0a27332a087a3a273a34132a0a273a471a051a341 1 7 (-103035995500933) box27686_16_gram967 box27686_16_gram968
private theorem box27686_16_gram966_checked : box27686_16_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram962_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram966_run box27686_16_gram966_left_eq box27686_16_gram966_right_eq box27686_16_gram967_checked box27686_16_gram968_checked

def box27686_16_gram962 : Tree 12 := .split 11 0x98a3a940a0739741a341403192309173507343717031 1 10 (149210258988269) box27686_16_gram963 box27686_16_gram966
private theorem box27686_16_gram962_checked : box27686_16_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram952_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram962_run box27686_16_gram962_left_eq box27686_16_gram962_right_eq box27686_16_gram963_checked box27686_16_gram966_checked

def box27686_16_gram952 : Tree 12 := .split 4 0xa05195415073a471 3 7 (27866141072741) box27686_16_gram953 box27686_16_gram962
private theorem box27686_16_gram952_checked : box27686_16_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram944_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram952_run box27686_16_gram952_left_eq box27686_16_gram952_right_eq box27686_16_gram953_checked box27686_16_gram962_checked

def box27686_16_gram944 : Tree 12 := .split 5 0x4351a941a47154717031 1 10 (137666693116435) box27686_16_gram945 box27686_16_gram952
theorem box27686_16_gram944_checked : box27686_16_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram943_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram944_run box27686_16_gram944_left_eq box27686_16_gram944_right_eq box27686_16_gram945_checked box27686_16_gram952_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
