module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_12_gram73_run : box27029_12_gram65_right.bind (run row27029Orientation.signs 0 0x0) = box27029_12_gram65_right :=
  run_from_zero row27029Orientation.signs 0 box27029_12_gram65_right

private def box27029_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram65_right 0 0 1 11 (146092255298003) false).map Grid.toRows)
private def box27029_12_gram73_left : Option (Grid 12) := box27029_12_gram73_leftRows.map Grid.ofRows
private theorem box27029_12_gram73_left_eq : splitChild? row27029Orientation.signs box27029_12_gram65_right 0 0 1 11 (146092255298003) false = box27029_12_gram73_left := by decide +kernel

private def box27029_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram65_right 0 0 1 11 (146092255298003) true).map Grid.toRows)
private def box27029_12_gram73_right : Option (Grid 12) := box27029_12_gram73_rightRows.map Grid.ofRows
private theorem box27029_12_gram73_right_eq : splitChild? row27029Orientation.signs box27029_12_gram65_right 0 0 1 11 (146092255298003) true = box27029_12_gram73_right := by decide +kernel

private def box27029_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram73_left.bind (run row27029Orientation.signs 6 0xb451541050b1a1b5b053b031))).map Grid.toRows)
private def box27029_12_gram74_run0 : Option (Grid 12) := box27029_12_gram74_run0Rows.map Grid.ofRows
private theorem box27029_12_gram74_run0_eq : (box27029_12_gram73_left.bind (run row27029Orientation.signs 6 0xb451541050b1a1b5b053b031)) = box27029_12_gram74_run0 := by decide +kernel

private theorem box27029_12_gram74_run : box27029_12_gram73_left.bind (run row27029Orientation.signs 6 0xb451541050b1a1b5b053b031) = box27029_12_gram74_run0 :=
  box27029_12_gram74_run0_eq

private def box27029_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram74_run0 0 0 3 11 (-38714812902285) false).map Grid.toRows)
private def box27029_12_gram74_left : Option (Grid 12) := box27029_12_gram74_leftRows.map Grid.ofRows
private theorem box27029_12_gram74_left_eq : splitChild? row27029Orientation.signs box27029_12_gram74_run0 0 0 3 11 (-38714812902285) false = box27029_12_gram74_left := by decide +kernel

private def box27029_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram74_run0 0 0 3 11 (-38714812902285) true).map Grid.toRows)
private def box27029_12_gram74_right : Option (Grid 12) := box27029_12_gram74_rightRows.map Grid.ofRows
private theorem box27029_12_gram74_right_eq : splitChild? row27029Orientation.signs box27029_12_gram74_run0 0 0 3 11 (-38714812902285) true = box27029_12_gram74_right := by decide +kernel

private def box27029_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram74_left.bind (run row27029Orientation.signs 5 0x4210a3b8b05350b1b031))).map Grid.toRows)
private def box27029_12_gram75_run0 : Option (Grid 12) := box27029_12_gram75_run0Rows.map Grid.ofRows
private theorem box27029_12_gram75_run0_eq : (box27029_12_gram74_left.bind (run row27029Orientation.signs 5 0x4210a3b8b05350b1b031)) = box27029_12_gram75_run0 := by decide +kernel

private theorem box27029_12_gram75_run : box27029_12_gram74_left.bind (run row27029Orientation.signs 5 0x4210a3b8b05350b1b031) = box27029_12_gram75_run0 :=
  box27029_12_gram75_run0_eq

private def box27029_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram75_run0 0 0 1 11 (135675872859563) false).map Grid.toRows)
private def box27029_12_gram75_left : Option (Grid 12) := box27029_12_gram75_leftRows.map Grid.ofRows
private theorem box27029_12_gram75_left_eq : splitChild? row27029Orientation.signs box27029_12_gram75_run0 0 0 1 11 (135675872859563) false = box27029_12_gram75_left := by decide +kernel

private def box27029_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram75_run0 0 0 1 11 (135675872859563) true).map Grid.toRows)
private def box27029_12_gram75_right : Option (Grid 12) := box27029_12_gram75_rightRows.map Grid.ofRows
private theorem box27029_12_gram75_right_eq : splitChild? row27029Orientation.signs box27029_12_gram75_run0 0 0 1 11 (135675872859563) true = box27029_12_gram75_right := by decide +kernel

private def box27029_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram75_left.bind (run row27029Orientation.signs 32 0x64a973a5a3b1a253a172a2812180a3b5ba75b7818271b721218063b8867182712180a3b482b3b2538143804376b165b161b03250a4b884b353b150b1b431b031b410))).map Grid.toRows)
private def box27029_12_gram76_run0 : Option (Grid 12) := box27029_12_gram76_run0Rows.map Grid.ofRows
private theorem box27029_12_gram76_run0_eq : (box27029_12_gram75_left.bind (run row27029Orientation.signs 32 0x64a973a5a3b1a253a172a2812180a3b5ba75b7818271b721218063b8867182712180a3b482b3b2538143804376b165b161b03250a4b884b353b150b1b431b031b410)) = box27029_12_gram76_run0 := by decide +kernel

private def box27029_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram76_run0.bind (run row27029Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box27029_12_gram76_run32 : Option (Grid 12) := box27029_12_gram76_run32Rows.map Grid.ofRows
private theorem box27029_12_gram76_run32_eq : (box27029_12_gram76_run0.bind (run row27029Orientation.signs 1 0x64a9)) = box27029_12_gram76_run32 := by decide +kernel

private theorem box27029_12_gram76_run : box27029_12_gram75_left.bind (run row27029Orientation.signs 33 0x64a973a5a3b1a253a172a2812180a3b5ba75b7818271b721218063b8867182712180a3b482b3b2538143804376b165b161b03250a4b884b353b150b1b431b031b410) = box27029_12_gram76_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x64a973a5a3b1a253a172a2812180a3b5ba75b7818271b721218063b8867182712180a3b482b3b2538143804376b165b161b03250a4b884b353b150b1b431b031b410 box27029_12_gram76_run0_eq (box27029_12_gram76_run32_eq)

private def box27029_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram76_run32 0 0 3 11 (-44778138611198) false).map Grid.toRows)
private def box27029_12_gram76_left : Option (Grid 12) := box27029_12_gram76_leftRows.map Grid.ofRows
private theorem box27029_12_gram76_left_eq : splitChild? row27029Orientation.signs box27029_12_gram76_run32 0 0 3 11 (-44778138611198) false = box27029_12_gram76_left := by decide +kernel

private def box27029_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram76_run32 0 0 3 11 (-44778138611198) true).map Grid.toRows)
private def box27029_12_gram76_right : Option (Grid 12) := box27029_12_gram76_rightRows.map Grid.ofRows
private theorem box27029_12_gram76_right_eq : splitChild? row27029Orientation.signs box27029_12_gram76_run32 0 0 3 11 (-44778138611198) true = box27029_12_gram76_right := by decide +kernel

private def box27029_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram76_left.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b36352325064a9a3b852a7ba75a3b463b4a694a8b3a6b365b3a4b3b783ba53a253637250b1762164b061b02180325064a9a3b873b873a5a3b4a4b3b043a382a3b153b160b150b18271b431b031))).map Grid.toRows)
private def box27029_12_gram77_run0 : Option (Grid 12) := box27029_12_gram77_run0Rows.map Grid.ofRows
private theorem box27029_12_gram77_run0_eq : (box27029_12_gram76_left.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b36352325064a9a3b852a7ba75a3b463b4a694a8b3a6b365b3a4b3b783ba53a253637250b1762164b061b02180325064a9a3b873b873a5a3b4a4b3b043a382a3b153b160b150b18271b431b031)) = box27029_12_gram77_run0 := by decide +kernel

private def box27029_12_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram77_run0.bind (run row27029Orientation.signs 10 0xa694a6b3a4b364b36352325064a9a3b852a7ba75))).map Grid.toRows)
private def box27029_12_gram77_run32 : Option (Grid 12) := box27029_12_gram77_run32Rows.map Grid.ofRows
private theorem box27029_12_gram77_run32_eq : (box27029_12_gram77_run0.bind (run row27029Orientation.signs 10 0xa694a6b3a4b364b36352325064a9a3b852a7ba75)) = box27029_12_gram77_run32 := by decide +kernel

private theorem box27029_12_gram77_run : box27029_12_gram76_left.bind (run row27029Orientation.signs 42 0xa694a6b3a4b364b36352325064a9a3b852a7ba75a3b463b4a694a8b3a6b365b3a4b3b783ba53a253637250b1762164b061b02180325064a9a3b873b873a5a3b4a4b3b043a382a3b153b160b150b18271b431b031) = box27029_12_gram77_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0xa694a6b3a4b364b36352325064a9a3b852a7ba75a3b463b4a694a8b3a6b365b3a4b3b783ba53a253637250b1762164b061b02180325064a9a3b873b873a5a3b4a4b3b043a382a3b153b160b150b18271b431b031 box27029_12_gram77_run0_eq (box27029_12_gram77_run32_eq)

def box27029_12_gram77 : Tree 12 := .close 42 0xa694a6b3a4b364b36352325064a9a3b852a7ba75a3b463b4a694a8b3a6b365b3a4b3b783ba53a253637250b1762164b061b02180325064a9a3b873b873a5a3b4a4b3b043a382a3b153b160b150b18271b431b031
private theorem box27029_12_gram77_checked : box27029_12_gram77.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram77_run (by decide +kernel)

private def box27029_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram76_right.bind (run row27029Orientation.signs 28 0xb064605465b364b354b36352605264a963b4a6b365b3a382a3b182712180635064a9a4b8a3b463b465b380b3637253b160b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram78_run0 : Option (Grid 12) := box27029_12_gram78_run0Rows.map Grid.ofRows
private theorem box27029_12_gram78_run0_eq : (box27029_12_gram76_right.bind (run row27029Orientation.signs 28 0xb064605465b364b354b36352605264a963b4a6b365b3a382a3b182712180635064a9a4b8a3b463b465b380b3637253b160b150b1b431b031)) = box27029_12_gram78_run0 := by decide +kernel

private theorem box27029_12_gram78_run : box27029_12_gram76_right.bind (run row27029Orientation.signs 28 0xb064605465b364b354b36352605264a963b4a6b365b3a382a3b182712180635064a9a4b8a3b463b465b380b3637253b160b150b1b431b031) = box27029_12_gram78_run0 :=
  box27029_12_gram78_run0_eq

def box27029_12_gram78 : Tree 12 := .close 28 0xb064605465b364b354b36352605264a963b4a6b365b3a382a3b182712180635064a9a4b8a3b463b465b380b3637253b160b150b1b431b031
private theorem box27029_12_gram78_checked : box27029_12_gram78.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram78_run (by decide +kernel)

def box27029_12_gram76 : Tree 12 := .split 33 0x64a973a5a3b1a253a172a2812180a3b5ba75b7818271b721218063b8867182712180a3b482b3b2538143804376b165b161b03250a4b884b353b150b1b431b031b410 3 11 (-44778138611198) box27029_12_gram77 box27029_12_gram78
private theorem box27029_12_gram76_checked : box27029_12_gram76.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram76_run box27029_12_gram76_left_eq box27029_12_gram76_right_eq box27029_12_gram77_checked box27029_12_gram78_checked

private def box27029_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram75_right.bind (run row27029Orientation.signs 19 0x65a7a287a17582b3804386713250b41073b871b561b584b376b1a0b150b1b781b451b431b031))).map Grid.toRows)
private def box27029_12_gram79_run0 : Option (Grid 12) := box27029_12_gram79_run0Rows.map Grid.ofRows
private theorem box27029_12_gram79_run0_eq : (box27029_12_gram75_right.bind (run row27029Orientation.signs 19 0x65a7a287a17582b3804386713250b41073b871b561b584b376b1a0b150b1b781b451b431b031)) = box27029_12_gram79_run0 := by decide +kernel

private theorem box27029_12_gram79_run : box27029_12_gram75_right.bind (run row27029Orientation.signs 19 0x65a7a287a17582b3804386713250b41073b871b561b584b376b1a0b150b1b781b451b431b031) = box27029_12_gram79_run0 :=
  box27029_12_gram79_run0_eq

private def box27029_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram79_run0 0 0 3 11 (-44778138611198) false).map Grid.toRows)
private def box27029_12_gram79_left : Option (Grid 12) := box27029_12_gram79_leftRows.map Grid.ofRows
private theorem box27029_12_gram79_left_eq : splitChild? row27029Orientation.signs box27029_12_gram79_run0 0 0 3 11 (-44778138611198) false = box27029_12_gram79_left := by decide +kernel

private def box27029_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram79_run0 0 0 3 11 (-44778138611198) true).map Grid.toRows)
private def box27029_12_gram79_right : Option (Grid 12) := box27029_12_gram79_rightRows.map Grid.ofRows
private theorem box27029_12_gram79_right_eq : splitChild? row27029Orientation.signs box27029_12_gram79_run0 0 0 3 11 (-44778138611198) true = box27029_12_gram79_right := by decide +kernel

private def box27029_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram79_left.bind (run row27029Orientation.signs 32 0x32b663b4b2a3b2636372764274ba64a942b673a5ba75a3b463b4a6b3b783ba53637276b17481423164a9a3b861b573a5a3b4a8b3a6b365b3a4b3ba53b253637221803250a3b863b873a5a3b482b381438043a37250b1a2803250a4b874b873b8a0b484b382b380b3b253b04353b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram80_run0 : Option (Grid 12) := box27029_12_gram80_run0Rows.map Grid.ofRows
private theorem box27029_12_gram80_run0_eq : (box27029_12_gram79_left.bind (run row27029Orientation.signs 32 0x32b663b4b2a3b2636372764274ba64a942b673a5ba75a3b463b4a6b3b783ba53637276b17481423164a9a3b861b573a5a3b4a8b3a6b365b3a4b3ba53b253637221803250a3b863b873a5a3b482b381438043a37250b1a2803250a4b874b873b8a0b484b382b380b3b253b04353b150b1b431b031)) = box27029_12_gram80_run0 := by decide +kernel

private def box27029_12_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram80_run0.bind (run row27029Orientation.signs 26 0x32b663b4b2a3b2636372764274ba64a942b673a5ba75a3b463b4a6b3b783ba53637276b17481423164a9a3b861b573a5a3b4a8b3))).map Grid.toRows)
private def box27029_12_gram80_run32 : Option (Grid 12) := box27029_12_gram80_run32Rows.map Grid.ofRows
private theorem box27029_12_gram80_run32_eq : (box27029_12_gram80_run0.bind (run row27029Orientation.signs 26 0x32b663b4b2a3b2636372764274ba64a942b673a5ba75a3b463b4a6b3b783ba53637276b17481423164a9a3b861b573a5a3b4a8b3)) = box27029_12_gram80_run32 := by decide +kernel

private theorem box27029_12_gram80_run : box27029_12_gram79_left.bind (run row27029Orientation.signs 58 0x32b663b4b2a3b2636372764274ba64a942b673a5ba75a3b463b4a6b3b783ba53637276b17481423164a9a3b861b573a5a3b4a8b3a6b365b3a4b3ba53b253637221803250a3b863b873a5a3b482b381438043a37250b1a2803250a4b874b873b8a0b484b382b380b3b253b04353b150b1b431b031) = box27029_12_gram80_run32 :=
  run_from_eq row27029Orientation.signs 32 26 0x32b663b4b2a3b2636372764274ba64a942b673a5ba75a3b463b4a6b3b783ba53637276b17481423164a9a3b861b573a5a3b4a8b3a6b365b3a4b3ba53b253637221803250a3b863b873a5a3b482b381438043a37250b1a2803250a4b874b873b8a0b484b382b380b3b253b04353b150b1b431b031 box27029_12_gram80_run0_eq (box27029_12_gram80_run32_eq)

def box27029_12_gram80 : Tree 12 := .close 58 0x32b663b4b2a3b2636372764274ba64a942b673a5ba75a3b463b4a6b3b783ba53637276b17481423164a9a3b861b573a5a3b4a8b3a6b365b3a4b3ba53b253637221803250a3b863b873a5a3b482b381438043a37250b1a2803250a4b874b873b8a0b484b382b380b3b253b04353b150b1b431b031
private theorem box27029_12_gram80_checked : box27029_12_gram80.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram79_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram80_run (by decide +kernel)

private def box27029_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram79_right.bind (run row27029Orientation.signs 32 0xb462645254b1b281423154b042b054a02180b46064a932a82175a3b4a0b4a694a6b365b3a4b364b3a382a08263526052b281a271827152712180325064a971b5ba75a3b465b382b3b25381438043a372637260b150b1b721a28021803250a4b863b873b5a0b484b382b380b3b253b04354b153b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram81_run0 : Option (Grid 12) := box27029_12_gram81_run0Rows.map Grid.ofRows
private theorem box27029_12_gram81_run0_eq : (box27029_12_gram79_right.bind (run row27029Orientation.signs 32 0xb462645254b1b281423154b042b054a02180b46064a932a82175a3b4a0b4a694a6b365b3a4b364b3a382a08263526052b281a271827152712180325064a971b5ba75a3b465b382b3b25381438043a372637260b150b1b721a28021803250a4b863b873b5a0b484b382b380b3b253b04354b153b150b1b431b031)) = box27029_12_gram81_run0 := by decide +kernel

private def box27029_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram81_run0.bind (run row27029Orientation.signs 29 0xb462645254b1b281423154b042b054a02180b46064a932a82175a3b4a0b4a694a6b365b3a4b364b3a382a08263526052b281a271827152712180))).map Grid.toRows)
private def box27029_12_gram81_run32 : Option (Grid 12) := box27029_12_gram81_run32Rows.map Grid.ofRows
private theorem box27029_12_gram81_run32_eq : (box27029_12_gram81_run0.bind (run row27029Orientation.signs 29 0xb462645254b1b281423154b042b054a02180b46064a932a82175a3b4a0b4a694a6b365b3a4b364b3a382a08263526052b281a271827152712180)) = box27029_12_gram81_run32 := by decide +kernel

private theorem box27029_12_gram81_run : box27029_12_gram79_right.bind (run row27029Orientation.signs 61 0xb462645254b1b281423154b042b054a02180b46064a932a82175a3b4a0b4a694a6b365b3a4b364b3a382a08263526052b281a271827152712180325064a971b5ba75a3b465b382b3b25381438043a372637260b150b1b721a28021803250a4b863b873b5a0b484b382b380b3b253b04354b153b150b1b431b031) = box27029_12_gram81_run32 :=
  run_from_eq row27029Orientation.signs 32 29 0xb462645254b1b281423154b042b054a02180b46064a932a82175a3b4a0b4a694a6b365b3a4b364b3a382a08263526052b281a271827152712180325064a971b5ba75a3b465b382b3b25381438043a372637260b150b1b721a28021803250a4b863b873b5a0b484b382b380b3b253b04354b153b150b1b431b031 box27029_12_gram81_run0_eq (box27029_12_gram81_run32_eq)

def box27029_12_gram81 : Tree 12 := .close 61 0xb462645254b1b281423154b042b054a02180b46064a932a82175a3b4a0b4a694a6b365b3a4b364b3a382a08263526052b281a271827152712180325064a971b5ba75a3b465b382b3b25381438043a372637260b150b1b721a28021803250a4b863b873b5a0b484b382b380b3b253b04354b153b150b1b431b031
private theorem box27029_12_gram81_checked : box27029_12_gram81.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram81_run (by decide +kernel)

def box27029_12_gram79 : Tree 12 := .split 19 0x65a7a287a17582b3804386713250b41073b871b561b584b376b1a0b150b1b781b451b431b031 3 11 (-44778138611198) box27029_12_gram80 box27029_12_gram81
private theorem box27029_12_gram79_checked : box27029_12_gram79.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram79_run box27029_12_gram79_left_eq box27029_12_gram79_right_eq box27029_12_gram80_checked box27029_12_gram81_checked

def box27029_12_gram75 : Tree 12 := .split 5 0x4210a3b8b05350b1b031 1 11 (135675872859563) box27029_12_gram76 box27029_12_gram79
private theorem box27029_12_gram75_checked : box27029_12_gram75.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram75_run box27029_12_gram75_left_eq box27029_12_gram75_right_eq box27029_12_gram76_checked box27029_12_gram79_checked

private def box27029_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram74_right.bind (run row27029Orientation.signs 14 0x82b33210218082b3321063b88671218081438043a3b884b382b3b431))).map Grid.toRows)
private def box27029_12_gram82_run0 : Option (Grid 12) := box27029_12_gram82_run0Rows.map Grid.ofRows
private theorem box27029_12_gram82_run0_eq : (box27029_12_gram74_right.bind (run row27029Orientation.signs 14 0x82b33210218082b3321063b88671218081438043a3b884b382b3b431)) = box27029_12_gram82_run0 := by decide +kernel

private theorem box27029_12_gram82_run : box27029_12_gram74_right.bind (run row27029Orientation.signs 14 0x82b33210218082b3321063b88671218081438043a3b884b382b3b431) = box27029_12_gram82_run0 :=
  box27029_12_gram82_run0_eq

private def box27029_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram82_run0 0 0 1 11 (135675872859563) false).map Grid.toRows)
private def box27029_12_gram82_left : Option (Grid 12) := box27029_12_gram82_leftRows.map Grid.ofRows
private theorem box27029_12_gram82_left_eq : splitChild? row27029Orientation.signs box27029_12_gram82_run0 0 0 1 11 (135675872859563) false = box27029_12_gram82_left := by decide +kernel

private def box27029_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram82_run0 0 0 1 11 (135675872859563) true).map Grid.toRows)
private def box27029_12_gram82_right : Option (Grid 12) := box27029_12_gram82_rightRows.map Grid.ofRows
private theorem box27029_12_gram82_right_eq : splitChild? row27029Orientation.signs box27029_12_gram82_run0 0 0 1 11 (135675872859563) true = box27029_12_gram82_right := by decide +kernel

private def box27029_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram82_left.bind (run row27029Orientation.signs 32 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a0826352a3b1a0b1321064a9ba75a6b365b3a1726352a3b1b721a480a2802180321063b8ba75a3b465b3a4b382b3b253a082a172a072a0b1a281708186718271b7213280218063503210ba7565b382b3b253814380436372a17265b160b1b72161b0328021803210a28773b584b382b380b3b25376b153b160b150b1b431b0312180))).map Grid.toRows)
private def box27029_12_gram83_run0 : Option (Grid 12) := box27029_12_gram83_run0Rows.map Grid.ofRows
private theorem box27029_12_gram83_run0_eq : (box27029_12_gram82_left.bind (run row27029Orientation.signs 32 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a0826352a3b1a0b1321064a9ba75a6b365b3a1726352a3b1b721a480a2802180321063b8ba75a3b465b3a4b382b3b253a082a172a072a0b1a281708186718271b7213280218063503210ba7565b382b3b253814380436372a17265b160b1b72161b0328021803210a28773b584b382b380b3b25376b153b160b150b1b431b0312180)) = box27029_12_gram83_run0 := by decide +kernel

private def box27029_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram83_run0.bind (run row27029Orientation.signs 32 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a0826352a3b1a0b1321064a9ba75a6b365b3a1726352a3b1b721a480a2802180321063b8ba75a3b465b3a4b382b3b253a082a172a072a0b1a281708186718271b721))).map Grid.toRows)
private def box27029_12_gram83_run32 : Option (Grid 12) := box27029_12_gram83_run32Rows.map Grid.ofRows
private theorem box27029_12_gram83_run32_eq : (box27029_12_gram83_run0.bind (run row27029Orientation.signs 32 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a0826352a3b1a0b1321064a9ba75a6b365b3a1726352a3b1b721a480a2802180321063b8ba75a3b465b3a4b382b3b253a082a172a072a0b1a281708186718271b721)) = box27029_12_gram83_run32 := by decide +kernel

private def box27029_12_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram83_run32.bind (run row27029Orientation.signs 15 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a082))).map Grid.toRows)
private def box27029_12_gram83_run64 : Option (Grid 12) := box27029_12_gram83_run64Rows.map Grid.ofRows
private theorem box27029_12_gram83_run64_eq : (box27029_12_gram83_run32.bind (run row27029Orientation.signs 15 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a082)) = box27029_12_gram83_run64 := by decide +kernel

private theorem box27029_12_gram83_run : box27029_12_gram82_left.bind (run row27029Orientation.signs 79 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a0826352a3b1a0b1321064a9ba75a6b365b3a1726352a3b1b721a480a2802180321063b8ba75a3b465b3a4b382b3b253a082a172a072a0b1a281708186718271b7213280218063503210ba7565b382b3b253814380436372a17265b160b1b72161b0328021803210a28773b584b382b380b3b25376b153b160b150b1b431b0312180) = box27029_12_gram83_run64 :=
  run_from_eq row27029Orientation.signs 32 47 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a0826352a3b1a0b1321064a9ba75a6b365b3a1726352a3b1b721a480a2802180321063b8ba75a3b465b3a4b382b3b253a082a172a072a0b1a281708186718271b7213280218063503210ba7565b382b3b253814380436372a17265b160b1b72161b0328021803210a28773b584b382b380b3b25376b153b160b150b1b431b0312180 box27029_12_gram83_run0_eq (run_from_eq row27029Orientation.signs 32 15 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a0826352a3b1a0b1321064a9ba75a6b365b3a1726352a3b1b721a480a2802180321063b8ba75a3b465b3a4b382b3b253a082a172a072a0b1a281708186718271b721 box27029_12_gram83_run32_eq (box27029_12_gram83_run64_eq))

def box27029_12_gram83 : Tree 12 := .close 79 0xba93b963a3826352a2803265a3b493b463b4b96465b364b382b3b253a0826352a3b1a0b1321064a9ba75a6b365b3a1726352a3b1b721a480a2802180321063b8ba75a3b465b3a4b382b3b253a082a172a072a0b1a281708186718271b7213280218063503210ba7565b382b3b253814380436372a17265b160b1b72161b0328021803210a28773b584b382b380b3b25376b153b160b150b1b431b0312180
private theorem box27029_12_gram83_checked : box27029_12_gram83.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram83_run (by decide +kernel)

private def box27029_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram82_right.bind (run row27029Orientation.signs 32 0x64a9a694a6b3a4b364b3a3826352a3b1a27164a963b8ba75a6b365b3a17263528671b7212180a17565b3a4b382b3b253a25380436372325065a773b571b561b5a3b4a4b384b376b153b150b1b781b431b031))).map Grid.toRows)
private def box27029_12_gram84_run0 : Option (Grid 12) := box27029_12_gram84_run0Rows.map Grid.ofRows
private theorem box27029_12_gram84_run0_eq : (box27029_12_gram82_right.bind (run row27029Orientation.signs 32 0x64a9a694a6b3a4b364b3a3826352a3b1a27164a963b8ba75a6b365b3a17263528671b7212180a17565b3a4b382b3b253a25380436372325065a773b571b561b5a3b4a4b384b376b153b150b1b781b431b031)) = box27029_12_gram84_run0 := by decide +kernel

private def box27029_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram84_run0.bind (run row27029Orientation.signs 9 0x64a9a694a6b3a4b364b3a3826352a3b1a271))).map Grid.toRows)
private def box27029_12_gram84_run32 : Option (Grid 12) := box27029_12_gram84_run32Rows.map Grid.ofRows
private theorem box27029_12_gram84_run32_eq : (box27029_12_gram84_run0.bind (run row27029Orientation.signs 9 0x64a9a694a6b3a4b364b3a3826352a3b1a271)) = box27029_12_gram84_run32 := by decide +kernel

private theorem box27029_12_gram84_run : box27029_12_gram82_right.bind (run row27029Orientation.signs 41 0x64a9a694a6b3a4b364b3a3826352a3b1a27164a963b8ba75a6b365b3a17263528671b7212180a17565b3a4b382b3b253a25380436372325065a773b571b561b5a3b4a4b384b376b153b150b1b781b431b031) = box27029_12_gram84_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0x64a9a694a6b3a4b364b3a3826352a3b1a27164a963b8ba75a6b365b3a17263528671b7212180a17565b3a4b382b3b253a25380436372325065a773b571b561b5a3b4a4b384b376b153b150b1b781b431b031 box27029_12_gram84_run0_eq (box27029_12_gram84_run32_eq)

def box27029_12_gram84 : Tree 12 := .close 41 0x64a9a694a6b3a4b364b3a3826352a3b1a27164a963b8ba75a6b365b3a17263528671b7212180a17565b3a4b382b3b253a25380436372325065a773b571b561b5a3b4a4b384b376b153b150b1b781b431b031
private theorem box27029_12_gram84_checked : box27029_12_gram84.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram84_run (by decide +kernel)

def box27029_12_gram82 : Tree 12 := .split 14 0x82b33210218082b3321063b88671218081438043a3b884b382b3b431 1 11 (135675872859563) box27029_12_gram83 box27029_12_gram84
private theorem box27029_12_gram82_checked : box27029_12_gram82.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram82_run box27029_12_gram82_left_eq box27029_12_gram82_right_eq box27029_12_gram83_checked box27029_12_gram84_checked

def box27029_12_gram74 : Tree 12 := .split 6 0xb451541050b1a1b5b053b031 3 11 (-38714812902285) box27029_12_gram75 box27029_12_gram82
private theorem box27029_12_gram74_checked : box27029_12_gram74.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram74_run box27029_12_gram74_left_eq box27029_12_gram74_right_eq box27029_12_gram75_checked box27029_12_gram82_checked

private def box27029_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram73_right.bind (run row27029Orientation.signs 14 0x3250423063b865b28671a051541073b571b5b27550b1b781b051b031))).map Grid.toRows)
private def box27029_12_gram85_run0 : Option (Grid 12) := box27029_12_gram85_run0Rows.map Grid.ofRows
private theorem box27029_12_gram85_run0_eq : (box27029_12_gram73_right.bind (run row27029Orientation.signs 14 0x3250423063b865b28671a051541073b571b5b27550b1b781b051b031)) = box27029_12_gram85_run0 := by decide +kernel

private theorem box27029_12_gram85_run : box27029_12_gram73_right.bind (run row27029Orientation.signs 14 0x3250423063b865b28671a051541073b571b5b27550b1b781b051b031) = box27029_12_gram85_run0 :=
  box27029_12_gram85_run0_eq

private def box27029_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram85_run0 0 0 3 11 (-38714812902285) false).map Grid.toRows)
private def box27029_12_gram85_left : Option (Grid 12) := box27029_12_gram85_leftRows.map Grid.ofRows
private theorem box27029_12_gram85_left_eq : splitChild? row27029Orientation.signs box27029_12_gram85_run0 0 0 3 11 (-38714812902285) false = box27029_12_gram85_left := by decide +kernel

private def box27029_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram85_run0 0 0 3 11 (-38714812902285) true).map Grid.toRows)
private def box27029_12_gram85_right : Option (Grid 12) := box27029_12_gram85_rightRows.map Grid.ofRows
private theorem box27029_12_gram85_right_eq : splitChild? row27029Orientation.signs box27029_12_gram85_run0 0 0 3 11 (-38714812902285) true = box27029_12_gram85_right := by decide +kernel

private def box27029_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram85_left.bind (run row27029Orientation.signs 30 0xa372a2b3a3b4a372a4b0a072a280325082b38043a07250b1b45170313250a3b873b8a28770b5a0b484b354b382b381b380b3b04350b1b451b431b031))).map Grid.toRows)
private def box27029_12_gram86_run0 : Option (Grid 12) := box27029_12_gram86_run0Rows.map Grid.ofRows
private theorem box27029_12_gram86_run0_eq : (box27029_12_gram85_left.bind (run row27029Orientation.signs 30 0xa372a2b3a3b4a372a4b0a072a280325082b38043a07250b1b45170313250a3b873b8a28770b5a0b484b354b382b381b380b3b04350b1b451b431b031)) = box27029_12_gram86_run0 := by decide +kernel

private theorem box27029_12_gram86_run : box27029_12_gram85_left.bind (run row27029Orientation.signs 30 0xa372a2b3a3b4a372a4b0a072a280325082b38043a07250b1b45170313250a3b873b8a28770b5a0b484b354b382b381b380b3b04350b1b451b431b031) = box27029_12_gram86_run0 :=
  box27029_12_gram86_run0_eq

private def box27029_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram86_run0 0 0 1 11 (156508637736442) false).map Grid.toRows)
private def box27029_12_gram86_left : Option (Grid 12) := box27029_12_gram86_leftRows.map Grid.ofRows
private theorem box27029_12_gram86_left_eq : splitChild? row27029Orientation.signs box27029_12_gram86_run0 0 0 1 11 (156508637736442) false = box27029_12_gram86_left := by decide +kernel

private def box27029_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram86_run0 0 0 1 11 (156508637736442) true).map Grid.toRows)
private def box27029_12_gram86_right : Option (Grid 12) := box27029_12_gram86_rightRows.map Grid.ofRows
private theorem box27029_12_gram86_right_eq : splitChild? row27029Orientation.signs box27029_12_gram86_run0 0 0 1 11 (156508637736442) true = box27029_12_gram86_right := by decide +kernel

private def box27029_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram86_left.bind (run row27029Orientation.signs 32 0x4021214042302130321032a842b62175a3b4b2a3827142b0b4a0218064a971b5ba75b275a3b4a6b380a3b783a2536372a0727031b4a0a3b873a563b4a253a382a07282717031a4b0325064a952a773a52175a6b3a2b382b3b2538043a3726372a07276b150b17031a4b0325071b570b573a5a3b4a0b484b3b04350b1b451b051b431b031))).map Grid.toRows)
private def box27029_12_gram87_run0 : Option (Grid 12) := box27029_12_gram87_run0Rows.map Grid.ofRows
private theorem box27029_12_gram87_run0_eq : (box27029_12_gram86_left.bind (run row27029Orientation.signs 32 0x4021214042302130321032a842b62175a3b4b2a3827142b0b4a0218064a971b5ba75b275a3b4a6b380a3b783a2536372a0727031b4a0a3b873a563b4a253a382a07282717031a4b0325064a952a773a52175a6b3a2b382b3b2538043a3726372a07276b150b17031a4b0325071b570b573a5a3b4a0b484b3b04350b1b451b051b431b031)) = box27029_12_gram87_run0 := by decide +kernel

private def box27029_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram87_run0.bind (run row27029Orientation.signs 32 0x4021214042302130321032a842b62175a3b4b2a3827142b0b4a0218064a971b5ba75b275a3b4a6b380a3b783a2536372a0727031b4a0a3b873a563b4a253a382a0728271))).map Grid.toRows)
private def box27029_12_gram87_run32 : Option (Grid 12) := box27029_12_gram87_run32Rows.map Grid.ofRows
private theorem box27029_12_gram87_run32_eq : (box27029_12_gram87_run0.bind (run row27029Orientation.signs 32 0x4021214042302130321032a842b62175a3b4b2a3827142b0b4a0218064a971b5ba75b275a3b4a6b380a3b783a2536372a0727031b4a0a3b873a563b4a253a382a0728271)) = box27029_12_gram87_run32 := by decide +kernel

private def box27029_12_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram87_run32.bind (run row27029Orientation.signs 2 0x40212140))).map Grid.toRows)
private def box27029_12_gram87_run64 : Option (Grid 12) := box27029_12_gram87_run64Rows.map Grid.ofRows
private theorem box27029_12_gram87_run64_eq : (box27029_12_gram87_run32.bind (run row27029Orientation.signs 2 0x40212140)) = box27029_12_gram87_run64 := by decide +kernel

private theorem box27029_12_gram87_run : box27029_12_gram86_left.bind (run row27029Orientation.signs 66 0x4021214042302130321032a842b62175a3b4b2a3827142b0b4a0218064a971b5ba75b275a3b4a6b380a3b783a2536372a0727031b4a0a3b873a563b4a253a382a07282717031a4b0325064a952a773a52175a6b3a2b382b3b2538043a3726372a07276b150b17031a4b0325071b570b573a5a3b4a0b484b3b04350b1b451b051b431b031) = box27029_12_gram87_run64 :=
  run_from_eq row27029Orientation.signs 32 34 0x4021214042302130321032a842b62175a3b4b2a3827142b0b4a0218064a971b5ba75b275a3b4a6b380a3b783a2536372a0727031b4a0a3b873a563b4a253a382a07282717031a4b0325064a952a773a52175a6b3a2b382b3b2538043a3726372a07276b150b17031a4b0325071b570b573a5a3b4a0b484b3b04350b1b451b051b431b031 box27029_12_gram87_run0_eq (run_from_eq row27029Orientation.signs 32 2 0x4021214042302130321032a842b62175a3b4b2a3827142b0b4a0218064a971b5ba75b275a3b4a6b380a3b783a2536372a0727031b4a0a3b873a563b4a253a382a0728271 box27029_12_gram87_run32_eq (box27029_12_gram87_run64_eq))

def box27029_12_gram87 : Tree 12 := .close 66 0x4021214042302130321032a842b62175a3b4b2a3827142b0b4a0218064a971b5ba75b275a3b4a6b380a3b783a2536372a0727031b4a0a3b873a563b4a253a382a07282717031a4b0325064a952a773a52175a6b3a2b382b3b2538043a3726372a07276b150b17031a4b0325071b570b573a5a3b4a0b484b3b04350b1b451b051b431b031
private theorem box27029_12_gram87_checked : box27029_12_gram87.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram87_run (by decide +kernel)

private def box27029_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram86_right.bind (run row27029Orientation.signs 13 0xa07270a5a0b4a2b3b273a07270b150b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_12_gram88_run0 : Option (Grid 12) := box27029_12_gram88_run0Rows.map Grid.ofRows
private theorem box27029_12_gram88_run0_eq : (box27029_12_gram86_right.bind (run row27029Orientation.signs 13 0xa07270a5a0b4a2b3b273a07270b150b1b781b451b051b431b031)) = box27029_12_gram88_run0 := by decide +kernel

private theorem box27029_12_gram88_run : box27029_12_gram86_right.bind (run row27029Orientation.signs 13 0xa07270a5a0b4a2b3b273a07270b150b1b781b451b051b431b031) = box27029_12_gram88_run0 :=
  box27029_12_gram88_run0_eq

def box27029_12_gram88 : Tree 12 := .close 13 0xa07270a5a0b4a2b3b273a07270b150b1b781b451b051b431b031
private theorem box27029_12_gram88_checked : box27029_12_gram88.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram86_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram88_run (by decide +kernel)

def box27029_12_gram86 : Tree 12 := .split 30 0xa372a2b3a3b4a372a4b0a072a280325082b38043a07250b1b45170313250a3b873b8a28770b5a0b484b354b382b381b380b3b04350b1b451b431b031 1 11 (156508637736442) box27029_12_gram87 box27029_12_gram88
private theorem box27029_12_gram86_checked : box27029_12_gram86.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram86_run box27029_12_gram86_left_eq box27029_12_gram86_right_eq box27029_12_gram87_checked box27029_12_gram88_checked

private def box27029_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram85_right.bind (run row27029Orientation.signs 13 0x82b3325050b1b451a3b863b873b554b381b3b053b043b451b431))).map Grid.toRows)
private def box27029_12_gram89_run0 : Option (Grid 12) := box27029_12_gram89_run0Rows.map Grid.ofRows
private theorem box27029_12_gram89_run0_eq : (box27029_12_gram85_right.bind (run row27029Orientation.signs 13 0x82b3325050b1b451a3b863b873b554b381b3b053b043b451b431)) = box27029_12_gram89_run0 := by decide +kernel

private theorem box27029_12_gram89_run : box27029_12_gram85_right.bind (run row27029Orientation.signs 13 0x82b3325050b1b451a3b863b873b554b381b3b053b043b451b431) = box27029_12_gram89_run0 :=
  box27029_12_gram89_run0_eq

private def box27029_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram89_run0 0 0 1 11 (156508637736442) false).map Grid.toRows)
private def box27029_12_gram89_left : Option (Grid 12) := box27029_12_gram89_leftRows.map Grid.ofRows
private theorem box27029_12_gram89_left_eq : splitChild? row27029Orientation.signs box27029_12_gram89_run0 0 0 1 11 (156508637736442) false = box27029_12_gram89_left := by decide +kernel

private def box27029_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram89_run0 0 0 1 11 (156508637736442) true).map Grid.toRows)
private def box27029_12_gram89_right : Option (Grid 12) := box27029_12_gram89_rightRows.map Grid.ofRows
private theorem box27029_12_gram89_right_eq : splitChild? row27029Orientation.signs box27029_12_gram89_run0 0 0 1 11 (156508637736442) true = box27029_12_gram89_right := by decide +kernel

private def box27029_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram89_left.bind (run row27029Orientation.signs 32 0xb064605465b3b0a3b463ba53a382a082a07263526052a83250b1a2718271321064a932a8a1752175a3b4a6b365b3a4b3a3826352a3b152a771b5ba7565b3a1726352a2718271b721218063b852a7a175217565b3a2b382b3b253804363728671325071b570b5a3b4a4b384b380b3b04376b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram90_run0 : Option (Grid 12) := box27029_12_gram90_run0Rows.map Grid.ofRows
private theorem box27029_12_gram90_run0_eq : (box27029_12_gram89_left.bind (run row27029Orientation.signs 32 0xb064605465b3b0a3b463ba53a382a082a07263526052a83250b1a2718271321064a932a8a1752175a3b4a6b365b3a4b3a3826352a3b152a771b5ba7565b3a1726352a2718271b721218063b852a7a175217565b3a2b382b3b253804363728671325071b570b5a3b4a4b384b380b3b04376b150b1b431b031)) = box27029_12_gram90_run0 := by decide +kernel

private def box27029_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram90_run0.bind (run row27029Orientation.signs 28 0xb064605465b3b0a3b463ba53a382a082a07263526052a83250b1a2718271321064a932a8a1752175a3b4a6b365b3a4b3a3826352a3b152a7))).map Grid.toRows)
private def box27029_12_gram90_run32 : Option (Grid 12) := box27029_12_gram90_run32Rows.map Grid.ofRows
private theorem box27029_12_gram90_run32_eq : (box27029_12_gram90_run0.bind (run row27029Orientation.signs 28 0xb064605465b3b0a3b463ba53a382a082a07263526052a83250b1a2718271321064a932a8a1752175a3b4a6b365b3a4b3a3826352a3b152a7)) = box27029_12_gram90_run32 := by decide +kernel

private theorem box27029_12_gram90_run : box27029_12_gram89_left.bind (run row27029Orientation.signs 60 0xb064605465b3b0a3b463ba53a382a082a07263526052a83250b1a2718271321064a932a8a1752175a3b4a6b365b3a4b3a3826352a3b152a771b5ba7565b3a1726352a2718271b721218063b852a7a175217565b3a2b382b3b253804363728671325071b570b5a3b4a4b384b380b3b04376b150b1b431b031) = box27029_12_gram90_run32 :=
  run_from_eq row27029Orientation.signs 32 28 0xb064605465b3b0a3b463ba53a382a082a07263526052a83250b1a2718271321064a932a8a1752175a3b4a6b365b3a4b3a3826352a3b152a771b5ba7565b3a1726352a2718271b721218063b852a7a175217565b3a2b382b3b253804363728671325071b570b5a3b4a4b384b380b3b04376b150b1b431b031 box27029_12_gram90_run0_eq (box27029_12_gram90_run32_eq)

def box27029_12_gram90 : Tree 12 := .close 60 0xb064605465b3b0a3b463ba53a382a082a07263526052a83250b1a2718271321064a932a8a1752175a3b4a6b365b3a4b3a3826352a3b152a771b5ba7565b3a1726352a2718271b721218063b852a7a175217565b3a2b382b3b253804363728671325071b570b5a3b4a4b384b380b3b04376b150b1b431b031
private theorem box27029_12_gram90_checked : box27029_12_gram90.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram90_run (by decide +kernel)

private def box27029_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram89_right.bind (run row27029Orientation.signs 31 0xa732a27173212130321032b821a7a1b5a3b4a1b3a283b2538271b4512180325021b5ba75b275a3b4a4b380b3805285b154b150b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_12_gram91_run0 : Option (Grid 12) := box27029_12_gram91_run0Rows.map Grid.ofRows
private theorem box27029_12_gram91_run0_eq : (box27029_12_gram89_right.bind (run row27029Orientation.signs 31 0xa732a27173212130321032b821a7a1b5a3b4a1b3a283b2538271b4512180325021b5ba75b275a3b4a4b380b3805285b154b150b1b781b451b051b431b031)) = box27029_12_gram91_run0 := by decide +kernel

private theorem box27029_12_gram91_run : box27029_12_gram89_right.bind (run row27029Orientation.signs 31 0xa732a27173212130321032b821a7a1b5a3b4a1b3a283b2538271b4512180325021b5ba75b275a3b4a4b380b3805285b154b150b1b781b451b051b431b031) = box27029_12_gram91_run0 :=
  box27029_12_gram91_run0_eq

def box27029_12_gram91 : Tree 12 := .close 31 0xa732a27173212130321032b821a7a1b5a3b4a1b3a283b2538271b4512180325021b5ba75b275a3b4a4b380b3805285b154b150b1b781b451b051b431b031
private theorem box27029_12_gram91_checked : box27029_12_gram91.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram91_run (by decide +kernel)

def box27029_12_gram89 : Tree 12 := .split 13 0x82b3325050b1b451a3b863b873b554b381b3b053b043b451b431 1 11 (156508637736442) box27029_12_gram90 box27029_12_gram91
private theorem box27029_12_gram89_checked : box27029_12_gram89.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram89_run box27029_12_gram89_left_eq box27029_12_gram89_right_eq box27029_12_gram90_checked box27029_12_gram91_checked

def box27029_12_gram85 : Tree 12 := .split 14 0x3250423063b865b28671a051541073b571b5b27550b1b781b051b031 3 11 (-38714812902285) box27029_12_gram86 box27029_12_gram89
private theorem box27029_12_gram85_checked : box27029_12_gram85.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram85_run box27029_12_gram85_left_eq box27029_12_gram85_right_eq box27029_12_gram86_checked box27029_12_gram89_checked

def box27029_12_gram73 : Tree 12 := .split 0 0x0 1 11 (146092255298003) box27029_12_gram74 box27029_12_gram85
theorem box27029_12_gram73_checked : box27029_12_gram73.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram73_run box27029_12_gram73_left_eq box27029_12_gram73_right_eq box27029_12_gram74_checked box27029_12_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
