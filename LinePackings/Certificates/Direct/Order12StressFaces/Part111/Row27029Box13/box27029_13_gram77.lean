module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_13_gram77_run : box27029_13_gram67_right.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram67_right :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram67_right

private def box27029_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram67_right 0 0 1 11 (147230782951135) false).map Grid.toRows)
private def box27029_13_gram77_left : Option (Grid 12) := box27029_13_gram77_leftRows.map Grid.ofRows
private theorem box27029_13_gram77_left_eq : splitChild? row27029Orientation.signs box27029_13_gram67_right 0 0 1 11 (147230782951135) false = box27029_13_gram77_left := by decide +kernel

private def box27029_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram67_right 0 0 1 11 (147230782951135) true).map Grid.toRows)
private def box27029_13_gram77_right : Option (Grid 12) := box27029_13_gram77_rightRows.map Grid.ofRows
private theorem box27029_13_gram77_right_eq : splitChild? row27029Orientation.signs box27029_13_gram67_right 0 0 1 11 (147230782951135) true = box27029_13_gram77_right := by decide +kernel

private def box27029_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram77_left.bind (run row27029Orientation.signs 3 0xb451a051a1b5))).map Grid.toRows)
private def box27029_13_gram78_run0 : Option (Grid 12) := box27029_13_gram78_run0Rows.map Grid.ofRows
private theorem box27029_13_gram78_run0_eq : (box27029_13_gram77_left.bind (run row27029Orientation.signs 3 0xb451a051a1b5)) = box27029_13_gram78_run0 := by decide +kernel

private theorem box27029_13_gram78_run : box27029_13_gram77_left.bind (run row27029Orientation.signs 3 0xb451a051a1b5) = box27029_13_gram78_run0 :=
  box27029_13_gram78_run0_eq

private def box27029_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram78_run0 0 0 3 11 (-39375764802500) false).map Grid.toRows)
private def box27029_13_gram78_left : Option (Grid 12) := box27029_13_gram78_leftRows.map Grid.ofRows
private theorem box27029_13_gram78_left_eq : splitChild? row27029Orientation.signs box27029_13_gram78_run0 0 0 3 11 (-39375764802500) false = box27029_13_gram78_left := by decide +kernel

private def box27029_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram78_run0 0 0 3 11 (-39375764802500) true).map Grid.toRows)
private def box27029_13_gram78_right : Option (Grid 12) := box27029_13_gram78_rightRows.map Grid.ofRows
private theorem box27029_13_gram78_right_eq : splitChild? row27029Orientation.signs box27029_13_gram78_run0 0 0 3 11 (-39375764802500) true = box27029_13_gram78_right := by decide +kernel

private def box27029_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram78_left.bind (run row27029Orientation.signs 5 0xb4515410a3b850b1b031))).map Grid.toRows)
private def box27029_13_gram79_run0 : Option (Grid 12) := box27029_13_gram79_run0Rows.map Grid.ofRows
private theorem box27029_13_gram79_run0_eq : (box27029_13_gram78_left.bind (run row27029Orientation.signs 5 0xb4515410a3b850b1b031)) = box27029_13_gram79_run0 := by decide +kernel

private theorem box27029_13_gram79_run : box27029_13_gram78_left.bind (run row27029Orientation.signs 5 0xb4515410a3b850b1b031) = box27029_13_gram79_run0 :=
  box27029_13_gram79_run0_eq

private def box27029_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram79_run0 0 0 1 11 (136942582470395) false).map Grid.toRows)
private def box27029_13_gram79_left : Option (Grid 12) := box27029_13_gram79_leftRows.map Grid.ofRows
private theorem box27029_13_gram79_left_eq : splitChild? row27029Orientation.signs box27029_13_gram79_run0 0 0 1 11 (136942582470395) false = box27029_13_gram79_left := by decide +kernel

private def box27029_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram79_run0 0 0 1 11 (136942582470395) true).map Grid.toRows)
private def box27029_13_gram79_right : Option (Grid 12) := box27029_13_gram79_rightRows.map Grid.ofRows
private theorem box27029_13_gram79_right_eq : splitChild? row27029Orientation.signs box27029_13_gram79_run0 0 0 1 11 (136942582470395) true = box27029_13_gram79_right := by decide +kernel

private def box27029_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram79_left.bind (run row27029Orientation.signs 32 0x73a5a3b4a3b1ba75a253a172a3b1b721218063b865a771b5a253a17276b186718271b7212180a3b571b58271b7212180a25382712180a3b482b3b253814380433250a4b884b353b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram80_run0 : Option (Grid 12) := box27029_13_gram80_run0Rows.map Grid.ofRows
private theorem box27029_13_gram80_run0_eq : (box27029_13_gram79_left.bind (run row27029Orientation.signs 32 0x73a5a3b4a3b1ba75a253a172a3b1b721218063b865a771b5a253a17276b186718271b7212180a3b571b58271b7212180a25382712180a3b482b3b253814380433250a4b884b353b150b1b431b031)) = box27029_13_gram80_run0 := by decide +kernel

private def box27029_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram80_run0.bind (run row27029Orientation.signs 7 0x73a5a3b4a3b1ba75a253a172a3b1))).map Grid.toRows)
private def box27029_13_gram80_run32 : Option (Grid 12) := box27029_13_gram80_run32Rows.map Grid.ofRows
private theorem box27029_13_gram80_run32_eq : (box27029_13_gram80_run0.bind (run row27029Orientation.signs 7 0x73a5a3b4a3b1ba75a253a172a3b1)) = box27029_13_gram80_run32 := by decide +kernel

private theorem box27029_13_gram80_run : box27029_13_gram79_left.bind (run row27029Orientation.signs 39 0x73a5a3b4a3b1ba75a253a172a3b1b721218063b865a771b5a253a17276b186718271b7212180a3b571b58271b7212180a25382712180a3b482b3b253814380433250a4b884b353b150b1b431b031) = box27029_13_gram80_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x73a5a3b4a3b1ba75a253a172a3b1b721218063b865a771b5a253a17276b186718271b7212180a3b571b58271b7212180a25382712180a3b482b3b253814380433250a4b884b353b150b1b431b031 box27029_13_gram80_run0_eq (box27029_13_gram80_run32_eq)

private def box27029_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram80_run32 0 0 3 11 (-45222501152586) false).map Grid.toRows)
private def box27029_13_gram80_left : Option (Grid 12) := box27029_13_gram80_leftRows.map Grid.ofRows
private theorem box27029_13_gram80_left_eq : splitChild? row27029Orientation.signs box27029_13_gram80_run32 0 0 3 11 (-45222501152586) false = box27029_13_gram80_left := by decide +kernel

private def box27029_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram80_run32 0 0 3 11 (-45222501152586) true).map Grid.toRows)
private def box27029_13_gram80_right : Option (Grid 12) := box27029_13_gram80_rightRows.map Grid.ofRows
private theorem box27029_13_gram80_right_eq : splitChild? row27029Orientation.signs box27029_13_gram80_run32 0 0 3 11 (-45222501152586) true = box27029_13_gram80_right := by decide +kernel

private def box27029_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram80_left.bind (run row27029Orientation.signs 20 0x42b64231218064a9a6b3ba53b253804363723250a4b8a3b873a5a3b484b3a3b153b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram81_run0 : Option (Grid 12) := box27029_13_gram81_run0Rows.map Grid.ofRows
private theorem box27029_13_gram81_run0_eq : (box27029_13_gram80_left.bind (run row27029Orientation.signs 20 0x42b64231218064a9a6b3ba53b253804363723250a4b8a3b873a5a3b484b3a3b153b150b1b431b031)) = box27029_13_gram81_run0 := by decide +kernel

private theorem box27029_13_gram81_run : box27029_13_gram80_left.bind (run row27029Orientation.signs 20 0x42b64231218064a9a6b3ba53b253804363723250a4b8a3b873a5a3b484b3a3b153b150b1b431b031) = box27029_13_gram81_run0 :=
  box27029_13_gram81_run0_eq

def box27029_13_gram81 : Tree 12 := .close 20 0x42b64231218064a9a6b3ba53b253804363723250a4b8a3b873a5a3b484b3a3b153b150b1b431b031
private theorem box27029_13_gram81_checked : box27029_13_gram81.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram81_run (by decide +kernel)

private def box27029_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram80_right.bind (run row27029Orientation.signs 32 0xa496a694a6b3a4b364b3ba536352325064a9a3b852a7ba75a3b463b4a6b365b3ba53a38250b1a2718271b72121806350325064a9a4b863b8a3b465b384b380b3b253b043637253b160b150b18271b431b031))).map Grid.toRows)
private def box27029_13_gram82_run0 : Option (Grid 12) := box27029_13_gram82_run0Rows.map Grid.ofRows
private theorem box27029_13_gram82_run0_eq : (box27029_13_gram80_right.bind (run row27029Orientation.signs 32 0xa496a694a6b3a4b364b3ba536352325064a9a3b852a7ba75a3b463b4a6b365b3ba53a38250b1a2718271b72121806350325064a9a4b863b8a3b465b384b380b3b253b043637253b160b150b18271b431b031)) = box27029_13_gram82_run0 := by decide +kernel

private def box27029_13_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram82_run0.bind (run row27029Orientation.signs 9 0xa496a694a6b3a4b364b3ba536352325064a9))).map Grid.toRows)
private def box27029_13_gram82_run32 : Option (Grid 12) := box27029_13_gram82_run32Rows.map Grid.ofRows
private theorem box27029_13_gram82_run32_eq : (box27029_13_gram82_run0.bind (run row27029Orientation.signs 9 0xa496a694a6b3a4b364b3ba536352325064a9)) = box27029_13_gram82_run32 := by decide +kernel

private theorem box27029_13_gram82_run : box27029_13_gram80_right.bind (run row27029Orientation.signs 41 0xa496a694a6b3a4b364b3ba536352325064a9a3b852a7ba75a3b463b4a6b365b3ba53a38250b1a2718271b72121806350325064a9a4b863b8a3b465b384b380b3b253b043637253b160b150b18271b431b031) = box27029_13_gram82_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0xa496a694a6b3a4b364b3ba536352325064a9a3b852a7ba75a3b463b4a6b365b3ba53a38250b1a2718271b72121806350325064a9a4b863b8a3b465b384b380b3b253b043637253b160b150b18271b431b031 box27029_13_gram82_run0_eq (box27029_13_gram82_run32_eq)

def box27029_13_gram82 : Tree 12 := .close 41 0xa496a694a6b3a4b364b3ba536352325064a9a3b852a7ba75a3b463b4a6b365b3ba53a38250b1a2718271b72121806350325064a9a4b863b8a3b465b384b380b3b253b043637253b160b150b18271b431b031
private theorem box27029_13_gram82_checked : box27029_13_gram82.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram82_run (by decide +kernel)

def box27029_13_gram80 : Tree 12 := .split 39 0x73a5a3b4a3b1ba75a253a172a3b1b721218063b865a771b5a253a17276b186718271b7212180a3b571b58271b7212180a25382712180a3b482b3b253814380433250a4b884b353b150b1b431b031 3 11 (-45222501152586) box27029_13_gram81 box27029_13_gram82
private theorem box27029_13_gram80_checked : box27029_13_gram80.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram80_run box27029_13_gram80_left_eq box27029_13_gram80_right_eq box27029_13_gram81_checked box27029_13_gram82_checked

private def box27029_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram79_right.bind (run row27029Orientation.signs 17 0x65a7a175a4b384b354b3b04376b18671b451541073b871b561b550b1b781b431b031))).map Grid.toRows)
private def box27029_13_gram83_run0 : Option (Grid 12) := box27029_13_gram83_run0Rows.map Grid.ofRows
private theorem box27029_13_gram83_run0_eq : (box27029_13_gram79_right.bind (run row27029Orientation.signs 17 0x65a7a175a4b384b354b3b04376b18671b451541073b871b561b550b1b781b431b031)) = box27029_13_gram83_run0 := by decide +kernel

private theorem box27029_13_gram83_run : box27029_13_gram79_right.bind (run row27029Orientation.signs 17 0x65a7a175a4b384b354b3b04376b18671b451541073b871b561b550b1b781b431b031) = box27029_13_gram83_run0 :=
  box27029_13_gram83_run0_eq

private def box27029_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram83_run0 0 0 3 11 (-45222501152586) false).map Grid.toRows)
private def box27029_13_gram83_left : Option (Grid 12) := box27029_13_gram83_leftRows.map Grid.ofRows
private theorem box27029_13_gram83_left_eq : splitChild? row27029Orientation.signs box27029_13_gram83_run0 0 0 3 11 (-45222501152586) false = box27029_13_gram83_left := by decide +kernel

private def box27029_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram83_run0 0 0 3 11 (-45222501152586) true).map Grid.toRows)
private def box27029_13_gram83_right : Option (Grid 12) := box27029_13_gram83_rightRows.map Grid.ofRows
private theorem box27029_13_gram83_right_eq : splitChild? row27029Orientation.signs box27029_13_gram83_run0 0 0 3 11 (-45222501152586) true = box27029_13_gram83_right := by decide +kernel

private def box27029_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram83_left.bind (run row27029Orientation.signs 32 0x42b6b2a342b0b4a064a9a3b8a3b4a6b3b0436372a07276b170417431b4a074ba71b5ba75b275b783a072703152a774a573a5a4b3a2533250a3b8a37250b1a280325063b870b5a3b4a0b482b380b3b0438043a07250b1a481b45170313250a3b873b8a28770b584b382b381b3b04354b150b1b451b431b0313250))).map Grid.toRows)
private def box27029_13_gram84_run0 : Option (Grid 12) := box27029_13_gram84_run0Rows.map Grid.ofRows
private theorem box27029_13_gram84_run0_eq : (box27029_13_gram83_left.bind (run row27029Orientation.signs 32 0x42b6b2a342b0b4a064a9a3b8a3b4a6b3b0436372a07276b170417431b4a074ba71b5ba75b275b783a072703152a774a573a5a4b3a2533250a3b8a37250b1a280325063b870b5a3b4a0b482b380b3b0438043a07250b1a481b45170313250a3b873b8a28770b584b382b381b3b04354b150b1b451b431b0313250)) = box27029_13_gram84_run0 := by decide +kernel

private def box27029_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram84_run0.bind (run row27029Orientation.signs 29 0x42b6b2a342b0b4a064a9a3b8a3b4a6b3b0436372a07276b170417431b4a074ba71b5ba75b275b783a072703152a774a573a5a4b3a2533250a3b8))).map Grid.toRows)
private def box27029_13_gram84_run32 : Option (Grid 12) := box27029_13_gram84_run32Rows.map Grid.ofRows
private theorem box27029_13_gram84_run32_eq : (box27029_13_gram84_run0.bind (run row27029Orientation.signs 29 0x42b6b2a342b0b4a064a9a3b8a3b4a6b3b0436372a07276b170417431b4a074ba71b5ba75b275b783a072703152a774a573a5a4b3a2533250a3b8)) = box27029_13_gram84_run32 := by decide +kernel

private theorem box27029_13_gram84_run : box27029_13_gram83_left.bind (run row27029Orientation.signs 61 0x42b6b2a342b0b4a064a9a3b8a3b4a6b3b0436372a07276b170417431b4a074ba71b5ba75b275b783a072703152a774a573a5a4b3a2533250a3b8a37250b1a280325063b870b5a3b4a0b482b380b3b0438043a07250b1a481b45170313250a3b873b8a28770b584b382b381b3b04354b150b1b451b431b0313250) = box27029_13_gram84_run32 :=
  run_from_eq row27029Orientation.signs 32 29 0x42b6b2a342b0b4a064a9a3b8a3b4a6b3b0436372a07276b170417431b4a074ba71b5ba75b275b783a072703152a774a573a5a4b3a2533250a3b8a37250b1a280325063b870b5a3b4a0b482b380b3b0438043a07250b1a481b45170313250a3b873b8a28770b584b382b381b3b04354b150b1b451b431b0313250 box27029_13_gram84_run0_eq (box27029_13_gram84_run32_eq)

def box27029_13_gram84 : Tree 12 := .close 61 0x42b6b2a342b0b4a064a9a3b8a3b4a6b3b0436372a07276b170417431b4a074ba71b5ba75b275b783a072703152a774a573a5a4b3a2533250a3b8a37250b1a280325063b870b5a3b4a0b482b380b3b0438043a07250b1a481b45170313250a3b873b8a28770b584b382b381b3b04354b150b1b451b431b0313250
private theorem box27029_13_gram84_checked : box27029_13_gram84.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram84_run (by decide +kernel)

private def box27029_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram83_right.bind (run row27029Orientation.signs 32 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3826352a27121803250a3b465b3a4b382b3b253a372637250b1a280325063b8a28773b5a0b482b380b3b043804353b1a0b150b1b431b0313250))).map Grid.toRows)
private def box27029_13_gram85_run0 : Option (Grid 12) := box27029_13_gram85_run0Rows.map Grid.ofRows
private theorem box27029_13_gram85_run0_eq : (box27029_13_gram83_right.bind (run row27029Orientation.signs 32 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3826352a27121803250a3b465b3a4b382b3b253a372637250b1a280325063b8a28773b5a0b482b380b3b043804353b1a0b150b1b431b0313250)) = box27029_13_gram85_run0 := by decide +kernel

private def box27029_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram85_run0.bind (run row27029Orientation.signs 8 0xb064605465b364b354b36352605264a9))).map Grid.toRows)
private def box27029_13_gram85_run32 : Option (Grid 12) := box27029_13_gram85_run32Rows.map Grid.ofRows
private theorem box27029_13_gram85_run32_eq : (box27029_13_gram85_run0.bind (run row27029Orientation.signs 8 0xb064605465b364b354b36352605264a9)) = box27029_13_gram85_run32 := by decide +kernel

private theorem box27029_13_gram85_run : box27029_13_gram83_right.bind (run row27029Orientation.signs 40 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3826352a27121803250a3b465b3a4b382b3b253a372637250b1a280325063b8a28773b5a0b482b380b3b043804353b1a0b150b1b431b0313250) = box27029_13_gram85_run32 :=
  run_from_eq row27029Orientation.signs 32 8 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3826352a27121803250a3b465b3a4b382b3b253a372637250b1a280325063b8a28773b5a0b482b380b3b043804353b1a0b150b1b431b0313250 box27029_13_gram85_run0_eq (box27029_13_gram85_run32_eq)

def box27029_13_gram85 : Tree 12 := .close 40 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3826352a27121803250a3b465b3a4b382b3b253a372637250b1a280325063b8a28773b5a0b482b380b3b043804353b1a0b150b1b431b0313250
private theorem box27029_13_gram85_checked : box27029_13_gram85.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram85_run (by decide +kernel)

def box27029_13_gram83 : Tree 12 := .split 17 0x65a7a175a4b384b354b3b04376b18671b451541073b871b561b550b1b781b431b031 3 11 (-45222501152586) box27029_13_gram84 box27029_13_gram85
private theorem box27029_13_gram83_checked : box27029_13_gram83.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram83_run box27029_13_gram83_left_eq box27029_13_gram83_right_eq box27029_13_gram84_checked box27029_13_gram85_checked

def box27029_13_gram79 : Tree 12 := .split 5 0xb4515410a3b850b1b031 1 11 (136942582470395) box27029_13_gram80 box27029_13_gram83
private theorem box27029_13_gram79_checked : box27029_13_gram79.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram79_run box27029_13_gram79_left_eq box27029_13_gram79_right_eq box27029_13_gram80_checked box27029_13_gram83_checked

private def box27029_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram78_right.bind (run row27029Orientation.signs 17 0x218082b33210218082b3321063b88671218082b38143804384b3b431b410a3b8b031))).map Grid.toRows)
private def box27029_13_gram86_run0 : Option (Grid 12) := box27029_13_gram86_run0Rows.map Grid.ofRows
private theorem box27029_13_gram86_run0_eq : (box27029_13_gram78_right.bind (run row27029Orientation.signs 17 0x218082b33210218082b3321063b88671218082b38143804384b3b431b410a3b8b031)) = box27029_13_gram86_run0 := by decide +kernel

private theorem box27029_13_gram86_run : box27029_13_gram78_right.bind (run row27029Orientation.signs 17 0x218082b33210218082b3321063b88671218082b38143804384b3b431b410a3b8b031) = box27029_13_gram86_run0 :=
  box27029_13_gram86_run0_eq

private def box27029_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram86_run0 0 0 1 11 (136942582470395) false).map Grid.toRows)
private def box27029_13_gram86_left : Option (Grid 12) := box27029_13_gram86_leftRows.map Grid.ofRows
private theorem box27029_13_gram86_left_eq : splitChild? row27029Orientation.signs box27029_13_gram86_run0 0 0 1 11 (136942582470395) false = box27029_13_gram86_left := by decide +kernel

private def box27029_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram86_run0 0 0 1 11 (136942582470395) true).map Grid.toRows)
private def box27029_13_gram86_right : Option (Grid 12) := box27029_13_gram86_rightRows.map Grid.ofRows
private theorem box27029_13_gram86_right_eq : splitChild? row27029Orientation.signs box27029_13_gram86_run0 0 0 1 11 (136942582470395) true = box27029_13_gram86_right := by decide +kernel

private def box27029_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram86_left.bind (run row27029Orientation.signs 32 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271b721a2802180321064a9ba75a3b4a6b365b382b3b253a172a0b1b721a480a28021806350321063b8a3b5ba75a175a3b465b3a4b382b3b253a0826372a172a072a0b160b1a281708186718271b72132802180321073b5a1b571b582b38143804365b1b72161b03280218084b382b380b3b25376b153b160b150b1b431b0313210))).map Grid.toRows)
private def box27029_13_gram87_run0 : Option (Grid 12) := box27029_13_gram87_run0Rows.map Grid.ofRows
private theorem box27029_13_gram87_run0_eq : (box27029_13_gram86_left.bind (run row27029Orientation.signs 32 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271b721a2802180321064a9ba75a3b4a6b365b382b3b253a172a0b1b721a480a28021806350321063b8a3b5ba75a175a3b465b3a4b382b3b253a0826372a172a072a0b160b1a281708186718271b72132802180321073b5a1b571b582b38143804365b1b72161b03280218084b382b380b3b25376b153b160b150b1b431b0313210)) = box27029_13_gram87_run0 := by decide +kernel

private def box27029_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram87_run0.bind (run row27029Orientation.signs 32 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271b721a2802180321064a9ba75a3b4a6b365b382b3b253a172a0b1b721a480a28021806350321063b8a3b5ba75a175a3b465b3a4b382b3b253a0826372a172a072))).map Grid.toRows)
private def box27029_13_gram87_run32 : Option (Grid 12) := box27029_13_gram87_run32Rows.map Grid.ofRows
private theorem box27029_13_gram87_run32_eq : (box27029_13_gram87_run0.bind (run row27029Orientation.signs 32 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271b721a2802180321064a9ba75a3b4a6b365b382b3b253a172a0b1b721a480a28021806350321063b8a3b5ba75a175a3b465b3a4b382b3b253a0826372a172a072)) = box27029_13_gram87_run32 := by decide +kernel

private def box27029_13_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram87_run32.bind (run row27029Orientation.signs 32 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271))).map Grid.toRows)
private def box27029_13_gram87_run64 : Option (Grid 12) := box27029_13_gram87_run64Rows.map Grid.ofRows
private theorem box27029_13_gram87_run64_eq : (box27029_13_gram87_run32.bind (run row27029Orientation.signs 32 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271)) = box27029_13_gram87_run64 := by decide +kernel

private def box27029_13_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram87_run64.bind (run row27029Orientation.signs 4 0x312032a773a6a396))).map Grid.toRows)
private def box27029_13_gram87_run96 : Option (Grid 12) := box27029_13_gram87_run96Rows.map Grid.ofRows
private theorem box27029_13_gram87_run96_eq : (box27029_13_gram87_run64.bind (run row27029Orientation.signs 4 0x312032a773a6a396)) = box27029_13_gram87_run96 := by decide +kernel

private theorem box27029_13_gram87_run : box27029_13_gram86_left.bind (run row27029Orientation.signs 100 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271b721a2802180321064a9ba75a3b4a6b365b382b3b253a172a0b1b721a480a28021806350321063b8a3b5ba75a175a3b465b3a4b382b3b253a0826372a172a072a0b160b1a281708186718271b72132802180321073b5a1b571b582b38143804365b1b72161b03280218084b382b380b3b25376b153b160b150b1b431b0313210) = box27029_13_gram87_run96 :=
  run_from_eq row27029Orientation.signs 32 68 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271b721a2802180321064a9ba75a3b4a6b365b382b3b253a172a0b1b721a480a28021806350321063b8a3b5ba75a175a3b465b3a4b382b3b253a0826372a172a072a0b160b1a281708186718271b72132802180321073b5a1b571b582b38143804365b1b72161b03280218084b382b380b3b25376b153b160b150b1b431b0313210 box27029_13_gram87_run0_eq (run_from_eq row27029Orientation.signs 32 36 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271b721a2802180321064a9ba75a3b4a6b365b382b3b253a172a0b1b721a480a28021806350321063b8a3b5ba75a175a3b465b3a4b382b3b253a0826372a172a072 box27029_13_gram87_run32_eq (run_from_eq row27029Orientation.signs 32 4 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271 box27029_13_gram87_run64_eq (box27029_13_gram87_run96_eq)))

def box27029_13_gram87 : Tree 12 := .close 100 0x312032a773a6a39673b5326593b463b4a694b964a6b365b3a4b364b36352a3b1b72176212180321064a952a7ba75a3b463b4a6b365b3a4b364b382b3b253a17263526152a3b1a271b721a2802180321064a9ba75a3b4a6b365b382b3b253a172a0b1b721a480a28021806350321063b8a3b5ba75a175a3b465b3a4b382b3b253a0826372a172a072a0b160b1a281708186718271b72132802180321073b5a1b571b582b38143804365b1b72161b03280218084b382b380b3b25376b153b160b150b1b431b0313210
private theorem box27029_13_gram87_checked : box27029_13_gram87.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram87_run (by decide +kernel)

private def box27029_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram86_right.bind (run row27029Orientation.signs 32 0xb6436352321064a92175a6b365b3a4b364b3a3826352a2718271a3b571b5ba7565b3b7212180635032b865b3a2b382b3b25381438043637276b13250658773b5a3b485b3a4b384b353b150b1b781b281b431b031))).map Grid.toRows)
private def box27029_13_gram88_run0 : Option (Grid 12) := box27029_13_gram88_run0Rows.map Grid.ofRows
private theorem box27029_13_gram88_run0_eq : (box27029_13_gram86_right.bind (run row27029Orientation.signs 32 0xb6436352321064a92175a6b365b3a4b364b3a3826352a2718271a3b571b5ba7565b3b7212180635032b865b3a2b382b3b25381438043637276b13250658773b5a3b485b3a4b384b353b150b1b781b281b431b031)) = box27029_13_gram88_run0 := by decide +kernel

private def box27029_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram88_run0.bind (run row27029Orientation.signs 10 0xb6436352321064a92175a6b365b3a4b364b3a382))).map Grid.toRows)
private def box27029_13_gram88_run32 : Option (Grid 12) := box27029_13_gram88_run32Rows.map Grid.ofRows
private theorem box27029_13_gram88_run32_eq : (box27029_13_gram88_run0.bind (run row27029Orientation.signs 10 0xb6436352321064a92175a6b365b3a4b364b3a382)) = box27029_13_gram88_run32 := by decide +kernel

private theorem box27029_13_gram88_run : box27029_13_gram86_right.bind (run row27029Orientation.signs 42 0xb6436352321064a92175a6b365b3a4b364b3a3826352a2718271a3b571b5ba7565b3b7212180635032b865b3a2b382b3b25381438043637276b13250658773b5a3b485b3a4b384b353b150b1b781b281b431b031) = box27029_13_gram88_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0xb6436352321064a92175a6b365b3a4b364b3a3826352a2718271a3b571b5ba7565b3b7212180635032b865b3a2b382b3b25381438043637276b13250658773b5a3b485b3a4b384b353b150b1b781b281b431b031 box27029_13_gram88_run0_eq (box27029_13_gram88_run32_eq)

def box27029_13_gram88 : Tree 12 := .close 42 0xb6436352321064a92175a6b365b3a4b364b3a3826352a2718271a3b571b5ba7565b3b7212180635032b865b3a2b382b3b25381438043637276b13250658773b5a3b485b3a4b384b353b150b1b781b281b431b031
private theorem box27029_13_gram88_checked : box27029_13_gram88.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram88_run (by decide +kernel)

def box27029_13_gram86 : Tree 12 := .split 17 0x218082b33210218082b3321063b88671218082b38143804384b3b431b410a3b8b031 1 11 (136942582470395) box27029_13_gram87 box27029_13_gram88
private theorem box27029_13_gram86_checked : box27029_13_gram86.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram86_run box27029_13_gram86_left_eq box27029_13_gram86_right_eq box27029_13_gram87_checked box27029_13_gram88_checked

def box27029_13_gram78 : Tree 12 := .split 3 0xb451a051a1b5 3 11 (-39375764802500) box27029_13_gram79 box27029_13_gram86
private theorem box27029_13_gram78_checked : box27029_13_gram78.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram78_run box27029_13_gram78_left_eq box27029_13_gram78_right_eq box27029_13_gram79_checked box27029_13_gram86_checked

private def box27029_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram77_right.bind (run row27029Orientation.signs 10 0xa175a051541065a776b571b550b1b781b051b031))).map Grid.toRows)
private def box27029_13_gram89_run0 : Option (Grid 12) := box27029_13_gram89_run0Rows.map Grid.ofRows
private theorem box27029_13_gram89_run0_eq : (box27029_13_gram77_right.bind (run row27029Orientation.signs 10 0xa175a051541065a776b571b550b1b781b051b031)) = box27029_13_gram89_run0 := by decide +kernel

private theorem box27029_13_gram89_run : box27029_13_gram77_right.bind (run row27029Orientation.signs 10 0xa175a051541065a776b571b550b1b781b051b031) = box27029_13_gram89_run0 :=
  box27029_13_gram89_run0_eq

private def box27029_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram89_run0 0 0 3 11 (-39375764802500) false).map Grid.toRows)
private def box27029_13_gram89_left : Option (Grid 12) := box27029_13_gram89_leftRows.map Grid.ofRows
private theorem box27029_13_gram89_left_eq : splitChild? row27029Orientation.signs box27029_13_gram89_run0 0 0 3 11 (-39375764802500) false = box27029_13_gram89_left := by decide +kernel

private def box27029_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram89_run0 0 0 3 11 (-39375764802500) true).map Grid.toRows)
private def box27029_13_gram89_right : Option (Grid 12) := box27029_13_gram89_rightRows.map Grid.ofRows
private theorem box27029_13_gram89_right_eq : splitChild? row27029Orientation.signs box27029_13_gram89_run0 0 0 3 11 (-39375764802500) true = box27029_13_gram89_right := by decide +kernel

private def box27029_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram89_left.bind (run row27029Orientation.signs 32 0xb275a372a07252a7a2b3703173a5b27552a7a2b3b275a37252a7a2b3b275a3b4a4b082b3a07254b0a2803250a0b482b3a2538043a07250b1b451703154b03250a3b873b8a287a3b570b584b382b381b380b3b04350b1b431b031))).map Grid.toRows)
private def box27029_13_gram90_run0 : Option (Grid 12) := box27029_13_gram90_run0Rows.map Grid.ofRows
private theorem box27029_13_gram90_run0_eq : (box27029_13_gram89_left.bind (run row27029Orientation.signs 32 0xb275a372a07252a7a2b3703173a5b27552a7a2b3b275a37252a7a2b3b275a3b4a4b082b3a07254b0a2803250a0b482b3a2538043a07250b1b451703154b03250a3b873b8a287a3b570b584b382b381b380b3b04350b1b431b031)) = box27029_13_gram90_run0 := by decide +kernel

private def box27029_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram90_run0.bind (run row27029Orientation.signs 13 0xb275a372a07252a7a2b3703173a5b27552a7a2b3b275a37252a7))).map Grid.toRows)
private def box27029_13_gram90_run32 : Option (Grid 12) := box27029_13_gram90_run32Rows.map Grid.ofRows
private theorem box27029_13_gram90_run32_eq : (box27029_13_gram90_run0.bind (run row27029Orientation.signs 13 0xb275a372a07252a7a2b3703173a5b27552a7a2b3b275a37252a7)) = box27029_13_gram90_run32 := by decide +kernel

private theorem box27029_13_gram90_run : box27029_13_gram89_left.bind (run row27029Orientation.signs 45 0xb275a372a07252a7a2b3703173a5b27552a7a2b3b275a37252a7a2b3b275a3b4a4b082b3a07254b0a2803250a0b482b3a2538043a07250b1b451703154b03250a3b873b8a287a3b570b584b382b381b380b3b04350b1b431b031) = box27029_13_gram90_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0xb275a372a07252a7a2b3703173a5b27552a7a2b3b275a37252a7a2b3b275a3b4a4b082b3a07254b0a2803250a0b482b3a2538043a07250b1b451703154b03250a3b873b8a287a3b570b584b382b381b380b3b04350b1b431b031 box27029_13_gram90_run0_eq (box27029_13_gram90_run32_eq)

private def box27029_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram90_run32 0 0 1 11 (157518983431874) false).map Grid.toRows)
private def box27029_13_gram90_left : Option (Grid 12) := box27029_13_gram90_leftRows.map Grid.ofRows
private theorem box27029_13_gram90_left_eq : splitChild? row27029Orientation.signs box27029_13_gram90_run32 0 0 1 11 (157518983431874) false = box27029_13_gram90_left := by decide +kernel

private def box27029_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram90_run32 0 0 1 11 (157518983431874) true).map Grid.toRows)
private def box27029_13_gram90_right : Option (Grid 12) := box27029_13_gram90_rightRows.map Grid.ofRows
private theorem box27029_13_gram90_right_eq : splitChild? row27029Orientation.signs box27029_13_gram90_run32 0 0 1 11 (157518983431874) true = box27029_13_gram90_right := by decide +kernel

private def box27029_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram90_left.bind (run row27029Orientation.signs 32 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3b783a382a07282717031b4a021803250ba4064a973b871b570b573a5ba75b275a3b4a0b4a6b382b380a3b783b253a253b0436372a07250b18271b0417031a4b042b0b4a03250a3b863b852a773a52175a2b38043a382a372a07276b150b1867153417031325071b570b573a5a3b484b3a2b3b04354b150b1b451b051b431b031))).map Grid.toRows)
private def box27029_13_gram91_run0 : Option (Grid 12) := box27029_13_gram91_run0Rows.map Grid.ofRows
private theorem box27029_13_gram91_run0_eq : (box27029_13_gram90_left.bind (run row27029Orientation.signs 32 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3b783a382a07282717031b4a021803250ba4064a973b871b570b573a5ba75b275a3b4a0b4a6b382b380a3b783b253a253b0436372a07250b18271b0417031a4b042b0b4a03250a3b863b852a773a52175a2b38043a382a372a07276b150b1867153417031325071b570b573a5a3b484b3a2b3b04354b150b1b451b051b431b031)) = box27029_13_gram91_run0 := by decide +kernel

private def box27029_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram91_run0.bind (run row27029Orientation.signs 32 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3b783a382a07282717031b4a021803250ba4064a973b871b570b573a5ba75b275a3b4a0b4a6b382b380a3b783b253a253b0436372a07250b18271b0417031a4b0))).map Grid.toRows)
private def box27029_13_gram91_run32 : Option (Grid 12) := box27029_13_gram91_run32Rows.map Grid.ofRows
private theorem box27029_13_gram91_run32_eq : (box27029_13_gram91_run0.bind (run row27029Orientation.signs 32 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3b783a382a07282717031b4a021803250ba4064a973b871b570b573a5ba75b275a3b4a0b4a6b382b380a3b783b253a253b0436372a07250b18271b0417031a4b0)) = box27029_13_gram91_run32 := by decide +kernel

private def box27029_13_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram91_run32.bind (run row27029Orientation.signs 23 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3))).map Grid.toRows)
private def box27029_13_gram91_run64 : Option (Grid 12) := box27029_13_gram91_run64Rows.map Grid.ofRows
private theorem box27029_13_gram91_run64_eq : (box27029_13_gram91_run32.bind (run row27029Orientation.signs 23 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3)) = box27029_13_gram91_run64 := by decide +kernel

private theorem box27029_13_gram91_run : box27029_13_gram90_left.bind (run row27029Orientation.signs 87 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3b783a382a07282717031b4a021803250ba4064a973b871b570b573a5ba75b275a3b4a0b4a6b382b380a3b783b253a253b0436372a07250b18271b0417031a4b042b0b4a03250a3b863b852a773a52175a2b38043a382a372a07276b150b1867153417031325071b570b573a5a3b484b3a2b3b04354b150b1b451b051b431b031) = box27029_13_gram91_run64 :=
  run_from_eq row27029Orientation.signs 32 55 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3b783a382a07282717031b4a021803250ba4064a973b871b570b573a5ba75b275a3b4a0b4a6b382b380a3b783b253a253b0436372a07250b18271b0417031a4b042b0b4a03250a3b863b852a773a52175a2b38043a382a372a07276b150b1867153417031325071b570b573a5a3b484b3a2b3b04354b150b1b451b051b431b031 box27029_13_gram91_run0_eq (run_from_eq row27029Orientation.signs 32 23 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3b783a382a07282717031b4a021803250ba4064a973b871b570b573a5ba75b275a3b4a0b4a6b382b380a3b783b253a253b0436372a07250b18271b0417031a4b0 box27029_13_gram91_run32_eq (box27029_13_gram91_run64_eq))

def box27029_13_gram91 : Tree 12 := .close 87 0xa832a871a271827121803240a140423081208210321032a821a742b6a1b571b5a3b4a0b4a4b3a2b382b3b2a380a3b783a382a07282717031b4a021803250ba4064a973b871b570b573a5ba75b275a3b4a0b4a6b382b380a3b783b253a253b0436372a07250b18271b0417031a4b042b0b4a03250a3b863b852a773a52175a2b38043a382a372a07276b150b1867153417031325071b570b573a5a3b484b3a2b3b04354b150b1b451b051b431b031
private theorem box27029_13_gram91_checked : box27029_13_gram91.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram91_run (by decide +kernel)

private def box27029_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram90_right.bind (run row27029Orientation.signs 9 0xa0b4a07270b1b781b451b051b431b031a4b0))).map Grid.toRows)
private def box27029_13_gram92_run0 : Option (Grid 12) := box27029_13_gram92_run0Rows.map Grid.ofRows
private theorem box27029_13_gram92_run0_eq : (box27029_13_gram90_right.bind (run row27029Orientation.signs 9 0xa0b4a07270b1b781b451b051b431b031a4b0)) = box27029_13_gram92_run0 := by decide +kernel

private theorem box27029_13_gram92_run : box27029_13_gram90_right.bind (run row27029Orientation.signs 9 0xa0b4a07270b1b781b451b051b431b031a4b0) = box27029_13_gram92_run0 :=
  box27029_13_gram92_run0_eq

def box27029_13_gram92 : Tree 12 := .close 9 0xa0b4a07270b1b781b451b051b431b031a4b0
private theorem box27029_13_gram92_checked : box27029_13_gram92.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram92_run (by decide +kernel)

def box27029_13_gram90 : Tree 12 := .split 45 0xb275a372a07252a7a2b3703173a5b27552a7a2b3b275a37252a7a2b3b275a3b4a4b082b3a07254b0a2803250a0b482b3a2538043a07250b1b451703154b03250a3b873b8a287a3b570b584b382b381b380b3b04350b1b431b031 1 11 (157518983431874) box27029_13_gram91 box27029_13_gram92
private theorem box27029_13_gram90_checked : box27029_13_gram90.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram90_run box27029_13_gram90_left_eq box27029_13_gram90_right_eq box27029_13_gram91_checked box27029_13_gram92_checked

private def box27029_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram89_right.bind (run row27029Orientation.signs 19 0x2180325054b382b380b350b1b451325054b3b053804350b1b451a3b884b381b3b053b043b431))).map Grid.toRows)
private def box27029_13_gram93_run0 : Option (Grid 12) := box27029_13_gram93_run0Rows.map Grid.ofRows
private theorem box27029_13_gram93_run0_eq : (box27029_13_gram89_right.bind (run row27029Orientation.signs 19 0x2180325054b382b380b350b1b451325054b3b053804350b1b451a3b884b381b3b053b043b431)) = box27029_13_gram93_run0 := by decide +kernel

private theorem box27029_13_gram93_run : box27029_13_gram89_right.bind (run row27029Orientation.signs 19 0x2180325054b382b380b350b1b451325054b3b053804350b1b451a3b884b381b3b053b043b431) = box27029_13_gram93_run0 :=
  box27029_13_gram93_run0_eq

private def box27029_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram93_run0 0 0 1 11 (157518983431874) false).map Grid.toRows)
private def box27029_13_gram93_left : Option (Grid 12) := box27029_13_gram93_leftRows.map Grid.ofRows
private theorem box27029_13_gram93_left_eq : splitChild? row27029Orientation.signs box27029_13_gram93_run0 0 0 1 11 (157518983431874) false = box27029_13_gram93_left := by decide +kernel

private def box27029_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram93_run0 0 0 1 11 (157518983431874) true).map Grid.toRows)
private def box27029_13_gram93_right : Option (Grid 12) := box27029_13_gram93_rightRows.map Grid.ofRows
private theorem box27029_13_gram93_right_eq : splitChild? row27029Orientation.signs box27029_13_gram93_run0 0 0 1 11 (157518983431874) true = box27029_13_gram93_right := by decide +kernel

private def box27029_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram93_left.bind (run row27029Orientation.signs 32 0x312021b5326563b465b3b263635264a963b4a6b365b3635264a963b4a6b365b3635264a9a6b365b3a4b3637273a5a382a3b0a082a3b13250a2b382b3b253a172a07250b17081b27182712180325063b82175a0b482b380b3a283b253b043804350b18671b451325071b5a3b4a4b384b354b3b04350b1b451b431b031))).map Grid.toRows)
private def box27029_13_gram94_run0 : Option (Grid 12) := box27029_13_gram94_run0Rows.map Grid.ofRows
private theorem box27029_13_gram94_run0_eq : (box27029_13_gram93_left.bind (run row27029Orientation.signs 32 0x312021b5326563b465b3b263635264a963b4a6b365b3635264a963b4a6b365b3635264a9a6b365b3a4b3637273a5a382a3b0a082a3b13250a2b382b3b253a172a07250b17081b27182712180325063b82175a0b482b380b3a283b253b043804350b18671b451325071b5a3b4a4b384b354b3b04350b1b451b431b031)) = box27029_13_gram94_run0 := by decide +kernel

private def box27029_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram94_run0.bind (run row27029Orientation.signs 30 0x312021b5326563b465b3b263635264a963b4a6b365b3635264a963b4a6b365b3635264a9a6b365b3a4b3637273a5a382a3b0a082a3b13250a2b382b3))).map Grid.toRows)
private def box27029_13_gram94_run32 : Option (Grid 12) := box27029_13_gram94_run32Rows.map Grid.ofRows
private theorem box27029_13_gram94_run32_eq : (box27029_13_gram94_run0.bind (run row27029Orientation.signs 30 0x312021b5326563b465b3b263635264a963b4a6b365b3635264a963b4a6b365b3635264a9a6b365b3a4b3637273a5a382a3b0a082a3b13250a2b382b3)) = box27029_13_gram94_run32 := by decide +kernel

private theorem box27029_13_gram94_run : box27029_13_gram93_left.bind (run row27029Orientation.signs 62 0x312021b5326563b465b3b263635264a963b4a6b365b3635264a963b4a6b365b3635264a9a6b365b3a4b3637273a5a382a3b0a082a3b13250a2b382b3b253a172a07250b17081b27182712180325063b82175a0b482b380b3a283b253b043804350b18671b451325071b5a3b4a4b384b354b3b04350b1b451b431b031) = box27029_13_gram94_run32 :=
  run_from_eq row27029Orientation.signs 32 30 0x312021b5326563b465b3b263635264a963b4a6b365b3635264a963b4a6b365b3635264a9a6b365b3a4b3637273a5a382a3b0a082a3b13250a2b382b3b253a172a07250b17081b27182712180325063b82175a0b482b380b3a283b253b043804350b18671b451325071b5a3b4a4b384b354b3b04350b1b451b431b031 box27029_13_gram94_run0_eq (box27029_13_gram94_run32_eq)

def box27029_13_gram94 : Tree 12 := .close 62 0x312021b5326563b465b3b263635264a963b4a6b365b3635264a963b4a6b365b3635264a9a6b365b3a4b3637273a5a382a3b0a082a3b13250a2b382b3b253a172a07250b17081b27182712180325063b82175a0b482b380b3a283b253b043804350b18671b451325071b5a3b4a4b384b354b3b04350b1b451b431b031
private theorem box27029_13_gram94_checked : box27029_13_gram94.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram94_run (by decide +kernel)

private def box27029_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram93_right.bind (run row27029Orientation.signs 15 0x8271821021a7a1b5ba75a2b381b380b3805285b150b1b781b281b051b031))).map Grid.toRows)
private def box27029_13_gram95_run0 : Option (Grid 12) := box27029_13_gram95_run0Rows.map Grid.ofRows
private theorem box27029_13_gram95_run0_eq : (box27029_13_gram93_right.bind (run row27029Orientation.signs 15 0x8271821021a7a1b5ba75a2b381b380b3805285b150b1b781b281b051b031)) = box27029_13_gram95_run0 := by decide +kernel

private theorem box27029_13_gram95_run : box27029_13_gram93_right.bind (run row27029Orientation.signs 15 0x8271821021a7a1b5ba75a2b381b380b3805285b150b1b781b281b051b031) = box27029_13_gram95_run0 :=
  box27029_13_gram95_run0_eq

def box27029_13_gram95 : Tree 12 := .close 15 0x8271821021a7a1b5ba75a2b381b380b3805285b150b1b781b281b051b031
private theorem box27029_13_gram95_checked : box27029_13_gram95.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram95_run (by decide +kernel)

def box27029_13_gram93 : Tree 12 := .split 19 0x2180325054b382b380b350b1b451325054b3b053804350b1b451a3b884b381b3b053b043b431 1 11 (157518983431874) box27029_13_gram94 box27029_13_gram95
private theorem box27029_13_gram93_checked : box27029_13_gram93.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram93_run box27029_13_gram93_left_eq box27029_13_gram93_right_eq box27029_13_gram94_checked box27029_13_gram95_checked

def box27029_13_gram89 : Tree 12 := .split 10 0xa175a051541065a776b571b550b1b781b051b031 3 11 (-39375764802500) box27029_13_gram90 box27029_13_gram93
private theorem box27029_13_gram89_checked : box27029_13_gram89.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram89_run box27029_13_gram89_left_eq box27029_13_gram89_right_eq box27029_13_gram90_checked box27029_13_gram93_checked

def box27029_13_gram77 : Tree 12 := .split 0 0x0 1 11 (147230782951135) box27029_13_gram78 box27029_13_gram89
theorem box27029_13_gram77_checked : box27029_13_gram77.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram77_run box27029_13_gram77_left_eq box27029_13_gram77_right_eq box27029_13_gram78_checked box27029_13_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
