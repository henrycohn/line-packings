module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds

/-! # Gram checks for row 12286 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12286_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram14_right.bind (run row12286Orientation.signs 10 0x213032102130b0623260608264a5869582959265))).map Grid.toRows)
private def box12286_15_gram30_run0 : Option (Grid 12) := box12286_15_gram30_run0Rows.map Grid.ofRows
private theorem box12286_15_gram30_run0_eq : (box12286_15_gram14_right.bind (run row12286Orientation.signs 10 0x213032102130b0623260608264a5869582959265)) = box12286_15_gram30_run0 := by decide +kernel

private theorem box12286_15_gram30_run : box12286_15_gram14_right.bind (run row12286Orientation.signs 10 0x213032102130b0623260608264a5869582959265) = box12286_15_gram30_run0 :=
  box12286_15_gram30_run0_eq

private def box12286_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram30_run0 0 0 6 11 (-91220593733214) false).map Grid.toRows)
private def box12286_15_gram30_left : Option (Grid 12) := box12286_15_gram30_leftRows.map Grid.ofRows
private theorem box12286_15_gram30_left_eq : splitChild? row12286Orientation.signs box12286_15_gram30_run0 0 0 6 11 (-91220593733214) false = box12286_15_gram30_left := by decide +kernel

private def box12286_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram30_run0 0 0 6 11 (-91220593733214) true).map Grid.toRows)
private def box12286_15_gram30_right : Option (Grid 12) := box12286_15_gram30_rightRows.map Grid.ofRows
private theorem box12286_15_gram30_right_eq : splitChild? row12286Orientation.signs box12286_15_gram30_run0 0 0 6 11 (-91220593733214) true = box12286_15_gram30_right := by decide +kernel

private theorem box12286_15_gram31_run : box12286_15_gram30_left.bind (run row12286Orientation.signs 0 0x0) = box12286_15_gram30_left :=
  run_from_zero row12286Orientation.signs 0 box12286_15_gram30_left

private def box12286_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram30_left 0 0 5 6 (111548204751174) false).map Grid.toRows)
private def box12286_15_gram31_left : Option (Grid 12) := box12286_15_gram31_leftRows.map Grid.ofRows
private theorem box12286_15_gram31_left_eq : splitChild? row12286Orientation.signs box12286_15_gram30_left 0 0 5 6 (111548204751174) false = box12286_15_gram31_left := by decide +kernel

private def box12286_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram30_left 0 0 5 6 (111548204751174) true).map Grid.toRows)
private def box12286_15_gram31_right : Option (Grid 12) := box12286_15_gram31_rightRows.map Grid.ofRows
private theorem box12286_15_gram31_right_eq : splitChild? row12286Orientation.signs box12286_15_gram30_left 0 0 5 6 (111548204751174) true = box12286_15_gram31_right := by decide +kernel

private def box12286_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram31_left.bind (run row12286Orientation.signs 32 0x32865142425121306320321032862130632032103286213063203210328621306320321032862130632032102130321021303210514221305360326051205086426560824296869582959265))).map Grid.toRows)
private def box12286_15_gram32_run0 : Option (Grid 12) := box12286_15_gram32_run0Rows.map Grid.ofRows
private theorem box12286_15_gram32_run0_eq : (box12286_15_gram31_left.bind (run row12286Orientation.signs 32 0x32865142425121306320321032862130632032103286213063203210328621306320321032862130632032102130321021303210514221305360326051205086426560824296869582959265)) = box12286_15_gram32_run0 := by decide +kernel

private def box12286_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram32_run0.bind (run row12286Orientation.signs 6 0x328651424251213063203210))).map Grid.toRows)
private def box12286_15_gram32_run32 : Option (Grid 12) := box12286_15_gram32_run32Rows.map Grid.ofRows
private theorem box12286_15_gram32_run32_eq : (box12286_15_gram32_run0.bind (run row12286Orientation.signs 6 0x328651424251213063203210)) = box12286_15_gram32_run32 := by decide +kernel

private theorem box12286_15_gram32_run : box12286_15_gram31_left.bind (run row12286Orientation.signs 38 0x32865142425121306320321032862130632032103286213063203210328621306320321032862130632032102130321021303210514221305360326051205086426560824296869582959265) = box12286_15_gram32_run32 :=
  run_from_eq row12286Orientation.signs 32 6 0x32865142425121306320321032862130632032103286213063203210328621306320321032862130632032102130321021303210514221305360326051205086426560824296869582959265 box12286_15_gram32_run0_eq (box12286_15_gram32_run32_eq)

private def box12286_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram32_run32 0 0 6 11 (-101444630696483) false).map Grid.toRows)
private def box12286_15_gram32_left : Option (Grid 12) := box12286_15_gram32_leftRows.map Grid.ofRows
private theorem box12286_15_gram32_left_eq : splitChild? row12286Orientation.signs box12286_15_gram32_run32 0 0 6 11 (-101444630696483) false = box12286_15_gram32_left := by decide +kernel

private def box12286_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram32_run32 0 0 6 11 (-101444630696483) true).map Grid.toRows)
private def box12286_15_gram32_right : Option (Grid 12) := box12286_15_gram32_rightRows.map Grid.ofRows
private theorem box12286_15_gram32_right_eq : splitChild? row12286Orientation.signs box12286_15_gram32_run32 0 0 6 11 (-101444630696483) true = box12286_15_gram32_right := by decide +kernel

private def box12286_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram32_left.bind (run row12286Orientation.signs 32 0x71a661a46452a1424271613021306320321074a642963286a17661a4a172a142726174514251613021306320321064b9a7b675b672b63286b985b86551424251213063203210))).map Grid.toRows)
private def box12286_15_gram33_run0 : Option (Grid 12) := box12286_15_gram33_run0Rows.map Grid.ofRows
private theorem box12286_15_gram33_run0_eq : (box12286_15_gram32_left.bind (run row12286Orientation.signs 32 0x71a661a46452a1424271613021306320321074a642963286a17661a4a172a142726174514251613021306320321064b9a7b675b672b63286b985b86551424251213063203210)) = box12286_15_gram33_run0 := by decide +kernel

private def box12286_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram33_run0.bind (run row12286Orientation.signs 3 0x71a661a46452))).map Grid.toRows)
private def box12286_15_gram33_run32 : Option (Grid 12) := box12286_15_gram33_run32Rows.map Grid.ofRows
private theorem box12286_15_gram33_run32_eq : (box12286_15_gram33_run0.bind (run row12286Orientation.signs 3 0x71a661a46452)) = box12286_15_gram33_run32 := by decide +kernel

private theorem box12286_15_gram33_run : box12286_15_gram32_left.bind (run row12286Orientation.signs 35 0x71a661a46452a1424271613021306320321074a642963286a17661a4a172a142726174514251613021306320321064b9a7b675b672b63286b985b86551424251213063203210) = box12286_15_gram33_run32 :=
  run_from_eq row12286Orientation.signs 32 3 0x71a661a46452a1424271613021306320321074a642963286a17661a4a172a142726174514251613021306320321064b9a7b675b672b63286b985b86551424251213063203210 box12286_15_gram33_run0_eq (box12286_15_gram33_run32_eq)

def box12286_15_gram33 : Tree 12 := .close 35 0x71a661a46452a1424271613021306320321074a642963286a17661a4a172a142726174514251613021306320321064b9a7b675b672b63286b985b86551424251213063203210
private theorem box12286_15_gram33_checked : box12286_15_gram33.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram33_run (by decide +kernel)

private def box12286_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram32_right.bind (run row12286Orientation.signs 32 0x974191b674a6b1a671a6b176a176916591a461a45174a142514264517421213074a642963286a17661a4a142a132745164514251a3216130213063203210a37561a4a172a14251427261425161302130a9b7a3b7a7b697b6a5b675b672b65386328663203210))).map Grid.toRows)
private def box12286_15_gram34_run0 : Option (Grid 12) := box12286_15_gram34_run0Rows.map Grid.ofRows
private theorem box12286_15_gram34_run0_eq : (box12286_15_gram32_right.bind (run row12286Orientation.signs 32 0x974191b674a6b1a671a6b176a176916591a461a45174a142514264517421213074a642963286a17661a4a142a132745164514251a3216130213063203210a37561a4a172a14251427261425161302130a9b7a3b7a7b697b6a5b675b672b65386328663203210)) = box12286_15_gram34_run0 := by decide +kernel

private def box12286_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram34_run0.bind (run row12286Orientation.signs 19 0x974191b674a6b1a671a6b176a176916591a461a45174a142514264517421213074a642963286))).map Grid.toRows)
private def box12286_15_gram34_run32 : Option (Grid 12) := box12286_15_gram34_run32Rows.map Grid.ofRows
private theorem box12286_15_gram34_run32_eq : (box12286_15_gram34_run0.bind (run row12286Orientation.signs 19 0x974191b674a6b1a671a6b176a176916591a461a45174a142514264517421213074a642963286)) = box12286_15_gram34_run32 := by decide +kernel

private theorem box12286_15_gram34_run : box12286_15_gram32_right.bind (run row12286Orientation.signs 51 0x974191b674a6b1a671a6b176a176916591a461a45174a142514264517421213074a642963286a17661a4a142a132745164514251a3216130213063203210a37561a4a172a14251427261425161302130a9b7a3b7a7b697b6a5b675b672b65386328663203210) = box12286_15_gram34_run32 :=
  run_from_eq row12286Orientation.signs 32 19 0x974191b674a6b1a671a6b176a176916591a461a45174a142514264517421213074a642963286a17661a4a142a132745164514251a3216130213063203210a37561a4a172a14251427261425161302130a9b7a3b7a7b697b6a5b675b672b65386328663203210 box12286_15_gram34_run0_eq (box12286_15_gram34_run32_eq)

def box12286_15_gram34 : Tree 12 := .close 51 0x974191b674a6b1a671a6b176a176916591a461a45174a142514264517421213074a642963286a17661a4a142a132745164514251a3216130213063203210a37561a4a172a14251427261425161302130a9b7a3b7a7b697b6a5b675b672b65386328663203210
private theorem box12286_15_gram34_checked : box12286_15_gram34.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram34_run (by decide +kernel)

def box12286_15_gram32 : Tree 12 := .split 38 0x32865142425121306320321032862130632032103286213063203210328621306320321032862130632032102130321021303210514221305360326051205086426560824296869582959265 6 11 (-101444630696483) box12286_15_gram33 box12286_15_gram34
private theorem box12286_15_gram32_checked : box12286_15_gram32.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram32_run box12286_15_gram32_left_eq box12286_15_gram32_right_eq box12286_15_gram33_checked box12286_15_gram34_checked

private def box12286_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram31_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_15_gram35_run0 : Option (Grid 12) := box12286_15_gram35_run0Rows.map Grid.ofRows
private theorem box12286_15_gram35_run0_eq : (box12286_15_gram31_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_15_gram35_run0 := by decide +kernel

private theorem box12286_15_gram35_run : box12286_15_gram31_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_15_gram35_run0 :=
  box12286_15_gram35_run0_eq

def box12286_15_gram35 : Tree 12 := .close 1 0xb065
private theorem box12286_15_gram35_checked : box12286_15_gram35.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram35_run (by decide +kernel)

def box12286_15_gram31 : Tree 12 := .split 0 0x0 5 6 (111548204751174) box12286_15_gram32 box12286_15_gram35
private theorem box12286_15_gram31_checked : box12286_15_gram31.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram31_run box12286_15_gram31_left_eq box12286_15_gram31_right_eq box12286_15_gram32_checked box12286_15_gram35_checked

private def box12286_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram30_right.bind (run row12286Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box12286_15_gram36_run0 : Option (Grid 12) := box12286_15_gram36_run0Rows.map Grid.ofRows
private theorem box12286_15_gram36_run0_eq : (box12286_15_gram30_right.bind (run row12286Orientation.signs 3 0x321021303210)) = box12286_15_gram36_run0 := by decide +kernel

private theorem box12286_15_gram36_run : box12286_15_gram30_right.bind (run row12286Orientation.signs 3 0x321021303210) = box12286_15_gram36_run0 :=
  box12286_15_gram36_run0_eq

private def box12286_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram36_run0 0 0 5 6 (111548204751174) false).map Grid.toRows)
private def box12286_15_gram36_left : Option (Grid 12) := box12286_15_gram36_leftRows.map Grid.ofRows
private theorem box12286_15_gram36_left_eq : splitChild? row12286Orientation.signs box12286_15_gram36_run0 0 0 5 6 (111548204751174) false = box12286_15_gram36_left := by decide +kernel

private def box12286_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram36_run0 0 0 5 6 (111548204751174) true).map Grid.toRows)
private def box12286_15_gram36_right : Option (Grid 12) := box12286_15_gram36_rightRows.map Grid.ofRows
private theorem box12286_15_gram36_right_eq : splitChild? row12286Orientation.signs box12286_15_gram36_run0 0 0 5 6 (111548204751174) true = box12286_15_gram36_right := by decide +kernel

private def box12286_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram36_left.bind (run row12286Orientation.signs 32 0x32862130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321021304310321021303210213040315360326051205086426540656082508242965086869582959265))).map Grid.toRows)
private def box12286_15_gram37_run0 : Option (Grid 12) := box12286_15_gram37_run0Rows.map Grid.ofRows
private theorem box12286_15_gram37_run0_eq : (box12286_15_gram36_left.bind (run row12286Orientation.signs 32 0x32862130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321021304310321021303210213040315360326051205086426540656082508242965086869582959265)) = box12286_15_gram37_run0 := by decide +kernel

private def box12286_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram37_run0.bind (run row12286Orientation.signs 12 0x328621306320321032862130632032103286213063203210))).map Grid.toRows)
private def box12286_15_gram37_run32 : Option (Grid 12) := box12286_15_gram37_run32Rows.map Grid.ofRows
private theorem box12286_15_gram37_run32_eq : (box12286_15_gram37_run0.bind (run row12286Orientation.signs 12 0x328621306320321032862130632032103286213063203210)) = box12286_15_gram37_run32 := by decide +kernel

private theorem box12286_15_gram37_run : box12286_15_gram36_left.bind (run row12286Orientation.signs 44 0x32862130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321021304310321021303210213040315360326051205086426540656082508242965086869582959265) = box12286_15_gram37_run32 :=
  run_from_eq row12286Orientation.signs 32 12 0x32862130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321021304310321021303210213040315360326051205086426540656082508242965086869582959265 box12286_15_gram37_run0_eq (box12286_15_gram37_run32_eq)

private def box12286_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram37_run32 0 0 6 11 (-80996556769946) false).map Grid.toRows)
private def box12286_15_gram37_left : Option (Grid 12) := box12286_15_gram37_leftRows.map Grid.ofRows
private theorem box12286_15_gram37_left_eq : splitChild? row12286Orientation.signs box12286_15_gram37_run32 0 0 6 11 (-80996556769946) false = box12286_15_gram37_left := by decide +kernel

private def box12286_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram37_run32 0 0 6 11 (-80996556769946) true).map Grid.toRows)
private def box12286_15_gram37_right : Option (Grid 12) := box12286_15_gram37_rightRows.map Grid.ofRows
private theorem box12286_15_gram37_right_eq : splitChild? row12286Orientation.signs box12286_15_gram37_run32 0 0 6 11 (-80996556769946) true = box12286_15_gram37_right := by decide +kernel

private def box12286_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram37_left.bind (run row12286Orientation.signs 32 0x4296538632866451435161a46452a142514242512130632032105386328651424251213063203210328651424251213063203210328651422130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321032866130213063203210a3b7a7b63286213063203210))).map Grid.toRows)
private def box12286_15_gram38_run0 : Option (Grid 12) := box12286_15_gram38_run0Rows.map Grid.ofRows
private theorem box12286_15_gram38_run0_eq : (box12286_15_gram37_left.bind (run row12286Orientation.signs 32 0x4296538632866451435161a46452a142514242512130632032105386328651424251213063203210328651424251213063203210328651422130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321032866130213063203210a3b7a7b63286213063203210)) = box12286_15_gram38_run0 := by decide +kernel

private def box12286_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram38_run0.bind (run row12286Orientation.signs 30 0x4296538632866451435161a46452a1425142425121306320321053863286514242512130632032103286514242512130632032103286514221306320))).map Grid.toRows)
private def box12286_15_gram38_run32 : Option (Grid 12) := box12286_15_gram38_run32Rows.map Grid.ofRows
private theorem box12286_15_gram38_run32_eq : (box12286_15_gram38_run0.bind (run row12286Orientation.signs 30 0x4296538632866451435161a46452a1425142425121306320321053863286514242512130632032103286514242512130632032103286514221306320)) = box12286_15_gram38_run32 := by decide +kernel

private theorem box12286_15_gram38_run : box12286_15_gram37_left.bind (run row12286Orientation.signs 62 0x4296538632866451435161a46452a142514242512130632032105386328651424251213063203210328651424251213063203210328651422130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321032866130213063203210a3b7a7b63286213063203210) = box12286_15_gram38_run32 :=
  run_from_eq row12286Orientation.signs 32 30 0x4296538632866451435161a46452a142514242512130632032105386328651424251213063203210328651424251213063203210328651422130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321032866130213063203210a3b7a7b63286213063203210 box12286_15_gram38_run0_eq (box12286_15_gram38_run32_eq)

private def box12286_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram38_run32 0 0 5 6 (102621834104337) false).map Grid.toRows)
private def box12286_15_gram38_left : Option (Grid 12) := box12286_15_gram38_leftRows.map Grid.ofRows
private theorem box12286_15_gram38_left_eq : splitChild? row12286Orientation.signs box12286_15_gram38_run32 0 0 5 6 (102621834104337) false = box12286_15_gram38_left := by decide +kernel

private def box12286_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram38_run32 0 0 5 6 (102621834104337) true).map Grid.toRows)
private def box12286_15_gram38_right : Option (Grid 12) := box12286_15_gram38_rightRows.map Grid.ofRows
private theorem box12286_15_gram38_right_eq : splitChild? row12286Orientation.signs box12286_15_gram38_run32 0 0 5 6 (102621834104337) true = box12286_15_gram38_right := by decide +kernel

private def box12286_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram38_left.bind (run row12286Orientation.signs 22 0xa241213042b9b4a6b496b2963286a17686958295b965b2659265635461546453514243216130213063203210))).map Grid.toRows)
private def box12286_15_gram39_run0 : Option (Grid 12) := box12286_15_gram39_run0Rows.map Grid.ofRows
private theorem box12286_15_gram39_run0_eq : (box12286_15_gram38_left.bind (run row12286Orientation.signs 22 0xa241213042b9b4a6b496b2963286a17686958295b965b2659265635461546453514243216130213063203210)) = box12286_15_gram39_run0 := by decide +kernel

private theorem box12286_15_gram39_run : box12286_15_gram38_left.bind (run row12286Orientation.signs 22 0xa241213042b9b4a6b496b2963286a17686958295b965b2659265635461546453514243216130213063203210) = box12286_15_gram39_run0 :=
  box12286_15_gram39_run0_eq

def box12286_15_gram39 : Tree 12 := .close 22 0xa241213042b9b4a6b496b2963286a17686958295b965b2659265635461546453514243216130213063203210
private theorem box12286_15_gram39_checked : box12286_15_gram39.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram39_run (by decide +kernel)

private def box12286_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram38_right.bind (run row12286Orientation.signs 19 0xa5737543a342534242515421432121305120a5b675b674a64296538632865086869582959265))).map Grid.toRows)
private def box12286_15_gram40_run0 : Option (Grid 12) := box12286_15_gram40_run0Rows.map Grid.ofRows
private theorem box12286_15_gram40_run0_eq : (box12286_15_gram38_right.bind (run row12286Orientation.signs 19 0xa5737543a342534242515421432121305120a5b675b674a64296538632865086869582959265)) = box12286_15_gram40_run0 := by decide +kernel

private theorem box12286_15_gram40_run : box12286_15_gram38_right.bind (run row12286Orientation.signs 19 0xa5737543a342534242515421432121305120a5b675b674a64296538632865086869582959265) = box12286_15_gram40_run0 :=
  box12286_15_gram40_run0_eq

def box12286_15_gram40 : Tree 12 := .close 19 0xa5737543a342534242515421432121305120a5b675b674a64296538632865086869582959265
private theorem box12286_15_gram40_checked : box12286_15_gram40.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram40_run (by decide +kernel)

def box12286_15_gram38 : Tree 12 := .split 62 0x4296538632866451435161a46452a142514242512130632032105386328651424251213063203210328651424251213063203210328651422130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321032866130213063203210a3b7a7b63286213063203210 5 6 (102621834104337) box12286_15_gram39 box12286_15_gram40
private theorem box12286_15_gram38_checked : box12286_15_gram38.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram38_run box12286_15_gram38_left_eq box12286_15_gram38_right_eq box12286_15_gram39_checked box12286_15_gram40_checked

private def box12286_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram37_right.bind (run row12286Orientation.signs 21 0x6031631061bab186b176b86561a4a194a172917272616130b120a9b7a7b697b672b6b296b086b895b965))).map Grid.toRows)
private def box12286_15_gram41_run0 : Option (Grid 12) := box12286_15_gram41_run0Rows.map Grid.ofRows
private theorem box12286_15_gram41_run0_eq : (box12286_15_gram37_right.bind (run row12286Orientation.signs 21 0x6031631061bab186b176b86561a4a194a172917272616130b120a9b7a7b697b672b6b296b086b895b965)) = box12286_15_gram41_run0 := by decide +kernel

private theorem box12286_15_gram41_run : box12286_15_gram37_right.bind (run row12286Orientation.signs 21 0x6031631061bab186b176b86561a4a194a172917272616130b120a9b7a7b697b672b6b296b086b895b965) = box12286_15_gram41_run0 :=
  box12286_15_gram41_run0_eq

def box12286_15_gram41 : Tree 12 := .close 21 0x6031631061bab186b176b86561a4a194a172917272616130b120a9b7a7b697b672b6b296b086b895b965
private theorem box12286_15_gram41_checked : box12286_15_gram41.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram41_run (by decide +kernel)

def box12286_15_gram37 : Tree 12 := .split 44 0x32862130632032103286213063203210328621306320321032862130632032103286213063203210328621306320321021304310321021303210213040315360326051205086426540656082508242965086869582959265 6 11 (-80996556769946) box12286_15_gram38 box12286_15_gram41
private theorem box12286_15_gram37_checked : box12286_15_gram37.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram37_run box12286_15_gram37_left_eq box12286_15_gram37_right_eq box12286_15_gram38_checked box12286_15_gram41_checked

private def box12286_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram36_right.bind (run row12286Orientation.signs 32 0x863263206310321061bab186b1768165619464529152a1425142425121305142326061306320b1205120b086508642a56082a5b6429664a586958295b865b2659265))).map Grid.toRows)
private def box12286_15_gram42_run0 : Option (Grid 12) := box12286_15_gram42_run0Rows.map Grid.ofRows
private theorem box12286_15_gram42_run0_eq : (box12286_15_gram36_right.bind (run row12286Orientation.signs 32 0x863263206310321061bab186b1768165619464529152a1425142425121305142326061306320b1205120b086508642a56082a5b6429664a586958295b865b2659265)) = box12286_15_gram42_run0 := by decide +kernel

private def box12286_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram42_run0.bind (run row12286Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12286_15_gram42_run32 : Option (Grid 12) := box12286_15_gram42_run32Rows.map Grid.ofRows
private theorem box12286_15_gram42_run32_eq : (box12286_15_gram42_run0.bind (run row12286Orientation.signs 1 0x8632)) = box12286_15_gram42_run32 := by decide +kernel

private theorem box12286_15_gram42_run : box12286_15_gram36_right.bind (run row12286Orientation.signs 33 0x863263206310321061bab186b1768165619464529152a1425142425121305142326061306320b1205120b086508642a56082a5b6429664a586958295b865b2659265) = box12286_15_gram42_run32 :=
  run_from_eq row12286Orientation.signs 32 1 0x863263206310321061bab186b1768165619464529152a1425142425121305142326061306320b1205120b086508642a56082a5b6429664a586958295b865b2659265 box12286_15_gram42_run0_eq (box12286_15_gram42_run32_eq)

def box12286_15_gram42 : Tree 12 := .close 33 0x863263206310321061bab186b1768165619464529152a1425142425121305142326061306320b1205120b086508642a56082a5b6429664a586958295b865b2659265
private theorem box12286_15_gram42_checked : box12286_15_gram42.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram42_run (by decide +kernel)

def box12286_15_gram36 : Tree 12 := .split 3 0x321021303210 5 6 (111548204751174) box12286_15_gram37 box12286_15_gram42
private theorem box12286_15_gram36_checked : box12286_15_gram36.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram36_run box12286_15_gram36_left_eq box12286_15_gram36_right_eq box12286_15_gram37_checked box12286_15_gram42_checked

def box12286_15_gram30 : Tree 12 := .split 10 0x213032102130b0623260608264a5869582959265 6 11 (-91220593733214) box12286_15_gram31 box12286_15_gram36
theorem box12286_15_gram30_checked : box12286_15_gram30.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram30_run box12286_15_gram30_left_eq box12286_15_gram30_right_eq box12286_15_gram31_checked box12286_15_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
