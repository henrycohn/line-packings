module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds

/-! # Gram checks for row 27029 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27029_9_gram1_run0 : Option (Grid 12) := box27029_9_gram1_run0Rows.map Grid.ofRows
private theorem box27029_9_gram1_run0_eq : (box27029_9_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_9_gram1_run0 := by decide +kernel

private theorem box27029_9_gram1_run : box27029_9_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_9_gram1_run0 :=
  box27029_9_gram1_run0_eq

private def box27029_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram1_run0 0 0 3 11 (-98648326336694) false).map Grid.toRows)
private def box27029_9_gram1_left : Option (Grid 12) := box27029_9_gram1_leftRows.map Grid.ofRows
private theorem box27029_9_gram1_left_eq : splitChild? row27029Orientation.signs box27029_9_gram1_run0 0 0 3 11 (-98648326336694) false = box27029_9_gram1_left := by decide +kernel

private def box27029_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram1_run0 0 0 3 11 (-98648326336694) true).map Grid.toRows)
private def box27029_9_gram1_right : Option (Grid 12) := box27029_9_gram1_rightRows.map Grid.ofRows
private theorem box27029_9_gram1_right_eq : splitChild? row27029Orientation.signs box27029_9_gram1_run0 0 0 3 11 (-98648326336694) true = box27029_9_gram1_right := by decide +kernel

private def box27029_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753))).map Grid.toRows)
private def box27029_9_gram2_run0 : Option (Grid 12) := box27029_9_gram2_run0Rows.map Grid.ofRows
private theorem box27029_9_gram2_run0_eq : (box27029_9_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753)) = box27029_9_gram2_run0 := by decide +kernel

private theorem box27029_9_gram2_run : box27029_9_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753) = box27029_9_gram2_run0 :=
  box27029_9_gram2_run0_eq

private def box27029_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram2_run0 0 0 1 11 (78149006856064) false).map Grid.toRows)
private def box27029_9_gram2_left : Option (Grid 12) := box27029_9_gram2_leftRows.map Grid.ofRows
private theorem box27029_9_gram2_left_eq : splitChild? row27029Orientation.signs box27029_9_gram2_run0 0 0 1 11 (78149006856064) false = box27029_9_gram2_left := by decide +kernel

private def box27029_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram2_run0 0 0 1 11 (78149006856064) true).map Grid.toRows)
private def box27029_9_gram2_right : Option (Grid 12) := box27029_9_gram2_rightRows.map Grid.ofRows
private theorem box27029_9_gram2_right_eq : splitChild? row27029Orientation.signs box27029_9_gram2_run0 0 0 1 11 (78149006856064) true = box27029_9_gram2_right := by decide +kernel

private def box27029_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram2_left.bind (run row27029Orientation.signs 14 0x41a5a475a17554a15471a4517431741073b8a1b571b5ba75b781b751))).map Grid.toRows)
private def box27029_9_gram3_run0 : Option (Grid 12) := box27029_9_gram3_run0Rows.map Grid.ofRows
private theorem box27029_9_gram3_run0_eq : (box27029_9_gram2_left.bind (run row27029Orientation.signs 14 0x41a5a475a17554a15471a4517431741073b8a1b571b5ba75b781b751)) = box27029_9_gram3_run0 := by decide +kernel

private theorem box27029_9_gram3_run : box27029_9_gram2_left.bind (run row27029Orientation.signs 14 0x41a5a475a17554a15471a4517431741073b8a1b571b5ba75b781b751) = box27029_9_gram3_run0 :=
  box27029_9_gram3_run0_eq

def box27029_9_gram3 : Tree 12 := .close 14 0x41a5a475a17554a15471a4517431741073b8a1b571b5ba75b781b751
private theorem box27029_9_gram3_checked : box27029_9_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram3_run (by decide +kernel)

private theorem box27029_9_gram4_run : box27029_9_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_9_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_9_gram2_right

private def box27029_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram2_right 0 0 3 11 (-136313786074084) false).map Grid.toRows)
private def box27029_9_gram4_left : Option (Grid 12) := box27029_9_gram4_leftRows.map Grid.ofRows
private theorem box27029_9_gram4_left_eq : splitChild? row27029Orientation.signs box27029_9_gram2_right 0 0 3 11 (-136313786074084) false = box27029_9_gram4_left := by decide +kernel

private def box27029_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram2_right 0 0 3 11 (-136313786074084) true).map Grid.toRows)
private def box27029_9_gram4_right : Option (Grid 12) := box27029_9_gram4_rightRows.map Grid.ofRows
private theorem box27029_9_gram4_right_eq : splitChild? row27029Orientation.signs box27029_9_gram2_right 0 0 3 11 (-136313786074084) true = box27029_9_gram4_right := by decide +kernel

private def box27029_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_9_gram5_run0 : Option (Grid 12) := box27029_9_gram5_run0Rows.map Grid.ofRows
private theorem box27029_9_gram5_run0_eq : (box27029_9_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_9_gram5_run0 := by decide +kernel

private theorem box27029_9_gram5_run : box27029_9_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_9_gram5_run0 :=
  box27029_9_gram5_run0_eq

def box27029_9_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_9_gram5_checked : box27029_9_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram5_run (by decide +kernel)

private def box27029_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram4_right.bind (run row27029Orientation.signs 4 0xb041a051b043b431))).map Grid.toRows)
private def box27029_9_gram6_run0 : Option (Grid 12) := box27029_9_gram6_run0Rows.map Grid.ofRows
private theorem box27029_9_gram6_run0_eq : (box27029_9_gram4_right.bind (run row27029Orientation.signs 4 0xb041a051b043b431)) = box27029_9_gram6_run0 := by decide +kernel

private theorem box27029_9_gram6_run : box27029_9_gram4_right.bind (run row27029Orientation.signs 4 0xb041a051b043b431) = box27029_9_gram6_run0 :=
  box27029_9_gram6_run0_eq

private def box27029_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram6_run0 0 0 1 11 (99704546081360) false).map Grid.toRows)
private def box27029_9_gram6_left : Option (Grid 12) := box27029_9_gram6_leftRows.map Grid.ofRows
private theorem box27029_9_gram6_left_eq : splitChild? row27029Orientation.signs box27029_9_gram6_run0 0 0 1 11 (99704546081360) false = box27029_9_gram6_left := by decide +kernel

private def box27029_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram6_run0 0 0 1 11 (99704546081360) true).map Grid.toRows)
private def box27029_9_gram6_right : Option (Grid 12) := box27029_9_gram6_rightRows.map Grid.ofRows
private theorem box27029_9_gram6_right_eq : splitChild? row27029Orientation.signs box27029_9_gram6_run0 0 0 1 11 (99704546081360) true = box27029_9_gram6_right := by decide +kernel

private def box27029_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram6_left.bind (run row27029Orientation.signs 20 0xa341a431a143a341a4b884b3b4a0a1b5ba75a0b1b751b041b4a0a1b571b5ba75b781b751b431b031))).map Grid.toRows)
private def box27029_9_gram7_run0 : Option (Grid 12) := box27029_9_gram7_run0Rows.map Grid.ofRows
private theorem box27029_9_gram7_run0_eq : (box27029_9_gram6_left.bind (run row27029Orientation.signs 20 0xa341a431a143a341a4b884b3b4a0a1b5ba75a0b1b751b041b4a0a1b571b5ba75b781b751b431b031)) = box27029_9_gram7_run0 := by decide +kernel

private theorem box27029_9_gram7_run : box27029_9_gram6_left.bind (run row27029Orientation.signs 20 0xa341a431a143a341a4b884b3b4a0a1b5ba75a0b1b751b041b4a0a1b571b5ba75b781b751b431b031) = box27029_9_gram7_run0 :=
  box27029_9_gram7_run0_eq

def box27029_9_gram7 : Tree 12 := .close 20 0xa341a431a143a341a4b884b3b4a0a1b5ba75a0b1b751b041b4a0a1b571b5ba75b781b751b431b031
private theorem box27029_9_gram7_checked : box27029_9_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram7_run (by decide +kernel)

private def box27029_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a0b4b041b431b031a4b0))).map Grid.toRows)
private def box27029_9_gram8_run0 : Option (Grid 12) := box27029_9_gram8_run0Rows.map Grid.ofRows
private theorem box27029_9_gram8_run0_eq : (box27029_9_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a0b4b041b431b031a4b0)) = box27029_9_gram8_run0 := by decide +kernel

private theorem box27029_9_gram8_run : box27029_9_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a0b4b041b431b031a4b0) = box27029_9_gram8_run0 :=
  box27029_9_gram8_run0_eq

def box27029_9_gram8 : Tree 12 := .close 8 0xa143a341a4b0a0b4b041b431b031a4b0
private theorem box27029_9_gram8_checked : box27029_9_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram8_run (by decide +kernel)

def box27029_9_gram6 : Tree 12 := .split 4 0xb041a051b043b431 1 11 (99704546081360) box27029_9_gram7 box27029_9_gram8
private theorem box27029_9_gram6_checked : box27029_9_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram6_run box27029_9_gram6_left_eq box27029_9_gram6_right_eq box27029_9_gram7_checked box27029_9_gram8_checked

def box27029_9_gram4 : Tree 12 := .split 0 0x0 3 11 (-136313786074084) box27029_9_gram5 box27029_9_gram6
private theorem box27029_9_gram4_checked : box27029_9_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram4_run box27029_9_gram4_left_eq box27029_9_gram4_right_eq box27029_9_gram5_checked box27029_9_gram6_checked

def box27029_9_gram2 : Tree 12 := .split 6 0xa0537031a3b873b8b483b753 1 11 (78149006856064) box27029_9_gram3 box27029_9_gram4
private theorem box27029_9_gram2_checked : box27029_9_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram2_run box27029_9_gram2_left_eq box27029_9_gram2_right_eq box27029_9_gram3_checked box27029_9_gram4_checked

private theorem box27029_9_gram9_run : box27029_9_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_9_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_9_gram1_right

private def box27029_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram1_right 0 0 1 11 (78149006856064) false).map Grid.toRows)
private def box27029_9_gram9_left : Option (Grid 12) := box27029_9_gram9_leftRows.map Grid.ofRows
private theorem box27029_9_gram9_left_eq : splitChild? row27029Orientation.signs box27029_9_gram1_right 0 0 1 11 (78149006856064) false = box27029_9_gram9_left := by decide +kernel

private def box27029_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram1_right 0 0 1 11 (78149006856064) true).map Grid.toRows)
private def box27029_9_gram9_right : Option (Grid 12) := box27029_9_gram9_rightRows.map Grid.ofRows
private theorem box27029_9_gram9_right_eq : splitChild? row27029Orientation.signs box27029_9_gram1_right 0 0 1 11 (78149006856064) true = box27029_9_gram9_right := by decide +kernel

private def box27029_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram9_left.bind (run row27029Orientation.signs 32 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b0517621502121305310321032959354925495a3904376b14271a341423174a59354a4519341502161b021b054105310321091a4a451b051502121b0541050b1b271b051b031502121b0b3a8b051a341b0315021b3a891a554a1a451a341b041b43195bab2a7ba75a175b4a1b751b451a4514210a1b571b521b5ba75b175b781b751))).map Grid.toRows)
private def box27029_9_gram10_run0 : Option (Grid 12) := box27029_9_gram10_run0Rows.map Grid.ofRows
private theorem box27029_9_gram10_run0_eq : (box27029_9_gram9_left.bind (run row27029Orientation.signs 32 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b0517621502121305310321032959354925495a3904376b14271a341423174a59354a4519341502161b021b054105310321091a4a451b051502121b0541050b1b271b051b031502121b0b3a8b051a341b0315021b3a891a554a1a451a341b041b43195bab2a7ba75a175b4a1b751b451a4514210a1b571b521b5ba75b175b781b751)) = box27029_9_gram10_run0 := by decide +kernel

private def box27029_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram10_run0.bind (run row27029Orientation.signs 32 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b0517621502121305310321032959354925495a3904376b14271a341423174a59354a4519341502161b021b054105310321091a4a451b051502121b0541050b1b271))).map Grid.toRows)
private def box27029_9_gram10_run32 : Option (Grid 12) := box27029_9_gram10_run32Rows.map Grid.ofRows
private theorem box27029_9_gram10_run32_eq : (box27029_9_gram10_run0.bind (run row27029Orientation.signs 32 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b0517621502121305310321032959354925495a3904376b14271a341423174a59354a4519341502161b021b054105310321091a4a451b051502121b0541050b1b271)) = box27029_9_gram10_run32 := by decide +kernel

private def box27029_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram10_run32.bind (run row27029Orientation.signs 26 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b051))).map Grid.toRows)
private def box27029_9_gram10_run64 : Option (Grid 12) := box27029_9_gram10_run64Rows.map Grid.ofRows
private theorem box27029_9_gram10_run64_eq : (box27029_9_gram10_run32.bind (run row27029Orientation.signs 26 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b051)) = box27029_9_gram10_run64 := by decide +kernel

private theorem box27029_9_gram10_run : box27029_9_gram9_left.bind (run row27029Orientation.signs 90 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b0517621502121305310321032959354925495a3904376b14271a341423174a59354a4519341502161b021b054105310321091a4a451b051502121b0541050b1b271b051b031502121b0b3a8b051a341b0315021b3a891a554a1a451a341b041b43195bab2a7ba75a175b4a1b751b451a4514210a1b571b521b5ba75b175b781b751) = box27029_9_gram10_run64 :=
  run_from_eq row27029Orientation.signs 32 58 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b0517621502121305310321032959354925495a3904376b14271a341423174a59354a4519341502161b021b054105310321091a4a451b051502121b0541050b1b271b051b031502121b0b3a8b051a341b0315021b3a891a554a1a451a341b041b43195bab2a7ba75a175b4a1b751b451a4514210a1b571b521b5ba75b175b781b751 box27029_9_gram10_run0_eq (run_from_eq row27029Orientation.signs 32 26 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b0517621502121305310321032959354925495a3904376b14271a341423174a59354a4519341502161b021b054105310321091a4a451b051502121b0541050b1b271 box27029_9_gram10_run32_eq (box27029_9_gram10_run64_eq))

def box27029_9_gram10 : Tree 12 := .close 90 0x904390629352954260b1b05142315321502161b03240214042303210619797a591a5429532959354905495a3925391439352b0517621502121305310321032959354925495a3904376b14271a341423174a59354a4519341502161b021b054105310321091a4a451b051502121b0541050b1b271b051b031502121b0b3a8b051a341b0315021b3a891a554a1a451a341b041b43195bab2a7ba75a175b4a1b751b451a4514210a1b571b521b5ba75b175b781b751
private theorem box27029_9_gram10_checked : box27029_9_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram10_run (by decide +kernel)

private def box27029_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram9_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_9_gram11_run0 : Option (Grid 12) := box27029_9_gram11_run0Rows.map Grid.ofRows
private theorem box27029_9_gram11_run0_eq : (box27029_9_gram9_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_9_gram11_run0 := by decide +kernel

private theorem box27029_9_gram11_run : box27029_9_gram9_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_9_gram11_run0 :=
  box27029_9_gram11_run0_eq

private def box27029_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram11_run0 0 0 3 11 (-60982866599304) false).map Grid.toRows)
private def box27029_9_gram11_left : Option (Grid 12) := box27029_9_gram11_leftRows.map Grid.ofRows
private theorem box27029_9_gram11_left_eq : splitChild? row27029Orientation.signs box27029_9_gram11_run0 0 0 3 11 (-60982866599304) false = box27029_9_gram11_left := by decide +kernel

private def box27029_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram11_run0 0 0 3 11 (-60982866599304) true).map Grid.toRows)
private def box27029_9_gram11_right : Option (Grid 12) := box27029_9_gram11_rightRows.map Grid.ofRows
private theorem box27029_9_gram11_right_eq : splitChild? row27029Orientation.signs box27029_9_gram11_run0 0 0 3 11 (-60982866599304) true = box27029_9_gram11_right := by decide +kernel

private theorem box27029_9_gram12_run : box27029_9_gram11_left.bind (run row27029Orientation.signs 0 0x0) = box27029_9_gram11_left :=
  run_from_zero row27029Orientation.signs 0 box27029_9_gram11_left

private def box27029_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram11_left 0 0 1 11 (99704546081360) false).map Grid.toRows)
private def box27029_9_gram12_left : Option (Grid 12) := box27029_9_gram12_leftRows.map Grid.ofRows
private theorem box27029_9_gram12_left_eq : splitChild? row27029Orientation.signs box27029_9_gram11_left 0 0 1 11 (99704546081360) false = box27029_9_gram12_left := by decide +kernel

private def box27029_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram11_left 0 0 1 11 (99704546081360) true).map Grid.toRows)
private def box27029_9_gram12_right : Option (Grid 12) := box27029_9_gram12_rightRows.map Grid.ofRows
private theorem box27029_9_gram12_right_eq : splitChild? row27029Orientation.signs box27029_9_gram11_left 0 0 1 11 (99704546081360) true = box27029_9_gram12_right := by decide +kernel

private def box27029_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram12_left.bind (run row27029Orientation.signs 4 0xa1b5b751a051b781))).map Grid.toRows)
private def box27029_9_gram13_run0 : Option (Grid 12) := box27029_9_gram13_run0Rows.map Grid.ofRows
private theorem box27029_9_gram13_run0_eq : (box27029_9_gram12_left.bind (run row27029Orientation.signs 4 0xa1b5b751a051b781)) = box27029_9_gram13_run0 := by decide +kernel

private theorem box27029_9_gram13_run : box27029_9_gram12_left.bind (run row27029Orientation.signs 4 0xa1b5b751a051b781) = box27029_9_gram13_run0 :=
  box27029_9_gram13_run0_eq

private def box27029_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram13_run0 0 0 3 11 (-79815596467999) false).map Grid.toRows)
private def box27029_9_gram13_left : Option (Grid 12) := box27029_9_gram13_leftRows.map Grid.ofRows
private theorem box27029_9_gram13_left_eq : splitChild? row27029Orientation.signs box27029_9_gram13_run0 0 0 3 11 (-79815596467999) false = box27029_9_gram13_left := by decide +kernel

private def box27029_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram13_run0 0 0 3 11 (-79815596467999) true).map Grid.toRows)
private def box27029_9_gram13_right : Option (Grid 12) := box27029_9_gram13_rightRows.map Grid.ofRows
private theorem box27029_9_gram13_right_eq : splitChild? row27029Orientation.signs box27029_9_gram13_run0 0 0 3 11 (-79815596467999) true = box27029_9_gram13_right := by decide +kernel

private def box27029_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram13_left.bind (run row27029Orientation.signs 5 0xa3b873b884b3b483b431))).map Grid.toRows)
private def box27029_9_gram14_run0 : Option (Grid 12) := box27029_9_gram14_run0Rows.map Grid.ofRows
private theorem box27029_9_gram14_run0_eq : (box27029_9_gram13_left.bind (run row27029Orientation.signs 5 0xa3b873b884b3b483b431)) = box27029_9_gram14_run0 := by decide +kernel

private theorem box27029_9_gram14_run : box27029_9_gram13_left.bind (run row27029Orientation.signs 5 0xa3b873b884b3b483b431) = box27029_9_gram14_run0 :=
  box27029_9_gram14_run0_eq

private def box27029_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram14_run0 0 0 1 11 (88926776468712) false).map Grid.toRows)
private def box27029_9_gram14_left : Option (Grid 12) := box27029_9_gram14_leftRows.map Grid.ofRows
private theorem box27029_9_gram14_left_eq : splitChild? row27029Orientation.signs box27029_9_gram14_run0 0 0 1 11 (88926776468712) false = box27029_9_gram14_left := by decide +kernel

private def box27029_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram14_run0 0 0 1 11 (88926776468712) true).map Grid.toRows)
private def box27029_9_gram14_right : Option (Grid 12) := box27029_9_gram14_rightRows.map Grid.ofRows
private theorem box27029_9_gram14_right_eq : splitChild? row27029Orientation.signs box27029_9_gram14_run0 0 0 1 11 (88926776468712) true = box27029_9_gram14_right := by decide +kernel

private def box27029_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram14_left.bind (run row27029Orientation.signs 26 0x53a4a4b354b3b4a35471a341b431a4317431a4b0b4a0a3b873b8a1b871b5ba75a37581b37483a05373b153b1a0b1b781b751b031))).map Grid.toRows)
private def box27029_9_gram15_run0 : Option (Grid 12) := box27029_9_gram15_run0Rows.map Grid.ofRows
private theorem box27029_9_gram15_run0_eq : (box27029_9_gram14_left.bind (run row27029Orientation.signs 26 0x53a4a4b354b3b4a35471a341b431a4317431a4b0b4a0a3b873b8a1b871b5ba75a37581b37483a05373b153b1a0b1b781b751b031)) = box27029_9_gram15_run0 := by decide +kernel

private theorem box27029_9_gram15_run : box27029_9_gram14_left.bind (run row27029Orientation.signs 26 0x53a4a4b354b3b4a35471a341b431a4317431a4b0b4a0a3b873b8a1b871b5ba75a37581b37483a05373b153b1a0b1b781b751b031) = box27029_9_gram15_run0 :=
  box27029_9_gram15_run0_eq

def box27029_9_gram15 : Tree 12 := .close 26 0x53a4a4b354b3b4a35471a341b431a4317431a4b0b4a0a3b873b8a1b871b5ba75a37581b37483a05373b153b1a0b1b781b751b031
private theorem box27029_9_gram15_checked : box27029_9_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram15_run (by decide +kernel)

private def box27029_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram14_right.bind (run row27029Orientation.signs 17 0xa1b5ba43a143a341a4b8a3b8a1b5ba7584b3b751b431b4a0a05353b1a0b1b051b031))).map Grid.toRows)
private def box27029_9_gram16_run0 : Option (Grid 12) := box27029_9_gram16_run0Rows.map Grid.ofRows
private theorem box27029_9_gram16_run0_eq : (box27029_9_gram14_right.bind (run row27029Orientation.signs 17 0xa1b5ba43a143a341a4b8a3b8a1b5ba7584b3b751b431b4a0a05353b1a0b1b051b031)) = box27029_9_gram16_run0 := by decide +kernel

private theorem box27029_9_gram16_run : box27029_9_gram14_right.bind (run row27029Orientation.signs 17 0xa1b5ba43a143a341a4b8a3b8a1b5ba7584b3b751b431b4a0a05353b1a0b1b051b031) = box27029_9_gram16_run0 :=
  box27029_9_gram16_run0_eq

def box27029_9_gram16 : Tree 12 := .close 17 0xa1b5ba43a143a341a4b8a3b8a1b5ba7584b3b751b431b4a0a05353b1a0b1b051b031
private theorem box27029_9_gram16_checked : box27029_9_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram16_run (by decide +kernel)

def box27029_9_gram14 : Tree 12 := .split 5 0xa3b873b884b3b483b431 1 11 (88926776468712) box27029_9_gram15 box27029_9_gram16
private theorem box27029_9_gram14_checked : box27029_9_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram14_run box27029_9_gram14_left_eq box27029_9_gram14_right_eq box27029_9_gram15_checked box27029_9_gram16_checked

private def box27029_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram13_right.bind (run row27029Orientation.signs 21 0x321095bab9a321b093b4a341b431b031b043b4a1a451a3b8ba75a175b75171b5b781b45181b3b253b431))).map Grid.toRows)
private def box27029_9_gram17_run0 : Option (Grid 12) := box27029_9_gram17_run0Rows.map Grid.ofRows
private theorem box27029_9_gram17_run0_eq : (box27029_9_gram13_right.bind (run row27029Orientation.signs 21 0x321095bab9a321b093b4a341b431b031b043b4a1a451a3b8ba75a175b75171b5b781b45181b3b253b431)) = box27029_9_gram17_run0 := by decide +kernel

private theorem box27029_9_gram17_run : box27029_9_gram13_right.bind (run row27029Orientation.signs 21 0x321095bab9a321b093b4a341b431b031b043b4a1a451a3b8ba75a175b75171b5b781b45181b3b253b431) = box27029_9_gram17_run0 :=
  box27029_9_gram17_run0_eq

private def box27029_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram17_run0 0 0 1 11 (88926776468712) false).map Grid.toRows)
private def box27029_9_gram17_left : Option (Grid 12) := box27029_9_gram17_leftRows.map Grid.ofRows
private theorem box27029_9_gram17_left_eq : splitChild? row27029Orientation.signs box27029_9_gram17_run0 0 0 1 11 (88926776468712) false = box27029_9_gram17_left := by decide +kernel

private def box27029_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram17_run0 0 0 1 11 (88926776468712) true).map Grid.toRows)
private def box27029_9_gram17_right : Option (Grid 12) := box27029_9_gram17_rightRows.map Grid.ofRows
private theorem box27029_9_gram17_right_eq : splitChild? row27029Orientation.signs box27029_9_gram17_run0 0 0 1 11 (88926776468712) true = box27029_9_gram17_right := by decide +kernel

private def box27029_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram17_left.bind (run row27029Orientation.signs 11 0x92b6b9a39253b210935495a354b1a3b153b1b431b031))).map Grid.toRows)
private def box27029_9_gram18_run0 : Option (Grid 12) := box27029_9_gram18_run0Rows.map Grid.ofRows
private theorem box27029_9_gram18_run0_eq : (box27029_9_gram17_left.bind (run row27029Orientation.signs 11 0x92b6b9a39253b210935495a354b1a3b153b1b431b031)) = box27029_9_gram18_run0 := by decide +kernel

private theorem box27029_9_gram18_run : box27029_9_gram17_left.bind (run row27029Orientation.signs 11 0x92b6b9a39253b210935495a354b1a3b153b1b431b031) = box27029_9_gram18_run0 :=
  box27029_9_gram18_run0_eq

def box27029_9_gram18 : Tree 12 := .close 11 0x92b6b9a39253b210935495a354b1a3b153b1b431b031
private theorem box27029_9_gram18_checked : box27029_9_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram18_run (by decide +kernel)

private def box27029_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram17_right.bind (run row27029Orientation.signs 32 0xb943b492b9629352b2818271423121303210b2964295329593a4a394a4b3b9a395a3b95392539352423121303210a3b871b53295ba75a3b493a4a4b395a39253b78121b095baa3b8ba75a3b493b4a4b354b381b3b25354b153b1b751b431b031))).map Grid.toRows)
private def box27029_9_gram19_run0 : Option (Grid 12) := box27029_9_gram19_run0Rows.map Grid.ofRows
private theorem box27029_9_gram19_run0_eq : (box27029_9_gram17_right.bind (run row27029Orientation.signs 32 0xb943b492b9629352b2818271423121303210b2964295329593a4a394a4b3b9a395a3b95392539352423121303210a3b871b53295ba75a3b493a4a4b395a39253b78121b095baa3b8ba75a3b493b4a4b354b381b3b25354b153b1b751b431b031)) = box27029_9_gram19_run0 := by decide +kernel

private def box27029_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram19_run0.bind (run row27029Orientation.signs 16 0xb943b492b9629352b2818271423121303210b2964295329593a4a394a4b3b9a3))).map Grid.toRows)
private def box27029_9_gram19_run32 : Option (Grid 12) := box27029_9_gram19_run32Rows.map Grid.ofRows
private theorem box27029_9_gram19_run32_eq : (box27029_9_gram19_run0.bind (run row27029Orientation.signs 16 0xb943b492b9629352b2818271423121303210b2964295329593a4a394a4b3b9a3)) = box27029_9_gram19_run32 := by decide +kernel

private theorem box27029_9_gram19_run : box27029_9_gram17_right.bind (run row27029Orientation.signs 48 0xb943b492b9629352b2818271423121303210b2964295329593a4a394a4b3b9a395a3b95392539352423121303210a3b871b53295ba75a3b493a4a4b395a39253b78121b095baa3b8ba75a3b493b4a4b354b381b3b25354b153b1b751b431b031) = box27029_9_gram19_run32 :=
  run_from_eq row27029Orientation.signs 32 16 0xb943b492b9629352b2818271423121303210b2964295329593a4a394a4b3b9a395a3b95392539352423121303210a3b871b53295ba75a3b493a4a4b395a39253b78121b095baa3b8ba75a3b493b4a4b354b381b3b25354b153b1b751b431b031 box27029_9_gram19_run0_eq (box27029_9_gram19_run32_eq)

def box27029_9_gram19 : Tree 12 := .close 48 0xb943b492b9629352b2818271423121303210b2964295329593a4a394a4b3b9a395a3b95392539352423121303210a3b871b53295ba75a3b493a4a4b395a39253b78121b095baa3b8ba75a3b493b4a4b354b381b3b25354b153b1b751b431b031
private theorem box27029_9_gram19_checked : box27029_9_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram19_run (by decide +kernel)

def box27029_9_gram17 : Tree 12 := .split 21 0x321095bab9a321b093b4a341b431b031b043b4a1a451a3b8ba75a175b75171b5b781b45181b3b253b431 1 11 (88926776468712) box27029_9_gram18 box27029_9_gram19
private theorem box27029_9_gram17_checked : box27029_9_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram17_run box27029_9_gram17_left_eq box27029_9_gram17_right_eq box27029_9_gram18_checked box27029_9_gram19_checked

def box27029_9_gram13 : Tree 12 := .split 4 0xa1b5b751a051b781 3 11 (-79815596467999) box27029_9_gram14 box27029_9_gram17
private theorem box27029_9_gram13_checked : box27029_9_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram13_run box27029_9_gram13_left_eq box27029_9_gram13_right_eq box27029_9_gram14_checked box27029_9_gram17_checked

private def box27029_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram12_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_9_gram20_run0 : Option (Grid 12) := box27029_9_gram20_run0Rows.map Grid.ofRows
private theorem box27029_9_gram20_run0_eq : (box27029_9_gram12_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_9_gram20_run0 := by decide +kernel

private theorem box27029_9_gram20_run : box27029_9_gram12_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_9_gram20_run0 :=
  box27029_9_gram20_run0_eq

private def box27029_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram20_run0 0 0 3 11 (-79815596467999) false).map Grid.toRows)
private def box27029_9_gram20_left : Option (Grid 12) := box27029_9_gram20_leftRows.map Grid.ofRows
private theorem box27029_9_gram20_left_eq : splitChild? row27029Orientation.signs box27029_9_gram20_run0 0 0 3 11 (-79815596467999) false = box27029_9_gram20_left := by decide +kernel

private def box27029_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram20_run0 0 0 3 11 (-79815596467999) true).map Grid.toRows)
private def box27029_9_gram20_right : Option (Grid 12) := box27029_9_gram20_rightRows.map Grid.ofRows
private theorem box27029_9_gram20_right_eq : splitChild? row27029Orientation.signs box27029_9_gram20_run0 0 0 3 11 (-79815596467999) true = box27029_9_gram20_right := by decide +kernel

private def box27029_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram20_left.bind (run row27029Orientation.signs 7 0xa0515410a05350b1a3b8b043b431))).map Grid.toRows)
private def box27029_9_gram21_run0 : Option (Grid 12) := box27029_9_gram21_run0Rows.map Grid.ofRows
private theorem box27029_9_gram21_run0_eq : (box27029_9_gram20_left.bind (run row27029Orientation.signs 7 0xa0515410a05350b1a3b8b043b431)) = box27029_9_gram21_run0 := by decide +kernel

private theorem box27029_9_gram21_run : box27029_9_gram20_left.bind (run row27029Orientation.signs 7 0xa0515410a05350b1a3b8b043b431) = box27029_9_gram21_run0 :=
  box27029_9_gram21_run0_eq

private def box27029_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram21_run0 0 0 1 11 (110482315694008) false).map Grid.toRows)
private def box27029_9_gram21_left : Option (Grid 12) := box27029_9_gram21_leftRows.map Grid.ofRows
private theorem box27029_9_gram21_left_eq : splitChild? row27029Orientation.signs box27029_9_gram21_run0 0 0 1 11 (110482315694008) false = box27029_9_gram21_left := by decide +kernel

private def box27029_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram21_run0 0 0 1 11 (110482315694008) true).map Grid.toRows)
private def box27029_9_gram21_right : Option (Grid 12) := box27029_9_gram21_rightRows.map Grid.ofRows
private theorem box27029_9_gram21_right_eq : splitChild? row27029Orientation.signs box27029_9_gram21_run0 0 0 1 11 (110482315694008) true = box27029_9_gram21_right := by decide +kernel

private def box27029_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram21_left.bind (run row27029Orientation.signs 16 0xa431a1b5ba43a143a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031))).map Grid.toRows)
private def box27029_9_gram22_run0 : Option (Grid 12) := box27029_9_gram22_run0Rows.map Grid.ofRows
private theorem box27029_9_gram22_run0_eq : (box27029_9_gram21_left.bind (run row27029Orientation.signs 16 0xa431a1b5ba43a143a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031)) = box27029_9_gram22_run0 := by decide +kernel

private theorem box27029_9_gram22_run : box27029_9_gram21_left.bind (run row27029Orientation.signs 16 0xa431a1b5ba43a143a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031) = box27029_9_gram22_run0 :=
  box27029_9_gram22_run0_eq

def box27029_9_gram22 : Tree 12 := .close 16 0xa431a1b5ba43a143a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031
private theorem box27029_9_gram22_checked : box27029_9_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram22_run (by decide +kernel)

private def box27029_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram21_right.bind (run row27029Orientation.signs 10 0xa3b4a4b3a341a4b0b4a0a0b4a0b1b051b431b031))).map Grid.toRows)
private def box27029_9_gram23_run0 : Option (Grid 12) := box27029_9_gram23_run0Rows.map Grid.ofRows
private theorem box27029_9_gram23_run0_eq : (box27029_9_gram21_right.bind (run row27029Orientation.signs 10 0xa3b4a4b3a341a4b0b4a0a0b4a0b1b051b431b031)) = box27029_9_gram23_run0 := by decide +kernel

private theorem box27029_9_gram23_run : box27029_9_gram21_right.bind (run row27029Orientation.signs 10 0xa3b4a4b3a341a4b0b4a0a0b4a0b1b051b431b031) = box27029_9_gram23_run0 :=
  box27029_9_gram23_run0_eq

def box27029_9_gram23 : Tree 12 := .close 10 0xa3b4a4b3a341a4b0b4a0a0b4a0b1b051b431b031
private theorem box27029_9_gram23_checked : box27029_9_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram23_run (by decide +kernel)

def box27029_9_gram21 : Tree 12 := .split 7 0xa0515410a05350b1a3b8b043b431 1 11 (110482315694008) box27029_9_gram22 box27029_9_gram23
private theorem box27029_9_gram21_checked : box27029_9_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram21_run box27029_9_gram21_left_eq box27029_9_gram21_right_eq box27029_9_gram22_checked box27029_9_gram23_checked

private def box27029_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram20_right.bind (run row27029Orientation.signs 2 0xa051a3b8))).map Grid.toRows)
private def box27029_9_gram24_run0 : Option (Grid 12) := box27029_9_gram24_run0Rows.map Grid.ofRows
private theorem box27029_9_gram24_run0_eq : (box27029_9_gram20_right.bind (run row27029Orientation.signs 2 0xa051a3b8)) = box27029_9_gram24_run0 := by decide +kernel

private theorem box27029_9_gram24_run : box27029_9_gram20_right.bind (run row27029Orientation.signs 2 0xa051a3b8) = box27029_9_gram24_run0 :=
  box27029_9_gram24_run0_eq

private def box27029_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram24_run0 0 0 1 11 (110482315694008) false).map Grid.toRows)
private def box27029_9_gram24_left : Option (Grid 12) := box27029_9_gram24_leftRows.map Grid.ofRows
private theorem box27029_9_gram24_left_eq : splitChild? row27029Orientation.signs box27029_9_gram24_run0 0 0 1 11 (110482315694008) false = box27029_9_gram24_left := by decide +kernel

private def box27029_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram24_run0 0 0 1 11 (110482315694008) true).map Grid.toRows)
private def box27029_9_gram24_right : Option (Grid 12) := box27029_9_gram24_rightRows.map Grid.ofRows
private theorem box27029_9_gram24_right_eq : splitChild? row27029Orientation.signs box27029_9_gram24_run0 0 0 1 11 (110482315694008) true = box27029_9_gram24_right := by decide +kernel

private def box27029_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram24_left.bind (run row27029Orientation.signs 32 0x10b3b051504154a0a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b75373a5ba75a3b4b783b753a053a143a3b873b873a5ba75a3b4a4b3b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031))).map Grid.toRows)
private def box27029_9_gram25_run0 : Option (Grid 12) := box27029_9_gram25_run0Rows.map Grid.ofRows
private theorem box27029_9_gram25_run0_eq : (box27029_9_gram24_left.bind (run row27029Orientation.signs 32 0x10b3b051504154a0a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b75373a5ba75a3b4b783b753a053a143a3b873b873a5ba75a3b4a4b3b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031)) = box27029_9_gram25_run0 := by decide +kernel

private def box27029_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram25_run0.bind (run row27029Orientation.signs 9 0x10b3b051504154a0a043a041a3b8ba75a3b4))).map Grid.toRows)
private def box27029_9_gram25_run32 : Option (Grid 12) := box27029_9_gram25_run32Rows.map Grid.ofRows
private theorem box27029_9_gram25_run32_eq : (box27029_9_gram25_run0.bind (run row27029Orientation.signs 9 0x10b3b051504154a0a043a041a3b8ba75a3b4)) = box27029_9_gram25_run32 := by decide +kernel

private theorem box27029_9_gram25_run : box27029_9_gram24_left.bind (run row27029Orientation.signs 41 0x10b3b051504154a0a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b75373a5ba75a3b4b783b753a053a143a3b873b873a5ba75a3b4a4b3b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031) = box27029_9_gram25_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0x10b3b051504154a0a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b75373a5ba75a3b4b783b753a053a143a3b873b873a5ba75a3b4a4b3b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031 box27029_9_gram25_run0_eq (box27029_9_gram25_run32_eq)

def box27029_9_gram25 : Tree 12 := .close 41 0x10b3b051504154a0a043a041a3b8ba75a3b4a8b3a4b3b4a3b783b75373a5ba75a3b4b783b753a053a143a3b873b873a5ba75a3b4a4b3b783ba53b75373a5a3b4a341a4b884b3b431b41053b150b1b451b031
private theorem box27029_9_gram25_checked : box27029_9_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram25_run (by decide +kernel)

private def box27029_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram24_right.bind (run row27029Orientation.signs 5 0xb4515410b05350b1b031))).map Grid.toRows)
private def box27029_9_gram26_run0 : Option (Grid 12) := box27029_9_gram26_run0Rows.map Grid.ofRows
private theorem box27029_9_gram26_run0_eq : (box27029_9_gram24_right.bind (run row27029Orientation.signs 5 0xb4515410b05350b1b031)) = box27029_9_gram26_run0 := by decide +kernel

private theorem box27029_9_gram26_run : box27029_9_gram24_right.bind (run row27029Orientation.signs 5 0xb4515410b05350b1b031) = box27029_9_gram26_run0 :=
  box27029_9_gram26_run0_eq

private def box27029_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram26_run0 0 0 3 11 (-70399231533652) false).map Grid.toRows)
private def box27029_9_gram26_left : Option (Grid 12) := box27029_9_gram26_leftRows.map Grid.ofRows
private theorem box27029_9_gram26_left_eq : splitChild? row27029Orientation.signs box27029_9_gram26_run0 0 0 3 11 (-70399231533652) false = box27029_9_gram26_left := by decide +kernel

private def box27029_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram26_run0 0 0 3 11 (-70399231533652) true).map Grid.toRows)
private def box27029_9_gram26_right : Option (Grid 12) := box27029_9_gram26_rightRows.map Grid.ofRows
private theorem box27029_9_gram26_right_eq : splitChild? row27029Orientation.signs box27029_9_gram26_run0 0 0 3 11 (-70399231533652) true = box27029_9_gram26_right := by decide +kernel

private def box27029_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram26_left.bind (run row27029Orientation.signs 22 0xa3b4a4b3ba43a341b431b410a3b8a4b3ba43b4515431b031a4b05410a3b8b053a053b04353b150b1b431b031))).map Grid.toRows)
private def box27029_9_gram27_run0 : Option (Grid 12) := box27029_9_gram27_run0Rows.map Grid.ofRows
private theorem box27029_9_gram27_run0_eq : (box27029_9_gram26_left.bind (run row27029Orientation.signs 22 0xa3b4a4b3ba43a341b431b410a3b8a4b3ba43b4515431b031a4b05410a3b8b053a053b04353b150b1b431b031)) = box27029_9_gram27_run0 := by decide +kernel

private theorem box27029_9_gram27_run : box27029_9_gram26_left.bind (run row27029Orientation.signs 22 0xa3b4a4b3ba43a341b431b410a3b8a4b3ba43b4515431b031a4b05410a3b8b053a053b04353b150b1b431b031) = box27029_9_gram27_run0 :=
  box27029_9_gram27_run0_eq

def box27029_9_gram27 : Tree 12 := .close 22 0xa3b4a4b3ba43a341b431b410a3b8a4b3ba43b4515431b031a4b05410a3b8b053a053b04353b150b1b431b031
private theorem box27029_9_gram27_checked : box27029_9_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram27_run (by decide +kernel)

private def box27029_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram26_right.bind (run row27029Orientation.signs 17 0xa043a0b1a4b8a3b8a1b5a3b4ba53a053ba43a341a4b884b3a15353b150b1b431b031))).map Grid.toRows)
private def box27029_9_gram28_run0 : Option (Grid 12) := box27029_9_gram28_run0Rows.map Grid.ofRows
private theorem box27029_9_gram28_run0_eq : (box27029_9_gram26_right.bind (run row27029Orientation.signs 17 0xa043a0b1a4b8a3b8a1b5a3b4ba53a053ba43a341a4b884b3a15353b150b1b431b031)) = box27029_9_gram28_run0 := by decide +kernel

private theorem box27029_9_gram28_run : box27029_9_gram26_right.bind (run row27029Orientation.signs 17 0xa043a0b1a4b8a3b8a1b5a3b4ba53a053ba43a341a4b884b3a15353b150b1b431b031) = box27029_9_gram28_run0 :=
  box27029_9_gram28_run0_eq

def box27029_9_gram28 : Tree 12 := .close 17 0xa043a0b1a4b8a3b8a1b5a3b4ba53a053ba43a341a4b884b3a15353b150b1b431b031
private theorem box27029_9_gram28_checked : box27029_9_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram28_run (by decide +kernel)

def box27029_9_gram26 : Tree 12 := .split 5 0xb4515410b05350b1b031 3 11 (-70399231533652) box27029_9_gram27 box27029_9_gram28
private theorem box27029_9_gram26_checked : box27029_9_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram26_run box27029_9_gram26_left_eq box27029_9_gram26_right_eq box27029_9_gram27_checked box27029_9_gram28_checked

def box27029_9_gram24 : Tree 12 := .split 2 0xa051a3b8 1 11 (110482315694008) box27029_9_gram25 box27029_9_gram26
private theorem box27029_9_gram24_checked : box27029_9_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram24_run box27029_9_gram24_left_eq box27029_9_gram24_right_eq box27029_9_gram25_checked box27029_9_gram26_checked

def box27029_9_gram20 : Tree 12 := .split 1 0xb051 3 11 (-79815596467999) box27029_9_gram21 box27029_9_gram24
private theorem box27029_9_gram20_checked : box27029_9_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram20_run box27029_9_gram20_left_eq box27029_9_gram20_right_eq box27029_9_gram21_checked box27029_9_gram24_checked

def box27029_9_gram12 : Tree 12 := .split 0 0x0 1 11 (99704546081360) box27029_9_gram13 box27029_9_gram20
private theorem box27029_9_gram12_checked : box27029_9_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram12_run box27029_9_gram12_left_eq box27029_9_gram12_right_eq box27029_9_gram13_checked box27029_9_gram20_checked

private theorem box27029_9_gram29_run : box27029_9_gram11_right.bind (run row27029Orientation.signs 0 0x0) = box27029_9_gram11_right :=
  run_from_zero row27029Orientation.signs 0 box27029_9_gram11_right

private def box27029_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram11_right 0 0 1 11 (99704546081360) false).map Grid.toRows)
private def box27029_9_gram29_left : Option (Grid 12) := box27029_9_gram29_leftRows.map Grid.ofRows
private theorem box27029_9_gram29_left_eq : splitChild? row27029Orientation.signs box27029_9_gram11_right 0 0 1 11 (99704546081360) false = box27029_9_gram29_left := by decide +kernel

private def box27029_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram11_right 0 0 1 11 (99704546081360) true).map Grid.toRows)
private def box27029_9_gram29_right : Option (Grid 12) := box27029_9_gram29_rightRows.map Grid.ofRows
private theorem box27029_9_gram29_right_eq : splitChild? row27029Orientation.signs box27029_9_gram11_right 0 0 1 11 (99704546081360) true = box27029_9_gram29_right := by decide +kernel

private def box27029_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram29_left.bind (run row27029Orientation.signs 11 0xb21050b1b051b031b2a793b4b041b431b781b751b451))).map Grid.toRows)
private def box27029_9_gram30_run0 : Option (Grid 12) := box27029_9_gram30_run0Rows.map Grid.ofRows
private theorem box27029_9_gram30_run0_eq : (box27029_9_gram29_left.bind (run row27029Orientation.signs 11 0xb21050b1b051b031b2a793b4b041b431b781b751b451)) = box27029_9_gram30_run0 := by decide +kernel

private theorem box27029_9_gram30_run : box27029_9_gram29_left.bind (run row27029Orientation.signs 11 0xb21050b1b051b031b2a793b4b041b431b781b751b451) = box27029_9_gram30_run0 :=
  box27029_9_gram30_run0_eq

private def box27029_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram30_run0 0 0 3 11 (-42150136730609) false).map Grid.toRows)
private def box27029_9_gram30_left : Option (Grid 12) := box27029_9_gram30_leftRows.map Grid.ofRows
private theorem box27029_9_gram30_left_eq : splitChild? row27029Orientation.signs box27029_9_gram30_run0 0 0 3 11 (-42150136730609) false = box27029_9_gram30_left := by decide +kernel

private def box27029_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram30_run0 0 0 3 11 (-42150136730609) true).map Grid.toRows)
private def box27029_9_gram30_right : Option (Grid 12) := box27029_9_gram30_rightRows.map Grid.ofRows
private theorem box27029_9_gram30_right_eq : splitChild? row27029Orientation.signs box27029_9_gram30_run0 0 0 3 11 (-42150136730609) true = box27029_9_gram30_right := by decide +kernel

private def box27029_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram30_left.bind (run row27029Orientation.signs 32 0x914393529152213092b632959354b9a395a39253321095ba92b6ba7593b4b9a3a3b1b75121b0a3b871b5ba75a17593b4b943b781b751b251b051502121b05410a1b8a3b7a3b571b5ba7593b48143b78173b584b381b353b1b051b431502121b0))).map Grid.toRows)
private def box27029_9_gram31_run0 : Option (Grid 12) := box27029_9_gram31_run0Rows.map Grid.ofRows
private theorem box27029_9_gram31_run0_eq : (box27029_9_gram30_left.bind (run row27029Orientation.signs 32 0x914393529152213092b632959354b9a395a39253321095ba92b6ba7593b4b9a3a3b1b75121b0a3b871b5ba75a17593b4b943b781b751b251b051502121b05410a1b8a3b7a3b571b5ba7593b48143b78173b584b381b353b1b051b431502121b0)) = box27029_9_gram31_run0 := by decide +kernel

private def box27029_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram31_run0.bind (run row27029Orientation.signs 16 0x914393529152213092b632959354b9a395a39253321095ba92b6ba7593b4b9a3))).map Grid.toRows)
private def box27029_9_gram31_run32 : Option (Grid 12) := box27029_9_gram31_run32Rows.map Grid.ofRows
private theorem box27029_9_gram31_run32_eq : (box27029_9_gram31_run0.bind (run row27029Orientation.signs 16 0x914393529152213092b632959354b9a395a39253321095ba92b6ba7593b4b9a3)) = box27029_9_gram31_run32 := by decide +kernel

private theorem box27029_9_gram31_run : box27029_9_gram30_left.bind (run row27029Orientation.signs 48 0x914393529152213092b632959354b9a395a39253321095ba92b6ba7593b4b9a3a3b1b75121b0a3b871b5ba75a17593b4b943b781b751b251b051502121b05410a1b8a3b7a3b571b5ba7593b48143b78173b584b381b353b1b051b431502121b0) = box27029_9_gram31_run32 :=
  run_from_eq row27029Orientation.signs 32 16 0x914393529152213092b632959354b9a395a39253321095ba92b6ba7593b4b9a3a3b1b75121b0a3b871b5ba75a17593b4b943b781b751b251b051502121b05410a1b8a3b7a3b571b5ba7593b48143b78173b584b381b353b1b051b431502121b0 box27029_9_gram31_run0_eq (box27029_9_gram31_run32_eq)

def box27029_9_gram31 : Tree 12 := .close 48 0x914393529152213092b632959354b9a395a39253321095ba92b6ba7593b4b9a3a3b1b75121b0a3b871b5ba75a17593b4b943b781b751b251b051502121b05410a1b8a3b7a3b571b5ba7593b48143b78173b584b381b353b1b051b431502121b0
private theorem box27029_9_gram31_checked : box27029_9_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram31_run (by decide +kernel)

private def box27029_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram30_right.bind (run row27029Orientation.signs 32 0x914391b2b95293529542b251423142302130321095ba42a9a4b892b6ba75935495b39253b94332b1b251a251b721213054105310b210321095ba93b484b3b94332b150b1b251b431b031502121b0))).map Grid.toRows)
private def box27029_9_gram32_run0 : Option (Grid 12) := box27029_9_gram32_run0Rows.map Grid.ofRows
private theorem box27029_9_gram32_run0_eq : (box27029_9_gram30_right.bind (run row27029Orientation.signs 32 0x914391b2b95293529542b251423142302130321095ba42a9a4b892b6ba75935495b39253b94332b1b251a251b721213054105310b210321095ba93b484b3b94332b150b1b251b431b031502121b0)) = box27029_9_gram32_run0 := by decide +kernel

private def box27029_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram32_run0.bind (run row27029Orientation.signs 7 0x914391b2b95293529542b2514231))).map Grid.toRows)
private def box27029_9_gram32_run32 : Option (Grid 12) := box27029_9_gram32_run32Rows.map Grid.ofRows
private theorem box27029_9_gram32_run32_eq : (box27029_9_gram32_run0.bind (run row27029Orientation.signs 7 0x914391b2b95293529542b2514231)) = box27029_9_gram32_run32 := by decide +kernel

private theorem box27029_9_gram32_run : box27029_9_gram30_right.bind (run row27029Orientation.signs 39 0x914391b2b95293529542b251423142302130321095ba42a9a4b892b6ba75935495b39253b94332b1b251a251b721213054105310b210321095ba93b484b3b94332b150b1b251b431b031502121b0) = box27029_9_gram32_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x914391b2b95293529542b251423142302130321095ba42a9a4b892b6ba75935495b39253b94332b1b251a251b721213054105310b210321095ba93b484b3b94332b150b1b251b431b031502121b0 box27029_9_gram32_run0_eq (box27029_9_gram32_run32_eq)

def box27029_9_gram32 : Tree 12 := .close 39 0x914391b2b95293529542b251423142302130321095ba42a9a4b892b6ba75935495b39253b94332b1b251a251b721213054105310b210321095ba93b484b3b94332b150b1b251b431b031502121b0
private theorem box27029_9_gram32_checked : box27029_9_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram32_run (by decide +kernel)

def box27029_9_gram30 : Tree 12 := .split 11 0xb21050b1b051b031b2a793b4b041b431b781b751b451 3 11 (-42150136730609) box27029_9_gram31 box27029_9_gram32
private theorem box27029_9_gram30_checked : box27029_9_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram30_run box27029_9_gram30_left_eq box27029_9_gram30_right_eq box27029_9_gram31_checked box27029_9_gram32_checked

private def box27029_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram29_right.bind (run row27029Orientation.signs 3 0x61b5b451b051))).map Grid.toRows)
private def box27029_9_gram33_run0 : Option (Grid 12) := box27029_9_gram33_run0Rows.map Grid.ofRows
private theorem box27029_9_gram33_run0_eq : (box27029_9_gram29_right.bind (run row27029Orientation.signs 3 0x61b5b451b051)) = box27029_9_gram33_run0 := by decide +kernel

private theorem box27029_9_gram33_run : box27029_9_gram29_right.bind (run row27029Orientation.signs 3 0x61b5b451b051) = box27029_9_gram33_run0 :=
  box27029_9_gram33_run0_eq

private def box27029_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram33_run0 0 0 3 11 (-42150136730609) false).map Grid.toRows)
private def box27029_9_gram33_left : Option (Grid 12) := box27029_9_gram33_leftRows.map Grid.ofRows
private theorem box27029_9_gram33_left_eq : splitChild? row27029Orientation.signs box27029_9_gram33_run0 0 0 3 11 (-42150136730609) false = box27029_9_gram33_left := by decide +kernel

private def box27029_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram33_run0 0 0 3 11 (-42150136730609) true).map Grid.toRows)
private def box27029_9_gram33_right : Option (Grid 12) := box27029_9_gram33_rightRows.map Grid.ofRows
private theorem box27029_9_gram33_right_eq : splitChild? row27029Orientation.signs box27029_9_gram33_run0 0 0 3 11 (-42150136730609) true = box27029_9_gram33_right := by decide +kernel

private def box27029_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram33_left.bind (run row27029Orientation.signs 3 0x4210b410b031))).map Grid.toRows)
private def box27029_9_gram34_run0 : Option (Grid 12) := box27029_9_gram34_run0Rows.map Grid.ofRows
private theorem box27029_9_gram34_run0_eq : (box27029_9_gram33_left.bind (run row27029Orientation.signs 3 0x4210b410b031)) = box27029_9_gram34_run0 := by decide +kernel

private theorem box27029_9_gram34_run : box27029_9_gram33_left.bind (run row27029Orientation.signs 3 0x4210b410b031) = box27029_9_gram34_run0 :=
  box27029_9_gram34_run0_eq

private def box27029_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram34_run0 0 0 1 11 (110482315694008) false).map Grid.toRows)
private def box27029_9_gram34_left : Option (Grid 12) := box27029_9_gram34_leftRows.map Grid.ofRows
private theorem box27029_9_gram34_left_eq : splitChild? row27029Orientation.signs box27029_9_gram34_run0 0 0 1 11 (110482315694008) false = box27029_9_gram34_left := by decide +kernel

private def box27029_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram34_run0 0 0 1 11 (110482315694008) true).map Grid.toRows)
private def box27029_9_gram34_right : Option (Grid 12) := box27029_9_gram34_rightRows.map Grid.ofRows
private theorem box27029_9_gram34_right_eq : splitChild? row27029Orientation.signs box27029_9_gram34_run0 0 0 1 11 (110482315694008) true = box27029_9_gram34_right := by decide +kernel

private def box27029_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram34_left.bind (run row27029Orientation.signs 32 0x42a992b69253b9439352423132109354925495a342312180321095ba92b642b6b9a382712180a3b4827164a9a4b8a3b8ba75b781a3b773b571b5a3948043b78121b05410b21093b484b381b3b25373b153b150b1b781b431b031))).map Grid.toRows)
private def box27029_9_gram35_run0 : Option (Grid 12) := box27029_9_gram35_run0Rows.map Grid.ofRows
private theorem box27029_9_gram35_run0_eq : (box27029_9_gram34_left.bind (run row27029Orientation.signs 32 0x42a992b69253b9439352423132109354925495a342312180321095ba92b642b6b9a382712180a3b4827164a9a4b8a3b8ba75b781a3b773b571b5a3948043b78121b05410b21093b484b381b3b25373b153b150b1b781b431b031)) = box27029_9_gram35_run0 := by decide +kernel

private def box27029_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram35_run0.bind (run row27029Orientation.signs 13 0x42a992b69253b9439352423132109354925495a3423121803210))).map Grid.toRows)
private def box27029_9_gram35_run32 : Option (Grid 12) := box27029_9_gram35_run32Rows.map Grid.ofRows
private theorem box27029_9_gram35_run32_eq : (box27029_9_gram35_run0.bind (run row27029Orientation.signs 13 0x42a992b69253b9439352423132109354925495a3423121803210)) = box27029_9_gram35_run32 := by decide +kernel

private theorem box27029_9_gram35_run : box27029_9_gram34_left.bind (run row27029Orientation.signs 45 0x42a992b69253b9439352423132109354925495a342312180321095ba92b642b6b9a382712180a3b4827164a9a4b8a3b8ba75b781a3b773b571b5a3948043b78121b05410b21093b484b381b3b25373b153b150b1b781b431b031) = box27029_9_gram35_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0x42a992b69253b9439352423132109354925495a342312180321095ba92b642b6b9a382712180a3b4827164a9a4b8a3b8ba75b781a3b773b571b5a3948043b78121b05410b21093b484b381b3b25373b153b150b1b781b431b031 box27029_9_gram35_run0_eq (box27029_9_gram35_run32_eq)

def box27029_9_gram35 : Tree 12 := .close 45 0x42a992b69253b9439352423132109354925495a342312180321095ba92b642b6b9a382712180a3b4827164a9a4b8a3b8ba75b781a3b773b571b5a3948043b78121b05410b21093b484b381b3b25373b153b150b1b781b431b031
private theorem box27029_9_gram35_checked : box27029_9_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram35_run (by decide +kernel)

private def box27029_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram34_right.bind (run row27029Orientation.signs 22 0x85b18521218082712180a4b8a3b8a3b7a3b5ba75b781827181b38143804321b073b884b3b253b781b431b031))).map Grid.toRows)
private def box27029_9_gram36_run0 : Option (Grid 12) := box27029_9_gram36_run0Rows.map Grid.ofRows
private theorem box27029_9_gram36_run0_eq : (box27029_9_gram34_right.bind (run row27029Orientation.signs 22 0x85b18521218082712180a4b8a3b8a3b7a3b5ba75b781827181b38143804321b073b884b3b253b781b431b031)) = box27029_9_gram36_run0 := by decide +kernel

private theorem box27029_9_gram36_run : box27029_9_gram34_right.bind (run row27029Orientation.signs 22 0x85b18521218082712180a4b8a3b8a3b7a3b5ba75b781827181b38143804321b073b884b3b253b781b431b031) = box27029_9_gram36_run0 :=
  box27029_9_gram36_run0_eq

private def box27029_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram36_run0 0 0 3 11 (-51566501664957) false).map Grid.toRows)
private def box27029_9_gram36_left : Option (Grid 12) := box27029_9_gram36_leftRows.map Grid.ofRows
private theorem box27029_9_gram36_left_eq : splitChild? row27029Orientation.signs box27029_9_gram36_run0 0 0 3 11 (-51566501664957) false = box27029_9_gram36_left := by decide +kernel

private def box27029_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram36_run0 0 0 3 11 (-51566501664957) true).map Grid.toRows)
private def box27029_9_gram36_right : Option (Grid 12) := box27029_9_gram36_rightRows.map Grid.ofRows
private theorem box27029_9_gram36_right_eq : splitChild? row27029Orientation.signs box27029_9_gram36_run0 0 0 3 11 (-51566501664957) true = box27029_9_gram36_right := by decide +kernel

private def box27029_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram36_left.bind (run row27029Orientation.signs 21 0x9532923192b6329593a491a49354a4b3b9a395a3ba53b2533210a3b8a875a3b493b485b354b153b1b431))).map Grid.toRows)
private def box27029_9_gram37_run0 : Option (Grid 12) := box27029_9_gram37_run0Rows.map Grid.ofRows
private theorem box27029_9_gram37_run0_eq : (box27029_9_gram36_left.bind (run row27029Orientation.signs 21 0x9532923192b6329593a491a49354a4b3b9a395a3ba53b2533210a3b8a875a3b493b485b354b153b1b431)) = box27029_9_gram37_run0 := by decide +kernel

private theorem box27029_9_gram37_run : box27029_9_gram36_left.bind (run row27029Orientation.signs 21 0x9532923192b6329593a491a49354a4b3b9a395a3ba53b2533210a3b8a875a3b493b485b354b153b1b431) = box27029_9_gram37_run0 :=
  box27029_9_gram37_run0_eq

def box27029_9_gram37 : Tree 12 := .close 21 0x9532923192b6329593a491a49354a4b3b9a395a3ba53b2533210a3b8a875a3b493b485b354b153b1b431
private theorem box27029_9_gram37_checked : box27029_9_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram37_run (by decide +kernel)

private def box27029_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram36_right.bind (run row27029Orientation.signs 23 0x542042a992b69254b9a395a3ba53b253a2539253a3b8a875a3b493b485b354b353b150b14281b4314231b0313210))).map Grid.toRows)
private def box27029_9_gram38_run0 : Option (Grid 12) := box27029_9_gram38_run0Rows.map Grid.ofRows
private theorem box27029_9_gram38_run0_eq : (box27029_9_gram36_right.bind (run row27029Orientation.signs 23 0x542042a992b69254b9a395a3ba53b253a2539253a3b8a875a3b493b485b354b353b150b14281b4314231b0313210)) = box27029_9_gram38_run0 := by decide +kernel

private theorem box27029_9_gram38_run : box27029_9_gram36_right.bind (run row27029Orientation.signs 23 0x542042a992b69254b9a395a3ba53b253a2539253a3b8a875a3b493b485b354b353b150b14281b4314231b0313210) = box27029_9_gram38_run0 :=
  box27029_9_gram38_run0_eq

def box27029_9_gram38 : Tree 12 := .close 23 0x542042a992b69254b9a395a3ba53b253a2539253a3b8a875a3b493b485b354b353b150b14281b4314231b0313210
private theorem box27029_9_gram38_checked : box27029_9_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram38_run (by decide +kernel)

def box27029_9_gram36 : Tree 12 := .split 22 0x85b18521218082712180a4b8a3b8a3b7a3b5ba75b781827181b38143804321b073b884b3b253b781b431b031 3 11 (-51566501664957) box27029_9_gram37 box27029_9_gram38
private theorem box27029_9_gram36_checked : box27029_9_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram36_run box27029_9_gram36_left_eq box27029_9_gram36_right_eq box27029_9_gram37_checked box27029_9_gram38_checked

def box27029_9_gram34 : Tree 12 := .split 3 0x4210b410b031 1 11 (110482315694008) box27029_9_gram35 box27029_9_gram36
private theorem box27029_9_gram34_checked : box27029_9_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram34_run box27029_9_gram34_left_eq box27029_9_gram34_right_eq box27029_9_gram35_checked box27029_9_gram36_checked

private def box27029_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram33_right.bind (run row27029Orientation.signs 7 0x32804210804384b380b1b431b031))).map Grid.toRows)
private def box27029_9_gram39_run0 : Option (Grid 12) := box27029_9_gram39_run0Rows.map Grid.ofRows
private theorem box27029_9_gram39_run0_eq : (box27029_9_gram33_right.bind (run row27029Orientation.signs 7 0x32804210804384b380b1b431b031)) = box27029_9_gram39_run0 := by decide +kernel

private theorem box27029_9_gram39_run : box27029_9_gram33_right.bind (run row27029Orientation.signs 7 0x32804210804384b380b1b431b031) = box27029_9_gram39_run0 :=
  box27029_9_gram39_run0_eq

private def box27029_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram39_run0 0 0 1 11 (110482315694008) false).map Grid.toRows)
private def box27029_9_gram39_left : Option (Grid 12) := box27029_9_gram39_leftRows.map Grid.ofRows
private theorem box27029_9_gram39_left_eq : splitChild? row27029Orientation.signs box27029_9_gram39_run0 0 0 1 11 (110482315694008) false = box27029_9_gram39_left := by decide +kernel

private def box27029_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_9_gram39_run0 0 0 1 11 (110482315694008) true).map Grid.toRows)
private def box27029_9_gram39_right : Option (Grid 12) := box27029_9_gram39_rightRows.map Grid.ofRows
private theorem box27029_9_gram39_right_eq : splitChild? row27029Orientation.signs box27029_9_gram39_run0 0 0 1 11 (110482315694008) true = box27029_9_gram39_right := by decide +kernel

private def box27029_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram39_left.bind (run row27029Orientation.signs 27 0x319491b3b95393529542953242315410321092b642b693b495b3b9539253b943502121b0b210321095ba93b4b25353b150b1b431b031))).map Grid.toRows)
private def box27029_9_gram40_run0 : Option (Grid 12) := box27029_9_gram40_run0Rows.map Grid.ofRows
private theorem box27029_9_gram40_run0_eq : (box27029_9_gram39_left.bind (run row27029Orientation.signs 27 0x319491b3b95393529542953242315410321092b642b693b495b3b9539253b943502121b0b210321095ba93b4b25353b150b1b431b031)) = box27029_9_gram40_run0 := by decide +kernel

private theorem box27029_9_gram40_run : box27029_9_gram39_left.bind (run row27029Orientation.signs 27 0x319491b3b95393529542953242315410321092b642b693b495b3b9539253b943502121b0b210321095ba93b4b25353b150b1b431b031) = box27029_9_gram40_run0 :=
  box27029_9_gram40_run0_eq

def box27029_9_gram40 : Tree 12 := .close 27 0x319491b3b95393529542953242315410321092b642b693b495b3b9539253b943502121b0b210321095ba93b4b25353b150b1b431b031
private theorem box27029_9_gram40_checked : box27029_9_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram40_run (by decide +kernel)

private def box27029_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram39_right.bind (run row27029Orientation.signs 32 0x769464b3769397639752735263529532762174216321324021404230321032b961977496b296429697a593b495b365b364b392b391b3b963b9439143635261527621214032104296b26593b463b465b364b392b3b96363526152423121b0b26565b363526320321065b32180632082b360b161b032803210804376b121b0b21061b593b463b484b3b25365b153b1b781b431b03161b0))).map Grid.toRows)
private def box27029_9_gram41_run0 : Option (Grid 12) := box27029_9_gram41_run0Rows.map Grid.ofRows
private theorem box27029_9_gram41_run0_eq : (box27029_9_gram39_right.bind (run row27029Orientation.signs 32 0x769464b3769397639752735263529532762174216321324021404230321032b961977496b296429697a593b495b365b364b392b391b3b963b9439143635261527621214032104296b26593b463b465b364b392b3b96363526152423121b0b26565b363526320321065b32180632082b360b161b032803210804376b121b0b21061b593b463b484b3b25365b153b1b781b431b03161b0)) = box27029_9_gram41_run0 := by decide +kernel

private def box27029_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram41_run0.bind (run row27029Orientation.signs 32 0x769464b3769397639752735263529532762174216321324021404230321032b961977496b296429697a593b495b365b364b392b391b3b963b9439143635261527621214032104296b26593b463b465b364b392b3b963))).map Grid.toRows)
private def box27029_9_gram41_run32 : Option (Grid 12) := box27029_9_gram41_run32Rows.map Grid.ofRows
private theorem box27029_9_gram41_run32_eq : (box27029_9_gram41_run0.bind (run row27029Orientation.signs 32 0x769464b3769397639752735263529532762174216321324021404230321032b961977496b296429697a593b495b365b364b392b391b3b963b9439143635261527621214032104296b26593b463b465b364b392b3b963)) = box27029_9_gram41_run32 := by decide +kernel

private def box27029_9_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram41_run32.bind (run row27029Orientation.signs 11 0x769464b3769397639752735263529532762174216321))).map Grid.toRows)
private def box27029_9_gram41_run64 : Option (Grid 12) := box27029_9_gram41_run64Rows.map Grid.ofRows
private theorem box27029_9_gram41_run64_eq : (box27029_9_gram41_run32.bind (run row27029Orientation.signs 11 0x769464b3769397639752735263529532762174216321)) = box27029_9_gram41_run64 := by decide +kernel

private theorem box27029_9_gram41_run : box27029_9_gram39_right.bind (run row27029Orientation.signs 75 0x769464b3769397639752735263529532762174216321324021404230321032b961977496b296429697a593b495b365b364b392b391b3b963b9439143635261527621214032104296b26593b463b465b364b392b3b96363526152423121b0b26565b363526320321065b32180632082b360b161b032803210804376b121b0b21061b593b463b484b3b25365b153b1b781b431b03161b0) = box27029_9_gram41_run64 :=
  run_from_eq row27029Orientation.signs 32 43 0x769464b3769397639752735263529532762174216321324021404230321032b961977496b296429697a593b495b365b364b392b391b3b963b9439143635261527621214032104296b26593b463b465b364b392b3b96363526152423121b0b26565b363526320321065b32180632082b360b161b032803210804376b121b0b21061b593b463b484b3b25365b153b1b781b431b03161b0 box27029_9_gram41_run0_eq (run_from_eq row27029Orientation.signs 32 11 0x769464b3769397639752735263529532762174216321324021404230321032b961977496b296429697a593b495b365b364b392b391b3b963b9439143635261527621214032104296b26593b463b465b364b392b3b963 box27029_9_gram41_run32_eq (box27029_9_gram41_run64_eq))

def box27029_9_gram41 : Tree 12 := .close 75 0x769464b3769397639752735263529532762174216321324021404230321032b961977496b296429697a593b495b365b364b392b391b3b963b9439143635261527621214032104296b26593b463b465b364b392b3b96363526152423121b0b26565b363526320321065b32180632082b360b161b032803210804376b121b0b21061b593b463b484b3b25365b153b1b781b431b03161b0
private theorem box27029_9_gram41_checked : box27029_9_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram41_run (by decide +kernel)

def box27029_9_gram39 : Tree 12 := .split 7 0x32804210804384b380b1b431b031 1 11 (110482315694008) box27029_9_gram40 box27029_9_gram41
private theorem box27029_9_gram39_checked : box27029_9_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram39_run box27029_9_gram39_left_eq box27029_9_gram39_right_eq box27029_9_gram40_checked box27029_9_gram41_checked

def box27029_9_gram33 : Tree 12 := .split 3 0x61b5b451b051 3 11 (-42150136730609) box27029_9_gram34 box27029_9_gram39
private theorem box27029_9_gram33_checked : box27029_9_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram33_run box27029_9_gram33_left_eq box27029_9_gram33_right_eq box27029_9_gram34_checked box27029_9_gram39_checked

def box27029_9_gram29 : Tree 12 := .split 0 0x0 1 11 (99704546081360) box27029_9_gram30 box27029_9_gram33
private theorem box27029_9_gram29_checked : box27029_9_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram29_run box27029_9_gram29_left_eq box27029_9_gram29_right_eq box27029_9_gram30_checked box27029_9_gram33_checked

def box27029_9_gram11 : Tree 12 := .split 1 0xb051 3 11 (-60982866599304) box27029_9_gram12 box27029_9_gram29
private theorem box27029_9_gram11_checked : box27029_9_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram11_run box27029_9_gram11_left_eq box27029_9_gram11_right_eq box27029_9_gram12_checked box27029_9_gram29_checked

def box27029_9_gram9 : Tree 12 := .split 0 0x0 1 11 (78149006856064) box27029_9_gram10 box27029_9_gram11
private theorem box27029_9_gram9_checked : box27029_9_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram9_run box27029_9_gram9_left_eq box27029_9_gram9_right_eq box27029_9_gram10_checked box27029_9_gram11_checked

def box27029_9_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-98648326336694) box27029_9_gram2 box27029_9_gram9
theorem box27029_9_gram1_checked : box27029_9_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_9_gram1_run box27029_9_gram1_left_eq box27029_9_gram1_right_eq box27029_9_gram2_checked box27029_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
