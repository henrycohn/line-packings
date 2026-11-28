module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

/-! # Gram checks for row 30129 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154))).map Grid.toRows)
private def box30129_6_gram5_run0 : Option (Grid 12) := box30129_6_gram5_run0Rows.map Grid.ofRows
private theorem box30129_6_gram5_run0_eq : (box30129_6_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154)) = box30129_6_gram5_run0 := by decide +kernel

private theorem box30129_6_gram5_run : box30129_6_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154) = box30129_6_gram5_run0 :=
  box30129_6_gram5_run0_eq

private def box30129_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram5_run0 0 0 2 8 (-169125404029473) false).map Grid.toRows)
private def box30129_6_gram5_left : Option (Grid 12) := box30129_6_gram5_leftRows.map Grid.ofRows
private theorem box30129_6_gram5_left_eq : splitChild? row30129Orientation.signs box30129_6_gram5_run0 0 0 2 8 (-169125404029473) false = box30129_6_gram5_left := by decide +kernel

private def box30129_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram5_run0 0 0 2 8 (-169125404029473) true).map Grid.toRows)
private def box30129_6_gram5_right : Option (Grid 12) := box30129_6_gram5_rightRows.map Grid.ofRows
private theorem box30129_6_gram5_right_eq : splitChild? row30129Orientation.signs box30129_6_gram5_run0 0 0 2 8 (-169125404029473) true = box30129_6_gram5_right := by decide +kernel

private def box30129_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram5_left.bind (run row30129Orientation.signs 2 0xb4957594))).map Grid.toRows)
private def box30129_6_gram6_run0 : Option (Grid 12) := box30129_6_gram6_run0Rows.map Grid.ofRows
private theorem box30129_6_gram6_run0_eq : (box30129_6_gram5_left.bind (run row30129Orientation.signs 2 0xb4957594)) = box30129_6_gram6_run0 := by decide +kernel

private theorem box30129_6_gram6_run : box30129_6_gram5_left.bind (run row30129Orientation.signs 2 0xb4957594) = box30129_6_gram6_run0 :=
  box30129_6_gram6_run0_eq

private def box30129_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram6_run0 0 0 5 8 (-110862914038572) false).map Grid.toRows)
private def box30129_6_gram6_left : Option (Grid 12) := box30129_6_gram6_leftRows.map Grid.ofRows
private theorem box30129_6_gram6_left_eq : splitChild? row30129Orientation.signs box30129_6_gram6_run0 0 0 5 8 (-110862914038572) false = box30129_6_gram6_left := by decide +kernel

private def box30129_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram6_run0 0 0 5 8 (-110862914038572) true).map Grid.toRows)
private def box30129_6_gram6_right : Option (Grid 12) := box30129_6_gram6_rightRows.map Grid.ofRows
private theorem box30129_6_gram6_right_eq : splitChild? row30129Orientation.signs box30129_6_gram6_run0 0 0 5 8 (-110862914038572) true = box30129_6_gram6_right := by decide +kernel

private def box30129_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram6_left.bind (run row30129Orientation.signs 32 0x61ba65826152a6b8a2b842b8b2a8a6b586b564b5ba85a285b26565828652614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b265b194658285ba86b5b495ba856582865285bab5a8ba85))).map Grid.toRows)
private def box30129_6_gram7_run0 : Option (Grid 12) := box30129_6_gram7_run0Rows.map Grid.ofRows
private theorem box30129_6_gram7_run0_eq : (box30129_6_gram6_left.bind (run row30129Orientation.signs 32 0x61ba65826152a6b8a2b842b8b2a8a6b586b564b5ba85a285b26565828652614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b265b194658285ba86b5b495ba856582865285bab5a8ba85)) = box30129_6_gram7_run0 := by decide +kernel

private def box30129_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram7_run0.bind (run row30129Orientation.signs 7 0x61ba65826152a6b8a2b842b8b2a8))).map Grid.toRows)
private def box30129_6_gram7_run32 : Option (Grid 12) := box30129_6_gram7_run32Rows.map Grid.ofRows
private theorem box30129_6_gram7_run32_eq : (box30129_6_gram7_run0.bind (run row30129Orientation.signs 7 0x61ba65826152a6b8a2b842b8b2a8)) = box30129_6_gram7_run32 := by decide +kernel

private theorem box30129_6_gram7_run : box30129_6_gram6_left.bind (run row30129Orientation.signs 39 0x61ba65826152a6b8a2b842b8b2a8a6b586b564b5ba85a285b26565828652614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b265b194658285ba86b5b495ba856582865285bab5a8ba85) = box30129_6_gram7_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x61ba65826152a6b8a2b842b8b2a8a6b586b564b5ba85a285b26565828652614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b265b194658285ba86b5b495ba856582865285bab5a8ba85 box30129_6_gram7_run0_eq (box30129_6_gram7_run32_eq)

private def box30129_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram7_run32 0 0 2 8 (-187749669258258) false).map Grid.toRows)
private def box30129_6_gram7_left : Option (Grid 12) := box30129_6_gram7_leftRows.map Grid.ofRows
private theorem box30129_6_gram7_left_eq : splitChild? row30129Orientation.signs box30129_6_gram7_run32 0 0 2 8 (-187749669258258) false = box30129_6_gram7_left := by decide +kernel

private def box30129_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram7_run32 0 0 2 8 (-187749669258258) true).map Grid.toRows)
private def box30129_6_gram7_right : Option (Grid 12) := box30129_6_gram7_rightRows.map Grid.ofRows
private theorem box30129_6_gram7_right_eq : splitChild? row30129Orientation.signs box30129_6_gram7_run32 0 0 2 8 (-187749669258258) true = box30129_6_gram7_right := by decide +kernel

private def box30129_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652))).map Grid.toRows)
private def box30129_6_gram8_run0 : Option (Grid 12) := box30129_6_gram8_run0Rows.map Grid.ofRows
private theorem box30129_6_gram8_run0_eq : (box30129_6_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652)) = box30129_6_gram8_run0 := by decide +kernel

private theorem box30129_6_gram8_run : box30129_6_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652) = box30129_6_gram8_run0 :=
  box30129_6_gram8_run0_eq

def box30129_6_gram8 : Tree 12 := .close 5 0x615261baa6b865b88652
private theorem box30129_6_gram8_checked : box30129_6_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram8_run (by decide +kernel)

private def box30129_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram7_right.bind (run row30129Orientation.signs 32 0x10b8b1a6b06580655064b0546054607350b26582b062406281526152805260527642408150616451502142b8b2a886b564b5a1b561b521b572a5a285b265b1658165726476546582615280526451))).map Grid.toRows)
private def box30129_6_gram9_run0 : Option (Grid 12) := box30129_6_gram9_run0Rows.map Grid.ofRows
private theorem box30129_6_gram9_run0_eq : (box30129_6_gram7_right.bind (run row30129Orientation.signs 32 0x10b8b1a6b06580655064b0546054607350b26582b062406281526152805260527642408150616451502142b8b2a886b564b5a1b561b521b572a5a285b265b1658165726476546582615280526451)) = box30129_6_gram9_run0 := by decide +kernel

private def box30129_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram9_run0.bind (run row30129Orientation.signs 7 0x10b8b1a6b06580655064b0546054))).map Grid.toRows)
private def box30129_6_gram9_run32 : Option (Grid 12) := box30129_6_gram9_run32Rows.map Grid.ofRows
private theorem box30129_6_gram9_run32_eq : (box30129_6_gram9_run0.bind (run row30129Orientation.signs 7 0x10b8b1a6b06580655064b0546054)) = box30129_6_gram9_run32 := by decide +kernel

private theorem box30129_6_gram9_run : box30129_6_gram7_right.bind (run row30129Orientation.signs 39 0x10b8b1a6b06580655064b0546054607350b26582b062406281526152805260527642408150616451502142b8b2a886b564b5a1b561b521b572a5a285b265b1658165726476546582615280526451) = box30129_6_gram9_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x10b8b1a6b06580655064b0546054607350b26582b062406281526152805260527642408150616451502142b8b2a886b564b5a1b561b521b572a5a285b265b1658165726476546582615280526451 box30129_6_gram9_run0_eq (box30129_6_gram9_run32_eq)

def box30129_6_gram9 : Tree 12 := .close 39 0x10b8b1a6b06580655064b0546054607350b26582b062406281526152805260527642408150616451502142b8b2a886b564b5a1b561b521b572a5a285b265b1658165726476546582615280526451
private theorem box30129_6_gram9_checked : box30129_6_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram9_run (by decide +kernel)

def box30129_6_gram7 : Tree 12 := .split 39 0x61ba65826152a6b8a2b842b8b2a8a6b586b564b5ba85a285b26565828652614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b265b194658285ba86b5b495ba856582865285bab5a8ba85 2 8 (-187749669258258) box30129_6_gram8 box30129_6_gram9
private theorem box30129_6_gram7_checked : box30129_6_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram7_run box30129_6_gram7_left_eq box30129_6_gram7_right_eq box30129_6_gram8_checked box30129_6_gram9_checked

private def box30129_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram6_right.bind (run row30129Orientation.signs 15 0x86b56582865286b56582865286b56582865286b56582865286b565828652))).map Grid.toRows)
private def box30129_6_gram10_run0 : Option (Grid 12) := box30129_6_gram10_run0Rows.map Grid.ofRows
private theorem box30129_6_gram10_run0_eq : (box30129_6_gram6_right.bind (run row30129Orientation.signs 15 0x86b56582865286b56582865286b56582865286b56582865286b565828652)) = box30129_6_gram10_run0 := by decide +kernel

private theorem box30129_6_gram10_run : box30129_6_gram6_right.bind (run row30129Orientation.signs 15 0x86b56582865286b56582865286b56582865286b56582865286b565828652) = box30129_6_gram10_run0 :=
  box30129_6_gram10_run0_eq

private def box30129_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram10_run0 0 0 2 8 (-187749669258258) false).map Grid.toRows)
private def box30129_6_gram10_left : Option (Grid 12) := box30129_6_gram10_leftRows.map Grid.ofRows
private theorem box30129_6_gram10_left_eq : splitChild? row30129Orientation.signs box30129_6_gram10_run0 0 0 2 8 (-187749669258258) false = box30129_6_gram10_left := by decide +kernel

private def box30129_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram10_run0 0 0 2 8 (-187749669258258) true).map Grid.toRows)
private def box30129_6_gram10_right : Option (Grid 12) := box30129_6_gram10_rightRows.map Grid.ofRows
private theorem box30129_6_gram10_right_eq : splitChild? row30129Orientation.signs box30129_6_gram10_run0 0 0 2 8 (-187749669258258) true = box30129_6_gram10_right := by decide +kernel

private def box30129_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram10_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_6_gram11_run0 : Option (Grid 12) := box30129_6_gram11_run0Rows.map Grid.ofRows
private theorem box30129_6_gram11_run0_eq : (box30129_6_gram10_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_6_gram11_run0 := by decide +kernel

private theorem box30129_6_gram11_run : box30129_6_gram10_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_6_gram11_run0 :=
  box30129_6_gram11_run0_eq

def box30129_6_gram11 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_6_gram11_checked : box30129_6_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram11_run (by decide +kernel)

private def box30129_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram10_right.bind (run row30129Orientation.signs 32 0x61b881b6b1a686b561b5ba85a685b1948194a184986498546582856286526152b49161ba64b8b4a8b1a6b58686b5ba85a685a465b194a18465828562865261526142a6b864b8b4a842a886b5a6856485a4652194a68265828652a6b864b842b8b2a8b28686b56485a28565828652))).map Grid.toRows)
private def box30129_6_gram12_run0 : Option (Grid 12) := box30129_6_gram12_run0Rows.map Grid.ofRows
private theorem box30129_6_gram12_run0_eq : (box30129_6_gram10_right.bind (run row30129Orientation.signs 32 0x61b881b6b1a686b561b5ba85a685b1948194a184986498546582856286526152b49161ba64b8b4a8b1a6b58686b5ba85a685a465b194a18465828562865261526142a6b864b8b4a842a886b5a6856485a4652194a68265828652a6b864b842b8b2a8b28686b56485a28565828652)) = box30129_6_gram12_run0 := by decide +kernel

private def box30129_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram12_run0.bind (run row30129Orientation.signs 23 0x61b881b6b1a686b561b5ba85a685b1948194a184986498546582856286526152b49161ba64b8b4a8b1a6b58686b5))).map Grid.toRows)
private def box30129_6_gram12_run32 : Option (Grid 12) := box30129_6_gram12_run32Rows.map Grid.ofRows
private theorem box30129_6_gram12_run32_eq : (box30129_6_gram12_run0.bind (run row30129Orientation.signs 23 0x61b881b6b1a686b561b5ba85a685b1948194a184986498546582856286526152b49161ba64b8b4a8b1a6b58686b5)) = box30129_6_gram12_run32 := by decide +kernel

private theorem box30129_6_gram12_run : box30129_6_gram10_right.bind (run row30129Orientation.signs 55 0x61b881b6b1a686b561b5ba85a685b1948194a184986498546582856286526152b49161ba64b8b4a8b1a6b58686b5ba85a685a465b194a18465828562865261526142a6b864b8b4a842a886b5a6856485a4652194a68265828652a6b864b842b8b2a8b28686b56485a28565828652) = box30129_6_gram12_run32 :=
  run_from_eq row30129Orientation.signs 32 23 0x61b881b6b1a686b561b5ba85a685b1948194a184986498546582856286526152b49161ba64b8b4a8b1a6b58686b5ba85a685a465b194a18465828562865261526142a6b864b8b4a842a886b5a6856485a4652194a68265828652a6b864b842b8b2a8b28686b56485a28565828652 box30129_6_gram12_run0_eq (box30129_6_gram12_run32_eq)

def box30129_6_gram12 : Tree 12 := .close 55 0x61b881b6b1a686b561b5ba85a685b1948194a184986498546582856286526152b49161ba64b8b4a8b1a6b58686b5ba85a685a465b194a18465828562865261526142a6b864b8b4a842a886b5a6856485a4652194a68265828652a6b864b842b8b2a8b28686b56485a28565828652
private theorem box30129_6_gram12_checked : box30129_6_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram12_run (by decide +kernel)

def box30129_6_gram10 : Tree 12 := .split 15 0x86b56582865286b56582865286b56582865286b56582865286b565828652 2 8 (-187749669258258) box30129_6_gram11 box30129_6_gram12
private theorem box30129_6_gram10_checked : box30129_6_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram10_run box30129_6_gram10_left_eq box30129_6_gram10_right_eq box30129_6_gram11_checked box30129_6_gram12_checked

def box30129_6_gram6 : Tree 12 := .split 2 0xb4957594 5 8 (-110862914038572) box30129_6_gram7 box30129_6_gram10
private theorem box30129_6_gram6_checked : box30129_6_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram6_run box30129_6_gram6_left_eq box30129_6_gram6_right_eq box30129_6_gram7_checked box30129_6_gram10_checked

private def box30129_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram5_right.bind (run row30129Orientation.signs 19 0x42b82194b254549142b87195b194b2549154549142b872a5b495a285b2657594915465825491))).map Grid.toRows)
private def box30129_6_gram13_run0 : Option (Grid 12) := box30129_6_gram13_run0Rows.map Grid.ofRows
private theorem box30129_6_gram13_run0_eq : (box30129_6_gram5_right.bind (run row30129Orientation.signs 19 0x42b82194b254549142b87195b194b2549154549142b872a5b495a285b2657594915465825491)) = box30129_6_gram13_run0 := by decide +kernel

private theorem box30129_6_gram13_run : box30129_6_gram5_right.bind (run row30129Orientation.signs 19 0x42b82194b254549142b87195b194b2549154549142b872a5b495a285b2657594915465825491) = box30129_6_gram13_run0 :=
  box30129_6_gram13_run0_eq

private def box30129_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram13_run0 0 0 5 8 (-110862914038572) false).map Grid.toRows)
private def box30129_6_gram13_left : Option (Grid 12) := box30129_6_gram13_leftRows.map Grid.ofRows
private theorem box30129_6_gram13_left_eq : splitChild? row30129Orientation.signs box30129_6_gram13_run0 0 0 5 8 (-110862914038572) false = box30129_6_gram13_left := by decide +kernel

private def box30129_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram13_run0 0 0 5 8 (-110862914038572) true).map Grid.toRows)
private def box30129_6_gram13_right : Option (Grid 12) := box30129_6_gram13_rightRows.map Grid.ofRows
private theorem box30129_6_gram13_right_eq : splitChild? row30129Orientation.signs box30129_6_gram13_run0 0 0 5 8 (-110862914038572) true = box30129_6_gram13_right := by decide +kernel

private def box30129_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram13_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061b56073706360527642654250b16451502142b864b521b5b265b1657264b0626152654260326451321042b864b561b5b2657654b2547254215465826152b0526542312061ba42b8a6b586b5b265b194215465426142321085ba64b842b864b5b495ba85b265b2542154658285ba64b842b8b5a8b2a886b5ba85b485a285b185))).map Grid.toRows)
private def box30129_6_gram14_run0 : Option (Grid 12) := box30129_6_gram14_run0Rows.map Grid.ofRows
private theorem box30129_6_gram14_run0_eq : (box30129_6_gram13_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061b56073706360527642654250b16451502142b864b521b5b265b1657264b0626152654260326451321042b864b561b5b2657654b2547254215465826152b0526542312061ba42b8a6b586b5b265b194215465426142321085ba64b842b864b5b495ba85b265b2542154658285ba64b842b8b5a8b2a886b5ba85b485a285b185)) = box30129_6_gram14_run0 := by decide +kernel

private def box30129_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram14_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061b56073706360527642654250b16451502142b864b521b5b265b1657264b0626152654260326451321042b864b561b5b2657654b2547254215465826152b052))).map Grid.toRows)
private def box30129_6_gram14_run32 : Option (Grid 12) := box30129_6_gram14_run32Rows.map Grid.ofRows
private theorem box30129_6_gram14_run32_eq : (box30129_6_gram14_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061b56073706360527642654250b16451502142b864b521b5b265b1657264b0626152654260326451321042b864b561b5b2657654b2547254215465826152b052)) = box30129_6_gram14_run32 := by decide +kernel

private def box30129_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram14_run32.bind (run row30129Orientation.signs 5 0x60212170712061207210))).map Grid.toRows)
private def box30129_6_gram14_run64 : Option (Grid 12) := box30129_6_gram14_run64Rows.map Grid.ofRows
private theorem box30129_6_gram14_run64_eq : (box30129_6_gram14_run32.bind (run row30129Orientation.signs 5 0x60212170712061207210)) = box30129_6_gram14_run64 := by decide +kernel

private theorem box30129_6_gram14_run : box30129_6_gram13_left.bind (run row30129Orientation.signs 69 0x6021217071206120721061b56073706360527642654250b16451502142b864b521b5b265b1657264b0626152654260326451321042b864b561b5b2657654b2547254215465826152b0526542312061ba42b8a6b586b5b265b194215465426142321085ba64b842b864b5b495ba85b265b2542154658285ba64b842b8b5a8b2a886b5ba85b485a285b185) = box30129_6_gram14_run64 :=
  run_from_eq row30129Orientation.signs 32 37 0x6021217071206120721061b56073706360527642654250b16451502142b864b521b5b265b1657264b0626152654260326451321042b864b561b5b2657654b2547254215465826152b0526542312061ba42b8a6b586b5b265b194215465426142321085ba64b842b864b5b495ba85b265b2542154658285ba64b842b8b5a8b2a886b5ba85b485a285b185 box30129_6_gram14_run0_eq (run_from_eq row30129Orientation.signs 32 5 0x6021217071206120721061b56073706360527642654250b16451502142b864b521b5b265b1657264b0626152654260326451321042b864b561b5b2657654b2547254215465826152b052 box30129_6_gram14_run32_eq (box30129_6_gram14_run64_eq))

def box30129_6_gram14 : Tree 12 := .close 69 0x6021217071206120721061b56073706360527642654250b16451502142b864b521b5b265b1657264b0626152654260326451321042b864b561b5b2657654b2547254215465826152b0526542312061ba42b8a6b586b5b265b194215465426142321085ba64b842b864b5b495ba85b265b2542154658285ba64b842b8b5a8b2a886b5ba85b485a285b185
private theorem box30129_6_gram14_checked : box30129_6_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram14_run (by decide +kernel)

private def box30129_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram13_right.bind (run row30129Orientation.signs 12 0x502186b564b5b2542154658264b886b5ba85428565828652))).map Grid.toRows)
private def box30129_6_gram15_run0 : Option (Grid 12) := box30129_6_gram15_run0Rows.map Grid.ofRows
private theorem box30129_6_gram15_run0_eq : (box30129_6_gram13_right.bind (run row30129Orientation.signs 12 0x502186b564b5b2542154658264b886b5ba85428565828652)) = box30129_6_gram15_run0 := by decide +kernel

private theorem box30129_6_gram15_run : box30129_6_gram13_right.bind (run row30129Orientation.signs 12 0x502186b564b5b2542154658264b886b5ba85428565828652) = box30129_6_gram15_run0 :=
  box30129_6_gram15_run0_eq

private def box30129_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram15_run0 0 0 2 8 (-150501138800688) false).map Grid.toRows)
private def box30129_6_gram15_left : Option (Grid 12) := box30129_6_gram15_leftRows.map Grid.ofRows
private theorem box30129_6_gram15_left_eq : splitChild? row30129Orientation.signs box30129_6_gram15_run0 0 0 2 8 (-150501138800688) false = box30129_6_gram15_left := by decide +kernel

private def box30129_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram15_run0 0 0 2 8 (-150501138800688) true).map Grid.toRows)
private def box30129_6_gram15_right : Option (Grid 12) := box30129_6_gram15_rightRows.map Grid.ofRows
private theorem box30129_6_gram15_right_eq : splitChild? row30129Orientation.signs box30129_6_gram15_run0 0 0 2 8 (-150501138800688) true = box30129_6_gram15_right := by decide +kernel

private def box30129_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram15_left.bind (run row30129Orientation.signs 32 0x6073604260a1a081a0714071645170417120721064b886b570636582806240626152645142a886b561b5a685a485a465765460546582408161baa6b864b886b572a5a6856485a285a682658286528152615280526142))).map Grid.toRows)
private def box30129_6_gram16_run0 : Option (Grid 12) := box30129_6_gram16_run0Rows.map Grid.ofRows
private theorem box30129_6_gram16_run0_eq : (box30129_6_gram15_left.bind (run row30129Orientation.signs 32 0x6073604260a1a081a0714071645170417120721064b886b570636582806240626152645142a886b561b5a685a485a465765460546582408161baa6b864b886b572a5a6856485a285a682658286528152615280526142)) = box30129_6_gram16_run0 := by decide +kernel

private def box30129_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram16_run0.bind (run row30129Orientation.signs 11 0x6073604260a1a081a0714071645170417120721064b8))).map Grid.toRows)
private def box30129_6_gram16_run32 : Option (Grid 12) := box30129_6_gram16_run32Rows.map Grid.ofRows
private theorem box30129_6_gram16_run32_eq : (box30129_6_gram16_run0.bind (run row30129Orientation.signs 11 0x6073604260a1a081a0714071645170417120721064b8)) = box30129_6_gram16_run32 := by decide +kernel

private theorem box30129_6_gram16_run : box30129_6_gram15_left.bind (run row30129Orientation.signs 43 0x6073604260a1a081a0714071645170417120721064b886b570636582806240626152645142a886b561b5a685a485a465765460546582408161baa6b864b886b572a5a6856485a285a682658286528152615280526142) = box30129_6_gram16_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x6073604260a1a081a0714071645170417120721064b886b570636582806240626152645142a886b561b5a685a485a465765460546582408161baa6b864b886b572a5a6856485a285a682658286528152615280526142 box30129_6_gram16_run0_eq (box30129_6_gram16_run32_eq)

def box30129_6_gram16 : Tree 12 := .close 43 0x6073604260a1a081a0714071645170417120721064b886b570636582806240626152645142a886b561b5a685a485a465765460546582408161baa6b864b886b572a5a6856485a285a682658286528152615280526142
private theorem box30129_6_gram16_checked : box30129_6_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram16_run (by decide +kernel)

private def box30129_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram15_right.bind (run row30129Orientation.signs 9 0x52848254548285424285854242b8b2656582))).map Grid.toRows)
private def box30129_6_gram17_run0 : Option (Grid 12) := box30129_6_gram17_run0Rows.map Grid.ofRows
private theorem box30129_6_gram17_run0_eq : (box30129_6_gram15_right.bind (run row30129Orientation.signs 9 0x52848254548285424285854242b8b2656582)) = box30129_6_gram17_run0 := by decide +kernel

private theorem box30129_6_gram17_run : box30129_6_gram15_right.bind (run row30129Orientation.signs 9 0x52848254548285424285854242b8b2656582) = box30129_6_gram17_run0 :=
  box30129_6_gram17_run0_eq

def box30129_6_gram17 : Tree 12 := .close 9 0x52848254548285424285854242b8b2656582
private theorem box30129_6_gram17_checked : box30129_6_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram17_run (by decide +kernel)

def box30129_6_gram15 : Tree 12 := .split 12 0x502186b564b5b2542154658264b886b5ba85428565828652 2 8 (-150501138800688) box30129_6_gram16 box30129_6_gram17
private theorem box30129_6_gram15_checked : box30129_6_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram15_run box30129_6_gram15_left_eq box30129_6_gram15_right_eq box30129_6_gram16_checked box30129_6_gram17_checked

def box30129_6_gram13 : Tree 12 := .split 19 0x42b82194b254549142b87195b194b2549154549142b872a5b495a285b2657594915465825491 5 8 (-110862914038572) box30129_6_gram14 box30129_6_gram15
private theorem box30129_6_gram13_checked : box30129_6_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram13_run box30129_6_gram13_left_eq box30129_6_gram13_right_eq box30129_6_gram14_checked box30129_6_gram15_checked

def box30129_6_gram5 : Tree 12 := .split 6 0x915454919154549142959154 2 8 (-169125404029473) box30129_6_gram6 box30129_6_gram13
theorem box30129_6_gram5_checked : box30129_6_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram5_run box30129_6_gram5_left_eq box30129_6_gram5_right_eq box30129_6_gram6_checked box30129_6_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
