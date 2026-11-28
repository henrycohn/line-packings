module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds

/-! # Gram checks for row 30129 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_3_gram3_run : box30129_3_gram2_left.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram2_left :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram2_left

private def box30129_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram2_left 0 0 5 8 (-80397301665817) false).map Grid.toRows)
private def box30129_3_gram3_left : Option (Grid 12) := box30129_3_gram3_leftRows.map Grid.ofRows
private theorem box30129_3_gram3_left_eq : splitChild? row30129Orientation.signs box30129_3_gram2_left 0 0 5 8 (-80397301665817) false = box30129_3_gram3_left := by decide +kernel

private def box30129_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram2_left 0 0 5 8 (-80397301665817) true).map Grid.toRows)
private def box30129_3_gram3_right : Option (Grid 12) := box30129_3_gram3_rightRows.map Grid.ofRows
private theorem box30129_3_gram3_right_eq : splitChild? row30129Orientation.signs box30129_3_gram2_left 0 0 5 8 (-80397301665817) true = box30129_3_gram3_right := by decide +kernel

private theorem box30129_3_gram4_run : box30129_3_gram3_left.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram3_left :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram3_left

private def box30129_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram3_left 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box30129_3_gram4_left : Option (Grid 12) := box30129_3_gram4_leftRows.map Grid.ofRows
private theorem box30129_3_gram4_left_eq : splitChild? row30129Orientation.signs box30129_3_gram3_left 0 0 4 5 (67434296973385) false = box30129_3_gram4_left := by decide +kernel

private def box30129_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram3_left 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box30129_3_gram4_right : Option (Grid 12) := box30129_3_gram4_rightRows.map Grid.ofRows
private theorem box30129_3_gram4_right_eq : splitChild? row30129Orientation.signs box30129_3_gram3_left 0 0 4 5 (67434296973385) true = box30129_3_gram4_right := by decide +kernel

private def box30129_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram4_left.bind (run row30129Orientation.signs 22 0x915454919154549185bab495ba8575949154549185baba859154549185baba859154549185ba4295ba859154))).map Grid.toRows)
private def box30129_3_gram5_run0 : Option (Grid 12) := box30129_3_gram5_run0Rows.map Grid.ofRows
private theorem box30129_3_gram5_run0_eq : (box30129_3_gram4_left.bind (run row30129Orientation.signs 22 0x915454919154549185bab495ba8575949154549185baba859154549185baba859154549185ba4295ba859154)) = box30129_3_gram5_run0 := by decide +kernel

private theorem box30129_3_gram5_run : box30129_3_gram4_left.bind (run row30129Orientation.signs 22 0x915454919154549185bab495ba8575949154549185baba859154549185baba859154549185ba4295ba859154) = box30129_3_gram5_run0 :=
  box30129_3_gram5_run0_eq

private def box30129_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram5_run0 0 0 2 8 (-166939691637969) false).map Grid.toRows)
private def box30129_3_gram5_left : Option (Grid 12) := box30129_3_gram5_leftRows.map Grid.ofRows
private theorem box30129_3_gram5_left_eq : splitChild? row30129Orientation.signs box30129_3_gram5_run0 0 0 2 8 (-166939691637969) false = box30129_3_gram5_left := by decide +kernel

private def box30129_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram5_run0 0 0 2 8 (-166939691637969) true).map Grid.toRows)
private def box30129_3_gram5_right : Option (Grid 12) := box30129_3_gram5_rightRows.map Grid.ofRows
private theorem box30129_3_gram5_right_eq : splitChild? row30129Orientation.signs box30129_3_gram5_run0 0 0 2 8 (-166939691637969) true = box30129_3_gram5_right := by decide +kernel

private def box30129_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram5_left.bind (run row30129Orientation.signs 1 0xb754))).map Grid.toRows)
private def box30129_3_gram6_run0 : Option (Grid 12) := box30129_3_gram6_run0Rows.map Grid.ofRows
private theorem box30129_3_gram6_run0_eq : (box30129_3_gram5_left.bind (run row30129Orientation.signs 1 0xb754)) = box30129_3_gram6_run0 := by decide +kernel

private theorem box30129_3_gram6_run : box30129_3_gram5_left.bind (run row30129Orientation.signs 1 0xb754) = box30129_3_gram6_run0 :=
  box30129_3_gram6_run0_eq

private def box30129_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram6_run0 0 0 5 8 (-109918985863968) false).map Grid.toRows)
private def box30129_3_gram6_left : Option (Grid 12) := box30129_3_gram6_leftRows.map Grid.ofRows
private theorem box30129_3_gram6_left_eq : splitChild? row30129Orientation.signs box30129_3_gram6_run0 0 0 5 8 (-109918985863968) false = box30129_3_gram6_left := by decide +kernel

private def box30129_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram6_run0 0 0 5 8 (-109918985863968) true).map Grid.toRows)
private def box30129_3_gram6_right : Option (Grid 12) := box30129_3_gram6_rightRows.map Grid.ofRows
private theorem box30129_3_gram6_right_eq : splitChild? row30129Orientation.signs box30129_3_gram6_run0 0 0 5 8 (-109918985863968) true = box30129_3_gram6_right := by decide +kernel

private def box30129_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram6_left.bind (run row30129Orientation.signs 32 0x61ba21baa2b8b1a672a5ba85a685a285b265658286526152614285ba21baa6b8a2b842b8b2a8a6b586b564b5a1b5ba85a285b185b265b1946582865285ba64b886b5b495ba8565828652b5a8))).map Grid.toRows)
private def box30129_3_gram7_run0 : Option (Grid 12) := box30129_3_gram7_run0Rows.map Grid.ofRows
private theorem box30129_3_gram7_run0_eq : (box30129_3_gram6_left.bind (run row30129Orientation.signs 32 0x61ba21baa2b8b1a672a5ba85a685a285b265658286526152614285ba21baa6b8a2b842b8b2a8a6b586b564b5a1b5ba85a285b185b265b1946582865285ba64b886b5b495ba8565828652b5a8)) = box30129_3_gram7_run0 := by decide +kernel

private def box30129_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram7_run0.bind (run row30129Orientation.signs 6 0x61ba21baa2b8b1a672a5ba85))).map Grid.toRows)
private def box30129_3_gram7_run32 : Option (Grid 12) := box30129_3_gram7_run32Rows.map Grid.ofRows
private theorem box30129_3_gram7_run32_eq : (box30129_3_gram7_run0.bind (run row30129Orientation.signs 6 0x61ba21baa2b8b1a672a5ba85)) = box30129_3_gram7_run32 := by decide +kernel

private theorem box30129_3_gram7_run : box30129_3_gram6_left.bind (run row30129Orientation.signs 38 0x61ba21baa2b8b1a672a5ba85a685a285b265658286526152614285ba21baa6b8a2b842b8b2a8a6b586b564b5a1b5ba85a285b185b265b1946582865285ba64b886b5b495ba8565828652b5a8) = box30129_3_gram7_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0x61ba21baa2b8b1a672a5ba85a685a285b265658286526152614285ba21baa6b8a2b842b8b2a8a6b586b564b5a1b5ba85a285b185b265b1946582865285ba64b886b5b495ba8565828652b5a8 box30129_3_gram7_run0_eq (box30129_3_gram7_run32_eq)

private def box30129_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram7_run32 0 0 2 8 (-186102659202107) false).map Grid.toRows)
private def box30129_3_gram7_left : Option (Grid 12) := box30129_3_gram7_leftRows.map Grid.ofRows
private theorem box30129_3_gram7_left_eq : splitChild? row30129Orientation.signs box30129_3_gram7_run32 0 0 2 8 (-186102659202107) false = box30129_3_gram7_left := by decide +kernel

private def box30129_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram7_run32 0 0 2 8 (-186102659202107) true).map Grid.toRows)
private def box30129_3_gram7_right : Option (Grid 12) := box30129_3_gram7_rightRows.map Grid.ofRows
private theorem box30129_3_gram7_right_eq : splitChild? row30129Orientation.signs box30129_3_gram7_run32 0 0 2 8 (-186102659202107) true = box30129_3_gram7_right := by decide +kernel

private def box30129_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram7_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652))).map Grid.toRows)
private def box30129_3_gram8_run0 : Option (Grid 12) := box30129_3_gram8_run0Rows.map Grid.ofRows
private theorem box30129_3_gram8_run0_eq : (box30129_3_gram7_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652)) = box30129_3_gram8_run0 := by decide +kernel

private theorem box30129_3_gram8_run : box30129_3_gram7_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652) = box30129_3_gram8_run0 :=
  box30129_3_gram8_run0_eq

def box30129_3_gram8 : Tree 12 := .close 6 0x615261baa6b865b865828652
private theorem box30129_3_gram8_checked : box30129_3_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram8_run (by decide +kernel)

private def box30129_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram7_right.bind (run row30129Orientation.signs 28 0x10b5b0655064b0546073b062406260527642408150616451502142b864b561b521b572a5a285b265b1658165726476546582615280526451))).map Grid.toRows)
private def box30129_3_gram9_run0 : Option (Grid 12) := box30129_3_gram9_run0Rows.map Grid.ofRows
private theorem box30129_3_gram9_run0_eq : (box30129_3_gram7_right.bind (run row30129Orientation.signs 28 0x10b5b0655064b0546073b062406260527642408150616451502142b864b561b521b572a5a285b265b1658165726476546582615280526451)) = box30129_3_gram9_run0 := by decide +kernel

private theorem box30129_3_gram9_run : box30129_3_gram7_right.bind (run row30129Orientation.signs 28 0x10b5b0655064b0546073b062406260527642408150616451502142b864b561b521b572a5a285b265b1658165726476546582615280526451) = box30129_3_gram9_run0 :=
  box30129_3_gram9_run0_eq

def box30129_3_gram9 : Tree 12 := .close 28 0x10b5b0655064b0546073b062406260527642408150616451502142b864b561b521b572a5a285b265b1658165726476546582615280526451
private theorem box30129_3_gram9_checked : box30129_3_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram9_run (by decide +kernel)

def box30129_3_gram7 : Tree 12 := .split 38 0x61ba21baa2b8b1a672a5ba85a685a285b265658286526152614285ba21baa6b8a2b842b8b2a8a6b586b564b5a1b5ba85a285b185b265b1946582865285ba64b886b5b495ba8565828652b5a8 2 8 (-186102659202107) box30129_3_gram8 box30129_3_gram9
private theorem box30129_3_gram7_checked : box30129_3_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram7_run box30129_3_gram7_left_eq box30129_3_gram7_right_eq box30129_3_gram8_checked box30129_3_gram9_checked

private def box30129_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram6_right.bind (run row30129Orientation.signs 29 0xa6b864b8648786b576546582865264b8648786b576546582865264b886b5658286b587a571957594b194658274b9a6b586b5ba85b48565828652))).map Grid.toRows)
private def box30129_3_gram10_run0 : Option (Grid 12) := box30129_3_gram10_run0Rows.map Grid.ofRows
private theorem box30129_3_gram10_run0_eq : (box30129_3_gram6_right.bind (run row30129Orientation.signs 29 0xa6b864b8648786b576546582865264b8648786b576546582865264b886b5658286b587a571957594b194658274b9a6b586b5ba85b48565828652)) = box30129_3_gram10_run0 := by decide +kernel

private theorem box30129_3_gram10_run : box30129_3_gram6_right.bind (run row30129Orientation.signs 29 0xa6b864b8648786b576546582865264b8648786b576546582865264b886b5658286b587a571957594b194658274b9a6b586b5ba85b48565828652) = box30129_3_gram10_run0 :=
  box30129_3_gram10_run0_eq

private def box30129_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram10_run0 0 0 2 8 (-186102659202107) false).map Grid.toRows)
private def box30129_3_gram10_left : Option (Grid 12) := box30129_3_gram10_leftRows.map Grid.ofRows
private theorem box30129_3_gram10_left_eq : splitChild? row30129Orientation.signs box30129_3_gram10_run0 0 0 2 8 (-186102659202107) false = box30129_3_gram10_left := by decide +kernel

private def box30129_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram10_run0 0 0 2 8 (-186102659202107) true).map Grid.toRows)
private def box30129_3_gram10_right : Option (Grid 12) := box30129_3_gram10_rightRows.map Grid.ofRows
private theorem box30129_3_gram10_right_eq : splitChild? row30129Orientation.signs box30129_3_gram10_run0 0 0 2 8 (-186102659202107) true = box30129_3_gram10_right := by decide +kernel

private def box30129_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram10_left.bind (run row30129Orientation.signs 17 0x615261ba21baa6b865b861a8b28686b5ba85a685b185817487647654658285628652))).map Grid.toRows)
private def box30129_3_gram11_run0 : Option (Grid 12) := box30129_3_gram11_run0Rows.map Grid.ofRows
private theorem box30129_3_gram11_run0_eq : (box30129_3_gram10_left.bind (run row30129Orientation.signs 17 0x615261ba21baa6b865b861a8b28686b5ba85a685b185817487647654658285628652)) = box30129_3_gram11_run0 := by decide +kernel

private theorem box30129_3_gram11_run : box30129_3_gram10_left.bind (run row30129Orientation.signs 17 0x615261ba21baa6b865b861a8b28686b5ba85a685b185817487647654658285628652) = box30129_3_gram11_run0 :=
  box30129_3_gram11_run0_eq

def box30129_3_gram11 : Tree 12 := .close 17 0x615261ba21baa6b865b861a8b28686b5ba85a685b185817487647654658285628652
private theorem box30129_3_gram11_checked : box30129_3_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram11_run (by decide +kernel)

private def box30129_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram10_right.bind (run row30129Orientation.signs 11 0x65b8b5a8ba65658285628652a6b886b5a68565828652))).map Grid.toRows)
private def box30129_3_gram12_run0 : Option (Grid 12) := box30129_3_gram12_run0Rows.map Grid.ofRows
private theorem box30129_3_gram12_run0_eq : (box30129_3_gram10_right.bind (run row30129Orientation.signs 11 0x65b8b5a8ba65658285628652a6b886b5a68565828652)) = box30129_3_gram12_run0 := by decide +kernel

private theorem box30129_3_gram12_run : box30129_3_gram10_right.bind (run row30129Orientation.signs 11 0x65b8b5a8ba65658285628652a6b886b5a68565828652) = box30129_3_gram12_run0 :=
  box30129_3_gram12_run0_eq

def box30129_3_gram12 : Tree 12 := .close 11 0x65b8b5a8ba65658285628652a6b886b5a68565828652
private theorem box30129_3_gram12_checked : box30129_3_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram12_run (by decide +kernel)

def box30129_3_gram10 : Tree 12 := .split 29 0xa6b864b8648786b576546582865264b8648786b576546582865264b886b5658286b587a571957594b194658274b9a6b586b5ba85b48565828652 2 8 (-186102659202107) box30129_3_gram11 box30129_3_gram12
private theorem box30129_3_gram10_checked : box30129_3_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram10_run box30129_3_gram10_left_eq box30129_3_gram10_right_eq box30129_3_gram11_checked box30129_3_gram12_checked

def box30129_3_gram6 : Tree 12 := .split 1 0xb754 5 8 (-109918985863968) box30129_3_gram7 box30129_3_gram10
private theorem box30129_3_gram6_checked : box30129_3_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram6_run box30129_3_gram6_left_eq box30129_3_gram6_right_eq box30129_3_gram7_checked box30129_3_gram10_checked

private def box30129_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram5_right.bind (run row30129Orientation.signs 18 0x31203210215442b82194b25442b8b254549142b872a57195a285b265b754915465825491))).map Grid.toRows)
private def box30129_3_gram13_run0 : Option (Grid 12) := box30129_3_gram13_run0Rows.map Grid.ofRows
private theorem box30129_3_gram13_run0_eq : (box30129_3_gram5_right.bind (run row30129Orientation.signs 18 0x31203210215442b82194b25442b8b254549142b872a57195a285b265b754915465825491)) = box30129_3_gram13_run0 := by decide +kernel

private theorem box30129_3_gram13_run : box30129_3_gram5_right.bind (run row30129Orientation.signs 18 0x31203210215442b82194b25442b8b254549142b872a57195a285b265b754915465825491) = box30129_3_gram13_run0 :=
  box30129_3_gram13_run0_eq

private def box30129_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram13_run0 0 0 5 8 (-109918985863968) false).map Grid.toRows)
private def box30129_3_gram13_left : Option (Grid 12) := box30129_3_gram13_leftRows.map Grid.ofRows
private theorem box30129_3_gram13_left_eq : splitChild? row30129Orientation.signs box30129_3_gram13_run0 0 0 5 8 (-109918985863968) false = box30129_3_gram13_left := by decide +kernel

private def box30129_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram13_run0 0 0 5 8 (-109918985863968) true).map Grid.toRows)
private def box30129_3_gram13_right : Option (Grid 12) := box30129_3_gram13_rightRows.map Grid.ofRows
private theorem box30129_3_gram13_right_eq : splitChild? row30129Orientation.signs box30129_3_gram13_run0 0 0 5 8 (-109918985863968) true = box30129_3_gram13_right := by decide +kernel

private def box30129_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram13_left.bind (run row30129Orientation.signs 32 0x70b9b0655074b754b054605460737063b062406260527642754265424071506164519041502142b864b561b5b265726472542154607370634062615276426542603240716451321042b864b561b5b265725421547063658261527642654260323120321085ba61ba42b8a6b586b564b5ba85b185b265b194b254725421546582614285ba42b886b564b5b495ba85b265b254658285ba64b8b5a886b5ba85))).map Grid.toRows)
private def box30129_3_gram14_run0 : Option (Grid 12) := box30129_3_gram14_run0Rows.map Grid.ofRows
private theorem box30129_3_gram14_run0_eq : (box30129_3_gram13_left.bind (run row30129Orientation.signs 32 0x70b9b0655074b754b054605460737063b062406260527642754265424071506164519041502142b864b561b5b265726472542154607370634062615276426542603240716451321042b864b561b5b265725421547063658261527642654260323120321085ba61ba42b8a6b586b564b5ba85b185b265b194b254725421546582614285ba42b886b564b5b495ba85b265b254658285ba64b8b5a886b5ba85)) = box30129_3_gram14_run0 := by decide +kernel

private def box30129_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram14_run0.bind (run row30129Orientation.signs 32 0x70b9b0655074b754b054605460737063b062406260527642754265424071506164519041502142b864b561b5b265726472542154607370634062615276426542603240716451321042b864b561b5b2657254215470636582615276426542))).map Grid.toRows)
private def box30129_3_gram14_run32 : Option (Grid 12) := box30129_3_gram14_run32Rows.map Grid.ofRows
private theorem box30129_3_gram14_run32_eq : (box30129_3_gram14_run0.bind (run row30129Orientation.signs 32 0x70b9b0655074b754b054605460737063b062406260527642754265424071506164519041502142b864b561b5b265726472542154607370634062615276426542603240716451321042b864b561b5b2657254215470636582615276426542)) = box30129_3_gram14_run32 := by decide +kernel

private def box30129_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram14_run32.bind (run row30129Orientation.signs 15 0x70b9b0655074b754b054605460737063b062406260527642754265424071))).map Grid.toRows)
private def box30129_3_gram14_run64 : Option (Grid 12) := box30129_3_gram14_run64Rows.map Grid.ofRows
private theorem box30129_3_gram14_run64_eq : (box30129_3_gram14_run32.bind (run row30129Orientation.signs 15 0x70b9b0655074b754b054605460737063b062406260527642754265424071)) = box30129_3_gram14_run64 := by decide +kernel

private theorem box30129_3_gram14_run : box30129_3_gram13_left.bind (run row30129Orientation.signs 79 0x70b9b0655074b754b054605460737063b062406260527642754265424071506164519041502142b864b561b5b265726472542154607370634062615276426542603240716451321042b864b561b5b265725421547063658261527642654260323120321085ba61ba42b8a6b586b564b5ba85b185b265b194b254725421546582614285ba42b886b564b5b495ba85b265b254658285ba64b8b5a886b5ba85) = box30129_3_gram14_run64 :=
  run_from_eq row30129Orientation.signs 32 47 0x70b9b0655074b754b054605460737063b062406260527642754265424071506164519041502142b864b561b5b265726472542154607370634062615276426542603240716451321042b864b561b5b265725421547063658261527642654260323120321085ba61ba42b8a6b586b564b5ba85b185b265b194b254725421546582614285ba42b886b564b5b495ba85b265b254658285ba64b8b5a886b5ba85 box30129_3_gram14_run0_eq (run_from_eq row30129Orientation.signs 32 15 0x70b9b0655074b754b054605460737063b062406260527642754265424071506164519041502142b864b561b5b265726472542154607370634062615276426542603240716451321042b864b561b5b2657254215470636582615276426542 box30129_3_gram14_run32_eq (box30129_3_gram14_run64_eq))

def box30129_3_gram14 : Tree 12 := .close 79 0x70b9b0655074b754b054605460737063b062406260527642754265424071506164519041502142b864b561b5b265726472542154607370634062615276426542603240716451321042b864b561b5b265725421547063658261527642654260323120321085ba61ba42b8a6b586b564b5ba85b185b265b194b254725421546582614285ba42b886b564b5b495ba85b265b254658285ba64b8b5a886b5ba85
private theorem box30129_3_gram14_checked : box30129_3_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram14_run (by decide +kernel)

private def box30129_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram13_right.bind (run row30129Orientation.signs 32 0x605460737042504240717210706376547254605440714051502164b52154706365826032321042b886b57195b26575947654b2542154658274b964b886b5b485428565828652))).map Grid.toRows)
private def box30129_3_gram15_run0 : Option (Grid 12) := box30129_3_gram15_run0Rows.map Grid.ofRows
private theorem box30129_3_gram15_run0_eq : (box30129_3_gram13_right.bind (run row30129Orientation.signs 32 0x605460737042504240717210706376547254605440714051502164b52154706365826032321042b886b57195b26575947654b2542154658274b964b886b5b485428565828652)) = box30129_3_gram15_run0 := by decide +kernel

private def box30129_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram15_run0.bind (run row30129Orientation.signs 3 0x605460737042))).map Grid.toRows)
private def box30129_3_gram15_run32 : Option (Grid 12) := box30129_3_gram15_run32Rows.map Grid.ofRows
private theorem box30129_3_gram15_run32_eq : (box30129_3_gram15_run0.bind (run row30129Orientation.signs 3 0x605460737042)) = box30129_3_gram15_run32 := by decide +kernel

private theorem box30129_3_gram15_run : box30129_3_gram13_right.bind (run row30129Orientation.signs 35 0x605460737042504240717210706376547254605440714051502164b52154706365826032321042b886b57195b26575947654b2542154658274b964b886b5b485428565828652) = box30129_3_gram15_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x605460737042504240717210706376547254605440714051502164b52154706365826032321042b886b57195b26575947654b2542154658274b964b886b5b485428565828652 box30129_3_gram15_run0_eq (box30129_3_gram15_run32_eq)

def box30129_3_gram15 : Tree 12 := .close 35 0x605460737042504240717210706376547254605440714051502164b52154706365826032321042b886b57195b26575947654b2542154658274b964b886b5b485428565828652
private theorem box30129_3_gram15_checked : box30129_3_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram15_run (by decide +kernel)

def box30129_3_gram13 : Tree 12 := .split 18 0x31203210215442b82194b25442b8b254549142b872a57195a285b265b754915465825491 5 8 (-109918985863968) box30129_3_gram14 box30129_3_gram15
private theorem box30129_3_gram13_checked : box30129_3_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram13_run box30129_3_gram13_left_eq box30129_3_gram13_right_eq box30129_3_gram14_checked box30129_3_gram15_checked

def box30129_3_gram5 : Tree 12 := .split 22 0x915454919154549185bab495ba8575949154549185baba859154549185baba859154549185ba4295ba859154 2 8 (-166939691637969) box30129_3_gram6 box30129_3_gram13
private theorem box30129_3_gram5_checked : box30129_3_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram5_run box30129_3_gram5_left_eq box30129_3_gram5_right_eq box30129_3_gram6_checked box30129_3_gram13_checked

private def box30129_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_3_gram16_run0 : Option (Grid 12) := box30129_3_gram16_run0Rows.map Grid.ofRows
private theorem box30129_3_gram16_run0_eq : (box30129_3_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_3_gram16_run0 := by decide +kernel

private theorem box30129_3_gram16_run : box30129_3_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_3_gram16_run0 :=
  box30129_3_gram16_run0_eq

private def box30129_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram16_run0 0 0 2 8 (-166939691637969) false).map Grid.toRows)
private def box30129_3_gram16_left : Option (Grid 12) := box30129_3_gram16_leftRows.map Grid.ofRows
private theorem box30129_3_gram16_left_eq : splitChild? row30129Orientation.signs box30129_3_gram16_run0 0 0 2 8 (-166939691637969) false = box30129_3_gram16_left := by decide +kernel

private def box30129_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram16_run0 0 0 2 8 (-166939691637969) true).map Grid.toRows)
private def box30129_3_gram16_right : Option (Grid 12) := box30129_3_gram16_rightRows.map Grid.ofRows
private theorem box30129_3_gram16_right_eq : splitChild? row30129Orientation.signs box30129_3_gram16_run0 0 0 2 8 (-166939691637969) true = box30129_3_gram16_right := by decide +kernel

private theorem box30129_3_gram17_run : box30129_3_gram16_left.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram16_left :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram16_left

private def box30129_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram16_left 0 0 5 8 (-109918985863968) false).map Grid.toRows)
private def box30129_3_gram17_left : Option (Grid 12) := box30129_3_gram17_leftRows.map Grid.ofRows
private theorem box30129_3_gram17_left_eq : splitChild? row30129Orientation.signs box30129_3_gram16_left 0 0 5 8 (-109918985863968) false = box30129_3_gram17_left := by decide +kernel

private def box30129_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram16_left 0 0 5 8 (-109918985863968) true).map Grid.toRows)
private def box30129_3_gram17_right : Option (Grid 12) := box30129_3_gram17_rightRows.map Grid.ofRows
private theorem box30129_3_gram17_right_eq : splitChild? row30129Orientation.signs box30129_3_gram16_left 0 0 5 8 (-109918985863968) true = box30129_3_gram17_right := by decide +kernel

private def box30129_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram17_left.bind (run row30129Orientation.signs 32 0x61bab1a6a68565826152614221baa6b864b8a2b842b8b2a8a6b586b5a1b5ba85a285b185b26565828652425185ba21ba86b5ba85b265658285ba86b5ba85a285b1946582865285bab5a8ba85b485))).map Grid.toRows)
private def box30129_3_gram18_run0 : Option (Grid 12) := box30129_3_gram18_run0Rows.map Grid.ofRows
private theorem box30129_3_gram18_run0_eq : (box30129_3_gram17_left.bind (run row30129Orientation.signs 32 0x61bab1a6a68565826152614221baa6b864b8a2b842b8b2a8a6b586b5a1b5ba85a285b185b26565828652425185ba21ba86b5ba85b265658285ba86b5ba85a285b1946582865285bab5a8ba85b485)) = box30129_3_gram18_run0 := by decide +kernel

private def box30129_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram18_run0.bind (run row30129Orientation.signs 7 0x61bab1a6a68565826152614221ba))).map Grid.toRows)
private def box30129_3_gram18_run32 : Option (Grid 12) := box30129_3_gram18_run32Rows.map Grid.ofRows
private theorem box30129_3_gram18_run32_eq : (box30129_3_gram18_run0.bind (run row30129Orientation.signs 7 0x61bab1a6a68565826152614221ba)) = box30129_3_gram18_run32 := by decide +kernel

private theorem box30129_3_gram18_run : box30129_3_gram17_left.bind (run row30129Orientation.signs 39 0x61bab1a6a68565826152614221baa6b864b8a2b842b8b2a8a6b586b5a1b5ba85a285b185b26565828652425185ba21ba86b5ba85b265658285ba86b5ba85a285b1946582865285bab5a8ba85b485) = box30129_3_gram18_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x61bab1a6a68565826152614221baa6b864b8a2b842b8b2a8a6b586b5a1b5ba85a285b185b26565828652425185ba21ba86b5ba85b265658285ba86b5ba85a285b1946582865285bab5a8ba85b485 box30129_3_gram18_run0_eq (box30129_3_gram18_run32_eq)

private def box30129_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram18_run32 0 0 4 5 (90406185272195) false).map Grid.toRows)
private def box30129_3_gram18_left : Option (Grid 12) := box30129_3_gram18_leftRows.map Grid.ofRows
private theorem box30129_3_gram18_left_eq : splitChild? row30129Orientation.signs box30129_3_gram18_run32 0 0 4 5 (90406185272195) false = box30129_3_gram18_left := by decide +kernel

private def box30129_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram18_run32 0 0 4 5 (90406185272195) true).map Grid.toRows)
private def box30129_3_gram18_right : Option (Grid 12) := box30129_3_gram18_rightRows.map Grid.ofRows
private theorem box30129_3_gram18_right_eq : splitChild? row30129Orientation.signs box30129_3_gram18_run32 0 0 4 5 (90406185272195) true = box30129_3_gram18_right := by decide +kernel

private def box30129_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram18_left.bind (run row30129Orientation.signs 6 0x7264764272a5756464514251))).map Grid.toRows)
private def box30129_3_gram19_run0 : Option (Grid 12) := box30129_3_gram19_run0Rows.map Grid.ofRows
private theorem box30129_3_gram19_run0_eq : (box30129_3_gram18_left.bind (run row30129Orientation.signs 6 0x7264764272a5756464514251)) = box30129_3_gram19_run0 := by decide +kernel

private theorem box30129_3_gram19_run : box30129_3_gram18_left.bind (run row30129Orientation.signs 6 0x7264764272a5756464514251) = box30129_3_gram19_run0 :=
  box30129_3_gram19_run0_eq

private def box30129_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram19_run0 0 0 2 8 (-186102659202107) false).map Grid.toRows)
private def box30129_3_gram19_left : Option (Grid 12) := box30129_3_gram19_leftRows.map Grid.ofRows
private theorem box30129_3_gram19_left_eq : splitChild? row30129Orientation.signs box30129_3_gram19_run0 0 0 2 8 (-186102659202107) false = box30129_3_gram19_left := by decide +kernel

private def box30129_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram19_run0 0 0 2 8 (-186102659202107) true).map Grid.toRows)
private def box30129_3_gram19_right : Option (Grid 12) := box30129_3_gram19_rightRows.map Grid.ofRows
private theorem box30129_3_gram19_right_eq : splitChild? row30129Orientation.signs box30129_3_gram19_run0 0 0 2 8 (-186102659202107) true = box30129_3_gram19_right := by decide +kernel

private def box30129_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram19_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652))).map Grid.toRows)
private def box30129_3_gram20_run0 : Option (Grid 12) := box30129_3_gram20_run0Rows.map Grid.ofRows
private theorem box30129_3_gram20_run0_eq : (box30129_3_gram19_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652)) = box30129_3_gram20_run0 := by decide +kernel

private theorem box30129_3_gram20_run : box30129_3_gram19_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652) = box30129_3_gram20_run0 :=
  box30129_3_gram20_run0_eq

def box30129_3_gram20 : Tree 12 := .close 5 0x615261baa6b865b88652
private theorem box30129_3_gram20_checked : box30129_3_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram20_run (by decide +kernel)

private def box30129_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram19_right.bind (run row30129Orientation.signs 23 0x506460546073706340626052764240815061502164b842b886b561b521b572a5a285b265b1658165756465828052))).map Grid.toRows)
private def box30129_3_gram21_run0 : Option (Grid 12) := box30129_3_gram21_run0Rows.map Grid.ofRows
private theorem box30129_3_gram21_run0_eq : (box30129_3_gram19_right.bind (run row30129Orientation.signs 23 0x506460546073706340626052764240815061502164b842b886b561b521b572a5a285b265b1658165756465828052)) = box30129_3_gram21_run0 := by decide +kernel

private theorem box30129_3_gram21_run : box30129_3_gram19_right.bind (run row30129Orientation.signs 23 0x506460546073706340626052764240815061502164b842b886b561b521b572a5a285b265b1658165756465828052) = box30129_3_gram21_run0 :=
  box30129_3_gram21_run0_eq

def box30129_3_gram21 : Tree 12 := .close 23 0x506460546073706340626052764240815061502164b842b886b561b521b572a5a285b265b1658165756465828052
private theorem box30129_3_gram21_checked : box30129_3_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram21_run (by decide +kernel)

def box30129_3_gram19 : Tree 12 := .split 6 0x7264764272a5756464514251 2 8 (-186102659202107) box30129_3_gram20 box30129_3_gram21
private theorem box30129_3_gram19_checked : box30129_3_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram19_run box30129_3_gram19_left_eq box30129_3_gram19_right_eq box30129_3_gram20_checked box30129_3_gram21_checked

private def box30129_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram18_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b19491546152b451))).map Grid.toRows)
private def box30129_3_gram22_run0 : Option (Grid 12) := box30129_3_gram22_run0Rows.map Grid.ofRows
private theorem box30129_3_gram22_run0_eq : (box30129_3_gram18_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b19491546152b451)) = box30129_3_gram22_run0 := by decide +kernel

private theorem box30129_3_gram22_run : box30129_3_gram18_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b19491546152b451) = box30129_3_gram22_run0 :=
  box30129_3_gram22_run0_eq

def box30129_3_gram22 : Tree 12 := .close 7 0x81b681b561b5b19491546152b451
private theorem box30129_3_gram22_checked : box30129_3_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram22_run (by decide +kernel)

def box30129_3_gram18 : Tree 12 := .split 39 0x61bab1a6a68565826152614221baa6b864b8a2b842b8b2a8a6b586b5a1b5ba85a285b185b26565828652425185ba21ba86b5ba85b265658285ba86b5ba85a285b1946582865285bab5a8ba85b485 4 5 (90406185272195) box30129_3_gram19 box30129_3_gram22
private theorem box30129_3_gram18_checked : box30129_3_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram18_run box30129_3_gram18_left_eq box30129_3_gram18_right_eq box30129_3_gram19_checked box30129_3_gram22_checked

private def box30129_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram17_right.bind (run row30129Orientation.signs 5 0x86b5658286b565828652))).map Grid.toRows)
private def box30129_3_gram23_run0 : Option (Grid 12) := box30129_3_gram23_run0Rows.map Grid.ofRows
private theorem box30129_3_gram23_run0_eq : (box30129_3_gram17_right.bind (run row30129Orientation.signs 5 0x86b5658286b565828652)) = box30129_3_gram23_run0 := by decide +kernel

private theorem box30129_3_gram23_run : box30129_3_gram17_right.bind (run row30129Orientation.signs 5 0x86b5658286b565828652) = box30129_3_gram23_run0 :=
  box30129_3_gram23_run0_eq

private def box30129_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram23_run0 0 0 4 5 (90406185272195) false).map Grid.toRows)
private def box30129_3_gram23_left : Option (Grid 12) := box30129_3_gram23_leftRows.map Grid.ofRows
private theorem box30129_3_gram23_left_eq : splitChild? row30129Orientation.signs box30129_3_gram23_run0 0 0 4 5 (90406185272195) false = box30129_3_gram23_left := by decide +kernel

private def box30129_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram23_run0 0 0 4 5 (90406185272195) true).map Grid.toRows)
private def box30129_3_gram23_right : Option (Grid 12) := box30129_3_gram23_rightRows.map Grid.ofRows
private theorem box30129_3_gram23_right_eq : splitChild? row30129Orientation.signs box30129_3_gram23_run0 0 0 4 5 (90406185272195) true = box30129_3_gram23_right := by decide +kernel

private def box30129_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram23_left.bind (run row30129Orientation.signs 8 0xa6b886b565828652658286b565828652))).map Grid.toRows)
private def box30129_3_gram24_run0 : Option (Grid 12) := box30129_3_gram24_run0Rows.map Grid.ofRows
private theorem box30129_3_gram24_run0_eq : (box30129_3_gram23_left.bind (run row30129Orientation.signs 8 0xa6b886b565828652658286b565828652)) = box30129_3_gram24_run0 := by decide +kernel

private theorem box30129_3_gram24_run : box30129_3_gram23_left.bind (run row30129Orientation.signs 8 0xa6b886b565828652658286b565828652) = box30129_3_gram24_run0 :=
  box30129_3_gram24_run0_eq

private def box30129_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram24_run0 0 0 2 8 (-186102659202107) false).map Grid.toRows)
private def box30129_3_gram24_left : Option (Grid 12) := box30129_3_gram24_leftRows.map Grid.ofRows
private theorem box30129_3_gram24_left_eq : splitChild? row30129Orientation.signs box30129_3_gram24_run0 0 0 2 8 (-186102659202107) false = box30129_3_gram24_left := by decide +kernel

private def box30129_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram24_run0 0 0 2 8 (-186102659202107) true).map Grid.toRows)
private def box30129_3_gram24_right : Option (Grid 12) := box30129_3_gram24_rightRows.map Grid.ofRows
private theorem box30129_3_gram24_right_eq : splitChild? row30129Orientation.signs box30129_3_gram24_run0 0 0 2 8 (-186102659202107) true = box30129_3_gram24_right := by decide +kernel

private def box30129_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram24_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562))).map Grid.toRows)
private def box30129_3_gram25_run0 : Option (Grid 12) := box30129_3_gram25_run0Rows.map Grid.ofRows
private theorem box30129_3_gram25_run0_eq : (box30129_3_gram24_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562)) = box30129_3_gram25_run0 := by decide +kernel

private theorem box30129_3_gram25_run : box30129_3_gram24_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562) = box30129_3_gram25_run0 :=
  box30129_3_gram25_run0_eq

def box30129_3_gram25 : Tree 12 := .close 5 0x865265b886b565828562
private theorem box30129_3_gram25_checked : box30129_3_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram25_run (by decide +kernel)

private def box30129_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram24_right.bind (run row30129Orientation.signs 13 0x65b8b5a885a686b5a685ba65a68265828562865286b5a2856582))).map Grid.toRows)
private def box30129_3_gram26_run0 : Option (Grid 12) := box30129_3_gram26_run0Rows.map Grid.ofRows
private theorem box30129_3_gram26_run0_eq : (box30129_3_gram24_right.bind (run row30129Orientation.signs 13 0x65b8b5a885a686b5a685ba65a68265828562865286b5a2856582)) = box30129_3_gram26_run0 := by decide +kernel

private theorem box30129_3_gram26_run : box30129_3_gram24_right.bind (run row30129Orientation.signs 13 0x65b8b5a885a686b5a685ba65a68265828562865286b5a2856582) = box30129_3_gram26_run0 :=
  box30129_3_gram26_run0_eq

def box30129_3_gram26 : Tree 12 := .close 13 0x65b8b5a885a686b5a685ba65a68265828562865286b5a2856582
private theorem box30129_3_gram26_checked : box30129_3_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram26_run (by decide +kernel)

def box30129_3_gram24 : Tree 12 := .split 8 0xa6b886b565828652658286b565828652 2 8 (-186102659202107) box30129_3_gram25 box30129_3_gram26
private theorem box30129_3_gram24_checked : box30129_3_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram24_run box30129_3_gram24_left_eq box30129_3_gram24_right_eq box30129_3_gram25_checked box30129_3_gram26_checked

private def box30129_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram23_right.bind (run row30129Orientation.signs 9 0xa6b864b886b565828652658286b565828652))).map Grid.toRows)
private def box30129_3_gram27_run0 : Option (Grid 12) := box30129_3_gram27_run0Rows.map Grid.ofRows
private theorem box30129_3_gram27_run0_eq : (box30129_3_gram23_right.bind (run row30129Orientation.signs 9 0xa6b864b886b565828652658286b565828652)) = box30129_3_gram27_run0 := by decide +kernel

private theorem box30129_3_gram27_run : box30129_3_gram23_right.bind (run row30129Orientation.signs 9 0xa6b864b886b565828652658286b565828652) = box30129_3_gram27_run0 :=
  box30129_3_gram27_run0_eq

private def box30129_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram27_run0 0 0 2 8 (-186102659202107) false).map Grid.toRows)
private def box30129_3_gram27_left : Option (Grid 12) := box30129_3_gram27_leftRows.map Grid.ofRows
private theorem box30129_3_gram27_left_eq : splitChild? row30129Orientation.signs box30129_3_gram27_run0 0 0 2 8 (-186102659202107) false = box30129_3_gram27_left := by decide +kernel

private def box30129_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram27_run0 0 0 2 8 (-186102659202107) true).map Grid.toRows)
private def box30129_3_gram27_right : Option (Grid 12) := box30129_3_gram27_rightRows.map Grid.ofRows
private theorem box30129_3_gram27_right_eq : splitChild? row30129Orientation.signs box30129_3_gram27_run0 0 0 2 8 (-186102659202107) true = box30129_3_gram27_right := by decide +kernel

private def box30129_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram27_left.bind (run row30129Orientation.signs 11 0x42b942b8b2a8b486b28686b56485a285658285628652))).map Grid.toRows)
private def box30129_3_gram28_run0 : Option (Grid 12) := box30129_3_gram28_run0Rows.map Grid.ofRows
private theorem box30129_3_gram28_run0_eq : (box30129_3_gram27_left.bind (run row30129Orientation.signs 11 0x42b942b8b2a8b486b28686b56485a285658285628652)) = box30129_3_gram28_run0 := by decide +kernel

private theorem box30129_3_gram28_run : box30129_3_gram27_left.bind (run row30129Orientation.signs 11 0x42b942b8b2a8b486b28686b56485a285658285628652) = box30129_3_gram28_run0 :=
  box30129_3_gram28_run0_eq

def box30129_3_gram28 : Tree 12 := .close 11 0x42b942b8b2a8b486b28686b56485a285658285628652
private theorem box30129_3_gram28_checked : box30129_3_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram28_run (by decide +kernel)

private def box30129_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram27_right.bind (run row30129Orientation.signs 13 0x65b8b5a885a686b5a685ba65a68265828562865286b5a2856582))).map Grid.toRows)
private def box30129_3_gram29_run0 : Option (Grid 12) := box30129_3_gram29_run0Rows.map Grid.ofRows
private theorem box30129_3_gram29_run0_eq : (box30129_3_gram27_right.bind (run row30129Orientation.signs 13 0x65b8b5a885a686b5a685ba65a68265828562865286b5a2856582)) = box30129_3_gram29_run0 := by decide +kernel

private theorem box30129_3_gram29_run : box30129_3_gram27_right.bind (run row30129Orientation.signs 13 0x65b8b5a885a686b5a685ba65a68265828562865286b5a2856582) = box30129_3_gram29_run0 :=
  box30129_3_gram29_run0_eq

def box30129_3_gram29 : Tree 12 := .close 13 0x65b8b5a885a686b5a685ba65a68265828562865286b5a2856582
private theorem box30129_3_gram29_checked : box30129_3_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram29_run (by decide +kernel)

def box30129_3_gram27 : Tree 12 := .split 9 0xa6b864b886b565828652658286b565828652 2 8 (-186102659202107) box30129_3_gram28 box30129_3_gram29
private theorem box30129_3_gram27_checked : box30129_3_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram27_run box30129_3_gram27_left_eq box30129_3_gram27_right_eq box30129_3_gram28_checked box30129_3_gram29_checked

def box30129_3_gram23 : Tree 12 := .split 5 0x86b5658286b565828652 4 5 (90406185272195) box30129_3_gram24 box30129_3_gram27
private theorem box30129_3_gram23_checked : box30129_3_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram23_run box30129_3_gram23_left_eq box30129_3_gram23_right_eq box30129_3_gram24_checked box30129_3_gram27_checked

def box30129_3_gram17 : Tree 12 := .split 0 0x0 5 8 (-109918985863968) box30129_3_gram18 box30129_3_gram23
private theorem box30129_3_gram17_checked : box30129_3_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram17_run box30129_3_gram17_left_eq box30129_3_gram17_right_eq box30129_3_gram18_checked box30129_3_gram23_checked

private def box30129_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram16_right.bind (run row30129Orientation.signs 2 0xb2656582))).map Grid.toRows)
private def box30129_3_gram30_run0 : Option (Grid 12) := box30129_3_gram30_run0Rows.map Grid.ofRows
private theorem box30129_3_gram30_run0_eq : (box30129_3_gram16_right.bind (run row30129Orientation.signs 2 0xb2656582)) = box30129_3_gram30_run0 := by decide +kernel

private theorem box30129_3_gram30_run : box30129_3_gram16_right.bind (run row30129Orientation.signs 2 0xb2656582) = box30129_3_gram30_run0 :=
  box30129_3_gram30_run0_eq

private def box30129_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram30_run0 0 0 5 8 (-109918985863968) false).map Grid.toRows)
private def box30129_3_gram30_left : Option (Grid 12) := box30129_3_gram30_leftRows.map Grid.ofRows
private theorem box30129_3_gram30_left_eq : splitChild? row30129Orientation.signs box30129_3_gram30_run0 0 0 5 8 (-109918985863968) false = box30129_3_gram30_left := by decide +kernel

private def box30129_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram30_run0 0 0 5 8 (-109918985863968) true).map Grid.toRows)
private def box30129_3_gram30_right : Option (Grid 12) := box30129_3_gram30_rightRows.map Grid.ofRows
private theorem box30129_3_gram30_right_eq : splitChild? row30129Orientation.signs box30129_3_gram30_run0 0 0 5 8 (-109918985863968) true = box30129_3_gram30_right := by decide +kernel

private def box30129_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram30_left.bind (run row30129Orientation.signs 32 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5a285b265b16570636582b0626152b052603250213120321085ba61ba42b886b5a1b521b5ba85a685b265b2947654658261423120321042b8a6b586b564b5b265b2942194658242b886b5b265b294658285ba42b886b5ba856582425185ba86b5ba85b265b1942194658285ba64b842b8b5a8b2a8759886b5ba85b485a285b185))).map Grid.toRows)
private def box30129_3_gram31_run0 : Option (Grid 12) := box30129_3_gram31_run0Rows.map Grid.ofRows
private theorem box30129_3_gram31_run0_eq : (box30129_3_gram30_left.bind (run row30129Orientation.signs 32 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5a285b265b16570636582b0626152b052603250213120321085ba61ba42b886b5a1b521b5ba85a685b265b2947654658261423120321042b8a6b586b564b5b265b2942194658242b886b5b265b294658285ba42b886b5ba856582425185ba86b5ba85b265b1942194658285ba64b842b8b5a8b2a8759886b5ba85b485a285b185)) = box30129_3_gram31_run0 := by decide +kernel

private def box30129_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram31_run0.bind (run row30129Orientation.signs 32 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5a285b265b16570636582b0626152b052603250213120321085ba61ba42b886b5a1b521b5ba85a685b265b2947654658261423120321042b8a6b586b564b5b265))).map Grid.toRows)
private def box30129_3_gram31_run32 : Option (Grid 12) := box30129_3_gram31_run32Rows.map Grid.ofRows
private theorem box30129_3_gram31_run32_eq : (box30129_3_gram31_run0.bind (run row30129Orientation.signs 32 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5a285b265b16570636582b0626152b052603250213120321085ba61ba42b886b5a1b521b5ba85a685b265b2947654658261423120321042b8a6b586b564b5b265)) = box30129_3_gram31_run32 := by decide +kernel

private def box30129_3_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram31_run32.bind (run row30129Orientation.signs 32 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5))).map Grid.toRows)
private def box30129_3_gram31_run64 : Option (Grid 12) := box30129_3_gram31_run64Rows.map Grid.ofRows
private theorem box30129_3_gram31_run64_eq : (box30129_3_gram31_run32.bind (run row30129Orientation.signs 32 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5)) = box30129_3_gram31_run64 := by decide +kernel

private def box30129_3_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram31_run64.bind (run row30129Orientation.signs 13 0x6073604260a1a071407170417163706340626152605240527642))).map Grid.toRows)
private def box30129_3_gram31_run96 : Option (Grid 12) := box30129_3_gram31_run96Rows.map Grid.ofRows
private theorem box30129_3_gram31_run96_eq : (box30129_3_gram31_run64.bind (run row30129Orientation.signs 13 0x6073604260a1a071407170417163706340626152605240527642)) = box30129_3_gram31_run96 := by decide +kernel

private theorem box30129_3_gram31_run : box30129_3_gram30_left.bind (run row30129Orientation.signs 109 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5a285b265b16570636582b0626152b052603250213120321085ba61ba42b886b5a1b521b5ba85a685b265b2947654658261423120321042b8a6b586b564b5b265b2942194658242b886b5b265b294658285ba42b886b5ba856582425185ba86b5ba85b265b1942194658285ba64b842b8b5a8b2a8759886b5ba85b485a285b185) = box30129_3_gram31_run96 :=
  run_from_eq row30129Orientation.signs 32 77 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5a285b265b16570636582b0626152b052603250213120321085ba61ba42b886b5a1b521b5ba85a685b265b2947654658261423120321042b8a6b586b564b5b265b2942194658242b886b5b265b294658285ba42b886b5ba856582425185ba86b5ba85b265b1942194658285ba64b842b8b5a8b2a8759886b5ba85b485a285b185 box30129_3_gram31_run0_eq (run_from_eq row30129Orientation.signs 32 45 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5a285b265b16570636582b0626152b052603250213120321085ba61ba42b886b5a1b521b5ba85a685b265b2947654658261423120321042b8a6b586b564b5b265 box30129_3_gram31_run32_eq (run_from_eq row30129Orientation.signs 32 13 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5 box30129_3_gram31_run64_eq (box30129_3_gram31_run96_eq)))

def box30129_3_gram31 : Tree 12 := .close 109 0x6073604260a1a07140717041716370634062615260524052764250b1645171a072303120321042b861b521b5a0b572a57195b265756470636582b0626152b052a0526052764250b16451b2515021723086b564b561b521b572a5a285b265b16570636582b0626152b052603250213120321085ba61ba42b886b5a1b521b5ba85a685b265b2947654658261423120321042b8a6b586b564b5b265b2942194658242b886b5b265b294658285ba42b886b5ba856582425185ba86b5ba85b265b1942194658285ba64b842b8b5a8b2a8759886b5ba85b485a285b185
private theorem box30129_3_gram31_checked : box30129_3_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram31_run (by decide +kernel)

private def box30129_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram30_right.bind (run row30129Orientation.signs 17 0x86b5658286b5658286b52194658264b842b886b5ba85b285a285b185b26565828652))).map Grid.toRows)
private def box30129_3_gram32_run0 : Option (Grid 12) := box30129_3_gram32_run0Rows.map Grid.ofRows
private theorem box30129_3_gram32_run0_eq : (box30129_3_gram30_right.bind (run row30129Orientation.signs 17 0x86b5658286b5658286b52194658264b842b886b5ba85b285a285b185b26565828652)) = box30129_3_gram32_run0 := by decide +kernel

private theorem box30129_3_gram32_run : box30129_3_gram30_right.bind (run row30129Orientation.signs 17 0x86b5658286b5658286b52194658264b842b886b5ba85b285a285b185b26565828652) = box30129_3_gram32_run0 :=
  box30129_3_gram32_run0_eq

private def box30129_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram32_run0 0 0 4 5 (90406185272195) false).map Grid.toRows)
private def box30129_3_gram32_left : Option (Grid 12) := box30129_3_gram32_leftRows.map Grid.ofRows
private theorem box30129_3_gram32_left_eq : splitChild? row30129Orientation.signs box30129_3_gram32_run0 0 0 4 5 (90406185272195) false = box30129_3_gram32_left := by decide +kernel

private def box30129_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram32_run0 0 0 4 5 (90406185272195) true).map Grid.toRows)
private def box30129_3_gram32_right : Option (Grid 12) := box30129_3_gram32_rightRows.map Grid.ofRows
private theorem box30129_3_gram32_right_eq : splitChild? row30129Orientation.signs box30129_3_gram32_run0 0 0 4 5 (90406185272195) true = box30129_3_gram32_right := by decide +kernel

private def box30129_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram32_left.bind (run row30129Orientation.signs 6 0x86b575949854915465824251))).map Grid.toRows)
private def box30129_3_gram33_run0 : Option (Grid 12) := box30129_3_gram33_run0Rows.map Grid.ofRows
private theorem box30129_3_gram33_run0_eq : (box30129_3_gram32_left.bind (run row30129Orientation.signs 6 0x86b575949854915465824251)) = box30129_3_gram33_run0 := by decide +kernel

private theorem box30129_3_gram33_run : box30129_3_gram32_left.bind (run row30129Orientation.signs 6 0x86b575949854915465824251) = box30129_3_gram33_run0 :=
  box30129_3_gram33_run0_eq

private def box30129_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram33_run0 0 0 2 8 (-147776724073831) false).map Grid.toRows)
private def box30129_3_gram33_left : Option (Grid 12) := box30129_3_gram33_leftRows.map Grid.ofRows
private theorem box30129_3_gram33_left_eq : splitChild? row30129Orientation.signs box30129_3_gram33_run0 0 0 2 8 (-147776724073831) false = box30129_3_gram33_left := by decide +kernel

private def box30129_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram33_run0 0 0 2 8 (-147776724073831) true).map Grid.toRows)
private def box30129_3_gram33_right : Option (Grid 12) := box30129_3_gram33_rightRows.map Grid.ofRows
private theorem box30129_3_gram33_right_eq : splitChild? row30129Orientation.signs box30129_3_gram33_run0 0 0 2 8 (-147776724073831) true = box30129_3_gram33_right := by decide +kernel

private def box30129_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram33_left.bind (run row30129Orientation.signs 32 0x602121707120721072a57195608575646154607370638052605276426451502161bab1a6726476542154b1a2a6826582806261526142a6b864b842b8b28686b572a56485b285a28565828652))).map Grid.toRows)
private def box30129_3_gram34_run0 : Option (Grid 12) := box30129_3_gram34_run0Rows.map Grid.ofRows
private theorem box30129_3_gram34_run0_eq : (box30129_3_gram33_left.bind (run row30129Orientation.signs 32 0x602121707120721072a57195608575646154607370638052605276426451502161bab1a6726476542154b1a2a6826582806261526142a6b864b842b8b28686b572a56485b285a28565828652)) = box30129_3_gram34_run0 := by decide +kernel

private def box30129_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram34_run0.bind (run row30129Orientation.signs 6 0x602121707120721072a57195))).map Grid.toRows)
private def box30129_3_gram34_run32 : Option (Grid 12) := box30129_3_gram34_run32Rows.map Grid.ofRows
private theorem box30129_3_gram34_run32_eq : (box30129_3_gram34_run0.bind (run row30129Orientation.signs 6 0x602121707120721072a57195)) = box30129_3_gram34_run32 := by decide +kernel

private theorem box30129_3_gram34_run : box30129_3_gram33_left.bind (run row30129Orientation.signs 38 0x602121707120721072a57195608575646154607370638052605276426451502161bab1a6726476542154b1a2a6826582806261526142a6b864b842b8b28686b572a56485b285a28565828652) = box30129_3_gram34_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0x602121707120721072a57195608575646154607370638052605276426451502161bab1a6726476542154b1a2a6826582806261526142a6b864b842b8b28686b572a56485b285a28565828652 box30129_3_gram34_run0_eq (box30129_3_gram34_run32_eq)

def box30129_3_gram34 : Tree 12 := .close 38 0x602121707120721072a57195608575646154607370638052605276426451502161bab1a6726476542154b1a2a6826582806261526142a6b864b842b8b28686b572a56485b285a28565828652
private theorem box30129_3_gram34_checked : box30129_3_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram34_run (by decide +kernel)

private def box30129_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram33_right.bind (run row30129Orientation.signs 32 0x741071957564706364b26582b4824062605240528542502142b886b564b56495b265b29421947654649296826582984242b8b49886b564b5b285b26565829842))).map Grid.toRows)
private def box30129_3_gram35_run0 : Option (Grid 12) := box30129_3_gram35_run0Rows.map Grid.ofRows
private theorem box30129_3_gram35_run0_eq : (box30129_3_gram33_right.bind (run row30129Orientation.signs 32 0x741071957564706364b26582b4824062605240528542502142b886b564b56495b265b29421947654649296826582984242b8b49886b564b5b285b26565829842)) = box30129_3_gram35_run0 := by decide +kernel

private theorem box30129_3_gram35_run : box30129_3_gram33_right.bind (run row30129Orientation.signs 32 0x741071957564706364b26582b4824062605240528542502142b886b564b56495b265b29421947654649296826582984242b8b49886b564b5b285b26565829842) = box30129_3_gram35_run0 :=
  box30129_3_gram35_run0_eq

def box30129_3_gram35 : Tree 12 := .close 32 0x741071957564706364b26582b4824062605240528542502142b886b564b56495b265b29421947654649296826582984242b8b49886b564b5b285b26565829842
private theorem box30129_3_gram35_checked : box30129_3_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram35_run (by decide +kernel)

def box30129_3_gram33 : Tree 12 := .split 6 0x86b575949854915465824251 2 8 (-147776724073831) box30129_3_gram34 box30129_3_gram35
private theorem box30129_3_gram33_checked : box30129_3_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram33_run box30129_3_gram33_left_eq box30129_3_gram33_right_eq box30129_3_gram34_checked box30129_3_gram35_checked

private def box30129_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram32_right.bind (run row30129Orientation.signs 32 0x7054706340624052764250b1645164507230b1206120b05460547063b0624062b05250424051504160544062504250b140515021b29421946054b062b0525042603240515021321042b8b294219450423120321042b8b294b1942194765442b864b572a5b4856485b2657594915465824251))).map Grid.toRows)
private def box30129_3_gram36_run0 : Option (Grid 12) := box30129_3_gram36_run0Rows.map Grid.ofRows
private theorem box30129_3_gram36_run0_eq : (box30129_3_gram32_right.bind (run row30129Orientation.signs 32 0x7054706340624052764250b1645164507230b1206120b05460547063b0624062b05250424051504160544062504250b140515021b29421946054b062b0525042603240515021321042b8b294219450423120321042b8b294b1942194765442b864b572a5b4856485b2657594915465824251)) = box30129_3_gram36_run0 := by decide +kernel

private def box30129_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram36_run0.bind (run row30129Orientation.signs 25 0x7054706340624052764250b1645164507230b1206120b05460547063b0624062b05250424051504160544062504250b14051))).map Grid.toRows)
private def box30129_3_gram36_run32 : Option (Grid 12) := box30129_3_gram36_run32Rows.map Grid.ofRows
private theorem box30129_3_gram36_run32_eq : (box30129_3_gram36_run0.bind (run row30129Orientation.signs 25 0x7054706340624052764250b1645164507230b1206120b05460547063b0624062b05250424051504160544062504250b14051)) = box30129_3_gram36_run32 := by decide +kernel

private theorem box30129_3_gram36_run : box30129_3_gram32_right.bind (run row30129Orientation.signs 57 0x7054706340624052764250b1645164507230b1206120b05460547063b0624062b05250424051504160544062504250b140515021b29421946054b062b0525042603240515021321042b8b294219450423120321042b8b294b1942194765442b864b572a5b4856485b2657594915465824251) = box30129_3_gram36_run32 :=
  run_from_eq row30129Orientation.signs 32 25 0x7054706340624052764250b1645164507230b1206120b05460547063b0624062b05250424051504160544062504250b140515021b29421946054b062b0525042603240515021321042b8b294219450423120321042b8b294b1942194765442b864b572a5b4856485b2657594915465824251 box30129_3_gram36_run0_eq (box30129_3_gram36_run32_eq)

def box30129_3_gram36 : Tree 12 := .close 57 0x7054706340624052764250b1645164507230b1206120b05460547063b0624062b05250424051504160544062504250b140515021b29421946054b062b0525042603240515021321042b8b294219450423120321042b8b294b1942194765442b864b572a5b4856485b2657594915465824251
private theorem box30129_3_gram36_checked : box30129_3_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram36_run (by decide +kernel)

def box30129_3_gram32 : Tree 12 := .split 17 0x86b5658286b5658286b52194658264b842b886b5ba85b285a285b185b26565828652 4 5 (90406185272195) box30129_3_gram33 box30129_3_gram36
private theorem box30129_3_gram32_checked : box30129_3_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram32_run box30129_3_gram32_left_eq box30129_3_gram32_right_eq box30129_3_gram33_checked box30129_3_gram36_checked

def box30129_3_gram30 : Tree 12 := .split 2 0xb2656582 5 8 (-109918985863968) box30129_3_gram31 box30129_3_gram32
private theorem box30129_3_gram30_checked : box30129_3_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram30_run box30129_3_gram30_left_eq box30129_3_gram30_right_eq box30129_3_gram31_checked box30129_3_gram32_checked

def box30129_3_gram16 : Tree 12 := .split 3 0xb194b4859154 2 8 (-166939691637969) box30129_3_gram17 box30129_3_gram30
private theorem box30129_3_gram16_checked : box30129_3_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram16_run box30129_3_gram16_left_eq box30129_3_gram16_right_eq box30129_3_gram17_checked box30129_3_gram30_checked

def box30129_3_gram4 : Tree 12 := .split 0 0x0 4 5 (67434296973385) box30129_3_gram5 box30129_3_gram16
private theorem box30129_3_gram4_checked : box30129_3_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram4_run box30129_3_gram4_left_eq box30129_3_gram4_right_eq box30129_3_gram5_checked box30129_3_gram16_checked

private def box30129_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram3_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_3_gram37_run0 : Option (Grid 12) := box30129_3_gram37_run0Rows.map Grid.ofRows
private theorem box30129_3_gram37_run0_eq : (box30129_3_gram3_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_3_gram37_run0 := by decide +kernel

private theorem box30129_3_gram37_run : box30129_3_gram3_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_3_gram37_run0 :=
  box30129_3_gram37_run0_eq

private def box30129_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram37_run0 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box30129_3_gram37_left : Option (Grid 12) := box30129_3_gram37_leftRows.map Grid.ofRows
private theorem box30129_3_gram37_left_eq : splitChild? row30129Orientation.signs box30129_3_gram37_run0 0 0 4 5 (67434296973385) false = box30129_3_gram37_left := by decide +kernel

private def box30129_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram37_run0 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box30129_3_gram37_right : Option (Grid 12) := box30129_3_gram37_rightRows.map Grid.ofRows
private theorem box30129_3_gram37_right_eq : splitChild? row30129Orientation.signs box30129_3_gram37_run0 0 0 4 5 (67434296973385) true = box30129_3_gram37_right := by decide +kernel

private def box30129_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram37_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754))).map Grid.toRows)
private def box30129_3_gram38_run0 : Option (Grid 12) := box30129_3_gram38_run0Rows.map Grid.ofRows
private theorem box30129_3_gram38_run0_eq : (box30129_3_gram37_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754)) = box30129_3_gram38_run0 := by decide +kernel

private theorem box30129_3_gram38_run : box30129_3_gram37_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754) = box30129_3_gram38_run0 :=
  box30129_3_gram38_run0_eq

def box30129_3_gram38 : Tree 12 := .close 9 0xb784b754875474b954b9b495b4857594b754
private theorem box30129_3_gram38_checked : box30129_3_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram38_run (by decide +kernel)

private theorem box30129_3_gram39_run : box30129_3_gram37_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram37_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram37_right

private def box30129_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram37_right 0 0 2 8 (-166939691637969) false).map Grid.toRows)
private def box30129_3_gram39_left : Option (Grid 12) := box30129_3_gram39_leftRows.map Grid.ofRows
private theorem box30129_3_gram39_left_eq : splitChild? row30129Orientation.signs box30129_3_gram37_right 0 0 2 8 (-166939691637969) false = box30129_3_gram39_left := by decide +kernel

private def box30129_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram37_right 0 0 2 8 (-166939691637969) true).map Grid.toRows)
private def box30129_3_gram39_right : Option (Grid 12) := box30129_3_gram39_rightRows.map Grid.ofRows
private theorem box30129_3_gram39_right_eq : splitChild? row30129Orientation.signs box30129_3_gram37_right 0 0 2 8 (-166939691637969) true = box30129_3_gram39_right := by decide +kernel

private def box30129_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram39_left.bind (run row30129Orientation.signs 4 0x856265b885628652))).map Grid.toRows)
private def box30129_3_gram40_run0 : Option (Grid 12) := box30129_3_gram40_run0Rows.map Grid.ofRows
private theorem box30129_3_gram40_run0_eq : (box30129_3_gram39_left.bind (run row30129Orientation.signs 4 0x856265b885628652)) = box30129_3_gram40_run0 := by decide +kernel

private theorem box30129_3_gram40_run : box30129_3_gram39_left.bind (run row30129Orientation.signs 4 0x856265b885628652) = box30129_3_gram40_run0 :=
  box30129_3_gram40_run0_eq

def box30129_3_gram40 : Tree 12 := .close 4 0x856265b885628652
private theorem box30129_3_gram40_checked : box30129_3_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram40_run (by decide +kernel)

private def box30129_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram39_right.bind (run row30129Orientation.signs 13 0x865265b886b565828562865286b56582856286b5658286b56582))).map Grid.toRows)
private def box30129_3_gram41_run0 : Option (Grid 12) := box30129_3_gram41_run0Rows.map Grid.ofRows
private theorem box30129_3_gram41_run0_eq : (box30129_3_gram39_right.bind (run row30129Orientation.signs 13 0x865265b886b565828562865286b56582856286b5658286b56582)) = box30129_3_gram41_run0 := by decide +kernel

private theorem box30129_3_gram41_run : box30129_3_gram39_right.bind (run row30129Orientation.signs 13 0x865265b886b565828562865286b56582856286b5658286b56582) = box30129_3_gram41_run0 :=
  box30129_3_gram41_run0_eq

def box30129_3_gram41 : Tree 12 := .close 13 0x865265b886b565828562865286b56582856286b5658286b56582
private theorem box30129_3_gram41_checked : box30129_3_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram41_run (by decide +kernel)

def box30129_3_gram39 : Tree 12 := .split 0 0x0 2 8 (-166939691637969) box30129_3_gram40 box30129_3_gram41
private theorem box30129_3_gram39_checked : box30129_3_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram39_run box30129_3_gram39_left_eq box30129_3_gram39_right_eq box30129_3_gram40_checked box30129_3_gram41_checked

def box30129_3_gram37 : Tree 12 := .split 1 0x8652 4 5 (67434296973385) box30129_3_gram38 box30129_3_gram39
private theorem box30129_3_gram37_checked : box30129_3_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram37_run box30129_3_gram37_left_eq box30129_3_gram37_right_eq box30129_3_gram38_checked box30129_3_gram39_checked

def box30129_3_gram3 : Tree 12 := .split 0 0x0 5 8 (-80397301665817) box30129_3_gram4 box30129_3_gram37
theorem box30129_3_gram3_checked : box30129_3_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram3_run box30129_3_gram3_left_eq box30129_3_gram3_right_eq box30129_3_gram4_checked box30129_3_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
