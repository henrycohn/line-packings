module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

/-! # Gram checks for row 30129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram4_left.bind (run row30129Orientation.signs 7 0xb495915454919154549142959154))).map Grid.toRows)
private def box30129_4_gram5_run0 : Option (Grid 12) := box30129_4_gram5_run0Rows.map Grid.ofRows
private theorem box30129_4_gram5_run0_eq : (box30129_4_gram4_left.bind (run row30129Orientation.signs 7 0xb495915454919154549142959154)) = box30129_4_gram5_run0 := by decide +kernel

private theorem box30129_4_gram5_run : box30129_4_gram4_left.bind (run row30129Orientation.signs 7 0xb495915454919154549142959154) = box30129_4_gram5_run0 :=
  box30129_4_gram5_run0_eq

private def box30129_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram5_run0 0 0 2 8 (-167661301163099) false).map Grid.toRows)
private def box30129_4_gram5_left : Option (Grid 12) := box30129_4_gram5_leftRows.map Grid.ofRows
private theorem box30129_4_gram5_left_eq : splitChild? row30129Orientation.signs box30129_4_gram5_run0 0 0 2 8 (-167661301163099) false = box30129_4_gram5_left := by decide +kernel

private def box30129_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram5_run0 0 0 2 8 (-167661301163099) true).map Grid.toRows)
private def box30129_4_gram5_right : Option (Grid 12) := box30129_4_gram5_rightRows.map Grid.ofRows
private theorem box30129_4_gram5_right_eq : splitChild? row30129Orientation.signs box30129_4_gram5_run0 0 0 2 8 (-167661301163099) true = box30129_4_gram5_right := by decide +kernel

private def box30129_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram5_left.bind (run row30129Orientation.signs 2 0x7594b754))).map Grid.toRows)
private def box30129_4_gram6_run0 : Option (Grid 12) := box30129_4_gram6_run0Rows.map Grid.ofRows
private theorem box30129_4_gram6_run0_eq : (box30129_4_gram5_left.bind (run row30129Orientation.signs 2 0x7594b754)) = box30129_4_gram6_run0 := by decide +kernel

private theorem box30129_4_gram6_run : box30129_4_gram5_left.bind (run row30129Orientation.signs 2 0x7594b754) = box30129_4_gram6_run0 :=
  box30129_4_gram6_run0_eq

private def box30129_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram6_run0 0 0 5 8 (-110410416425343) false).map Grid.toRows)
private def box30129_4_gram6_left : Option (Grid 12) := box30129_4_gram6_leftRows.map Grid.ofRows
private theorem box30129_4_gram6_left_eq : splitChild? row30129Orientation.signs box30129_4_gram6_run0 0 0 5 8 (-110410416425343) false = box30129_4_gram6_left := by decide +kernel

private def box30129_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram6_run0 0 0 5 8 (-110410416425343) true).map Grid.toRows)
private def box30129_4_gram6_right : Option (Grid 12) := box30129_4_gram6_rightRows.map Grid.ofRows
private theorem box30129_4_gram6_right_eq : splitChild? row30129Orientation.signs box30129_4_gram6_run0 0 0 5 8 (-110410416425343) true = box30129_4_gram6_right := by decide +kernel

private def box30129_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram6_left.bind (run row30129Orientation.signs 32 0x61baa6b864b8a2b842b8a6b586b5b265658286526152614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b185b265b1946582865285ba86b5b495ba8565828652b5a8))).map Grid.toRows)
private def box30129_4_gram7_run0 : Option (Grid 12) := box30129_4_gram7_run0Rows.map Grid.ofRows
private theorem box30129_4_gram7_run0_eq : (box30129_4_gram6_left.bind (run row30129Orientation.signs 32 0x61baa6b864b8a2b842b8a6b586b5b265658286526152614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b185b265b1946582865285ba86b5b495ba8565828652b5a8)) = box30129_4_gram7_run0 := by decide +kernel

private def box30129_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram7_run0.bind (run row30129Orientation.signs 3 0x61baa6b864b8))).map Grid.toRows)
private def box30129_4_gram7_run32 : Option (Grid 12) := box30129_4_gram7_run32Rows.map Grid.ofRows
private theorem box30129_4_gram7_run32_eq : (box30129_4_gram7_run0.bind (run row30129Orientation.signs 3 0x61baa6b864b8)) = box30129_4_gram7_run32 := by decide +kernel

private theorem box30129_4_gram7_run : box30129_4_gram6_left.bind (run row30129Orientation.signs 35 0x61baa6b864b8a2b842b8a6b586b5b265658286526152614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b185b265b1946582865285ba86b5b495ba8565828652b5a8) = box30129_4_gram7_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x61baa6b864b8a2b842b8a6b586b5b265658286526152614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b185b265b1946582865285ba86b5b495ba8565828652b5a8 box30129_4_gram7_run0_eq (box30129_4_gram7_run32_eq)

private def box30129_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram7_run32 0 0 2 8 (-186648181918138) false).map Grid.toRows)
private def box30129_4_gram7_left : Option (Grid 12) := box30129_4_gram7_leftRows.map Grid.ofRows
private theorem box30129_4_gram7_left_eq : splitChild? row30129Orientation.signs box30129_4_gram7_run32 0 0 2 8 (-186648181918138) false = box30129_4_gram7_left := by decide +kernel

private def box30129_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram7_run32 0 0 2 8 (-186648181918138) true).map Grid.toRows)
private def box30129_4_gram7_right : Option (Grid 12) := box30129_4_gram7_rightRows.map Grid.ofRows
private theorem box30129_4_gram7_right_eq : splitChild? row30129Orientation.signs box30129_4_gram7_run32 0 0 2 8 (-186648181918138) true = box30129_4_gram7_right := by decide +kernel

private def box30129_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652))).map Grid.toRows)
private def box30129_4_gram8_run0 : Option (Grid 12) := box30129_4_gram8_run0Rows.map Grid.ofRows
private theorem box30129_4_gram8_run0_eq : (box30129_4_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652)) = box30129_4_gram8_run0 := by decide +kernel

private theorem box30129_4_gram8_run : box30129_4_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652) = box30129_4_gram8_run0 :=
  box30129_4_gram8_run0_eq

def box30129_4_gram8 : Tree 12 := .close 5 0x615261baa6b865b88652
private theorem box30129_4_gram8_checked : box30129_4_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram8_run (by decide +kernel)

private def box30129_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram7_right.bind (run row30129Orientation.signs 32 0x10b5b0655064b0546054607350b26582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726476546582615280526451))).map Grid.toRows)
private def box30129_4_gram9_run0 : Option (Grid 12) := box30129_4_gram9_run0Rows.map Grid.ofRows
private theorem box30129_4_gram9_run0_eq : (box30129_4_gram7_right.bind (run row30129Orientation.signs 32 0x10b5b0655064b0546054607350b26582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726476546582615280526451)) = box30129_4_gram9_run0 := by decide +kernel

private def box30129_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram9_run0.bind (run row30129Orientation.signs 1 0x10b5))).map Grid.toRows)
private def box30129_4_gram9_run32 : Option (Grid 12) := box30129_4_gram9_run32Rows.map Grid.ofRows
private theorem box30129_4_gram9_run32_eq : (box30129_4_gram9_run0.bind (run row30129Orientation.signs 1 0x10b5)) = box30129_4_gram9_run32 := by decide +kernel

private theorem box30129_4_gram9_run : box30129_4_gram7_right.bind (run row30129Orientation.signs 33 0x10b5b0655064b0546054607350b26582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726476546582615280526451) = box30129_4_gram9_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x10b5b0655064b0546054607350b26582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726476546582615280526451 box30129_4_gram9_run0_eq (box30129_4_gram9_run32_eq)

def box30129_4_gram9 : Tree 12 := .close 33 0x10b5b0655064b0546054607350b26582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726476546582615280526451
private theorem box30129_4_gram9_checked : box30129_4_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram9_run (by decide +kernel)

def box30129_4_gram7 : Tree 12 := .split 35 0x61baa6b864b8a2b842b8a6b586b5b265658286526152614285ba21ba64b8a2b842b8b2a886b5a1b572a5ba85a285b185b265b1946582865285ba86b5b495ba8565828652b5a8 2 8 (-186648181918138) box30129_4_gram8 box30129_4_gram9
private theorem box30129_4_gram7_checked : box30129_4_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram7_run box30129_4_gram7_left_eq box30129_4_gram7_right_eq box30129_4_gram8_checked box30129_4_gram9_checked

private def box30129_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram6_right.bind (run row30129Orientation.signs 28 0xa6b8658264b8648786b576546582865264b886b56582865286b5a6856582a6b586b587a57594b1946582865274b986b5ba85b48565828652))).map Grid.toRows)
private def box30129_4_gram10_run0 : Option (Grid 12) := box30129_4_gram10_run0Rows.map Grid.ofRows
private theorem box30129_4_gram10_run0_eq : (box30129_4_gram6_right.bind (run row30129Orientation.signs 28 0xa6b8658264b8648786b576546582865264b886b56582865286b5a6856582a6b586b587a57594b1946582865274b986b5ba85b48565828652)) = box30129_4_gram10_run0 := by decide +kernel

private theorem box30129_4_gram10_run : box30129_4_gram6_right.bind (run row30129Orientation.signs 28 0xa6b8658264b8648786b576546582865264b886b56582865286b5a6856582a6b586b587a57594b1946582865274b986b5ba85b48565828652) = box30129_4_gram10_run0 :=
  box30129_4_gram10_run0_eq

private def box30129_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram10_run0 0 0 2 8 (-186648181918138) false).map Grid.toRows)
private def box30129_4_gram10_left : Option (Grid 12) := box30129_4_gram10_leftRows.map Grid.ofRows
private theorem box30129_4_gram10_left_eq : splitChild? row30129Orientation.signs box30129_4_gram10_run0 0 0 2 8 (-186648181918138) false = box30129_4_gram10_left := by decide +kernel

private def box30129_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram10_run0 0 0 2 8 (-186648181918138) true).map Grid.toRows)
private def box30129_4_gram10_right : Option (Grid 12) := box30129_4_gram10_rightRows.map Grid.ofRows
private theorem box30129_4_gram10_right_eq : splitChild? row30129Orientation.signs box30129_4_gram10_run0 0 0 2 8 (-186648181918138) true = box30129_4_gram10_right := by decide +kernel

private def box30129_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram10_left.bind (run row30129Orientation.signs 3 0x865265b88652))).map Grid.toRows)
private def box30129_4_gram11_run0 : Option (Grid 12) := box30129_4_gram11_run0Rows.map Grid.ofRows
private theorem box30129_4_gram11_run0_eq : (box30129_4_gram10_left.bind (run row30129Orientation.signs 3 0x865265b88652)) = box30129_4_gram11_run0 := by decide +kernel

private theorem box30129_4_gram11_run : box30129_4_gram10_left.bind (run row30129Orientation.signs 3 0x865265b88652) = box30129_4_gram11_run0 :=
  box30129_4_gram11_run0_eq

def box30129_4_gram11 : Tree 12 := .close 3 0x865265b88652
private theorem box30129_4_gram11_checked : box30129_4_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram11_run (by decide +kernel)

private def box30129_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram10_right.bind (run row30129Orientation.signs 32 0xb165b594b194b584b49265828562865261526542b491645161ba42b964b8b4a8b2a842a8a487b1a6ba86b28686b5a685a285b465a46587647654a6826582856286526152614221baa6b864b8a2b842a86487b28686b5a485a285a465765465828652))).map Grid.toRows)
private def box30129_4_gram12_run0 : Option (Grid 12) := box30129_4_gram12_run0Rows.map Grid.ofRows
private theorem box30129_4_gram12_run0_eq : (box30129_4_gram10_right.bind (run row30129Orientation.signs 32 0xb165b594b194b584b49265828562865261526542b491645161ba42b964b8b4a8b2a842a8a487b1a6ba86b28686b5a685a285b465a46587647654a6826582856286526152614221baa6b864b8a2b842a86487b28686b5a485a285a465765465828652)) = box30129_4_gram12_run0 := by decide +kernel

private def box30129_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram12_run0.bind (run row30129Orientation.signs 17 0xb165b594b194b584b49265828562865261526542b491645161ba42b964b8b4a8b2a8))).map Grid.toRows)
private def box30129_4_gram12_run32 : Option (Grid 12) := box30129_4_gram12_run32Rows.map Grid.ofRows
private theorem box30129_4_gram12_run32_eq : (box30129_4_gram12_run0.bind (run row30129Orientation.signs 17 0xb165b594b194b584b49265828562865261526542b491645161ba42b964b8b4a8b2a8)) = box30129_4_gram12_run32 := by decide +kernel

private theorem box30129_4_gram12_run : box30129_4_gram10_right.bind (run row30129Orientation.signs 49 0xb165b594b194b584b49265828562865261526542b491645161ba42b964b8b4a8b2a842a8a487b1a6ba86b28686b5a685a285b465a46587647654a6826582856286526152614221baa6b864b8a2b842a86487b28686b5a485a285a465765465828652) = box30129_4_gram12_run32 :=
  run_from_eq row30129Orientation.signs 32 17 0xb165b594b194b584b49265828562865261526542b491645161ba42b964b8b4a8b2a842a8a487b1a6ba86b28686b5a685a285b465a46587647654a6826582856286526152614221baa6b864b8a2b842a86487b28686b5a485a285a465765465828652 box30129_4_gram12_run0_eq (box30129_4_gram12_run32_eq)

def box30129_4_gram12 : Tree 12 := .close 49 0xb165b594b194b584b49265828562865261526542b491645161ba42b964b8b4a8b2a842a8a487b1a6ba86b28686b5a685a285b465a46587647654a6826582856286526152614221baa6b864b8a2b842a86487b28686b5a485a285a465765465828652
private theorem box30129_4_gram12_checked : box30129_4_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram12_run (by decide +kernel)

def box30129_4_gram10 : Tree 12 := .split 28 0xa6b8658264b8648786b576546582865264b886b56582865286b5a6856582a6b586b587a57594b1946582865274b986b5ba85b48565828652 2 8 (-186648181918138) box30129_4_gram11 box30129_4_gram12
private theorem box30129_4_gram10_checked : box30129_4_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram10_run box30129_4_gram10_left_eq box30129_4_gram10_right_eq box30129_4_gram11_checked box30129_4_gram12_checked

def box30129_4_gram6 : Tree 12 := .split 2 0x7594b754 5 8 (-110410416425343) box30129_4_gram7 box30129_4_gram10
private theorem box30129_4_gram6_checked : box30129_4_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram6_run box30129_4_gram6_left_eq box30129_4_gram6_right_eq box30129_4_gram7_checked box30129_4_gram10_checked

private def box30129_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram5_right.bind (run row30129Orientation.signs 17 0x31202154219442b8b4957594b754b254549142b872a5a285b2659854915465825491))).map Grid.toRows)
private def box30129_4_gram13_run0 : Option (Grid 12) := box30129_4_gram13_run0Rows.map Grid.ofRows
private theorem box30129_4_gram13_run0_eq : (box30129_4_gram5_right.bind (run row30129Orientation.signs 17 0x31202154219442b8b4957594b754b254549142b872a5a285b2659854915465825491)) = box30129_4_gram13_run0 := by decide +kernel

private theorem box30129_4_gram13_run : box30129_4_gram5_right.bind (run row30129Orientation.signs 17 0x31202154219442b8b4957594b754b254549142b872a5a285b2659854915465825491) = box30129_4_gram13_run0 :=
  box30129_4_gram13_run0_eq

private def box30129_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram13_run0 0 0 5 8 (-110410416425343) false).map Grid.toRows)
private def box30129_4_gram13_left : Option (Grid 12) := box30129_4_gram13_leftRows.map Grid.ofRows
private theorem box30129_4_gram13_left_eq : splitChild? row30129Orientation.signs box30129_4_gram13_run0 0 0 5 8 (-110410416425343) false = box30129_4_gram13_left := by decide +kernel

private def box30129_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram13_run0 0 0 5 8 (-110410416425343) true).map Grid.toRows)
private def box30129_4_gram13_right : Option (Grid 12) := box30129_4_gram13_rightRows.map Grid.ofRows
private theorem box30129_4_gram13_right_eq : splitChild? row30129Orientation.signs box30129_4_gram13_run0 0 0 5 8 (-110410416425343) true = box30129_4_gram13_right := by decide +kernel

private def box30129_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram13_left.bind (run row30129Orientation.signs 32 0x721070b97195b0657564b75472542154b054605460737063406260527642654250b1b09164519041502142b864b5b265b16572647254b06240626152654260326451321042b864b561b5b2657654b254215465823120321061ba42b8a6b586b5ba85b265b1942154658261526542614285ba42b886b564b5b495ba85b185b265b254658285ba64b8b5a886b5ba85))).map Grid.toRows)
private def box30129_4_gram14_run0 : Option (Grid 12) := box30129_4_gram14_run0Rows.map Grid.ofRows
private theorem box30129_4_gram14_run0_eq : (box30129_4_gram13_left.bind (run row30129Orientation.signs 32 0x721070b97195b0657564b75472542154b054605460737063406260527642654250b1b09164519041502142b864b5b265b16572647254b06240626152654260326451321042b864b561b5b2657654b254215465823120321061ba42b8a6b586b5ba85b265b1942154658261526542614285ba42b886b564b5b495ba85b185b265b254658285ba64b8b5a886b5ba85)) = box30129_4_gram14_run0 := by decide +kernel

private def box30129_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram14_run0.bind (run row30129Orientation.signs 32 0x721070b97195b0657564b75472542154b054605460737063406260527642654250b1b09164519041502142b864b5b265b16572647254b06240626152654260326451321042b864b561b5b2657654))).map Grid.toRows)
private def box30129_4_gram14_run32 : Option (Grid 12) := box30129_4_gram14_run32Rows.map Grid.ofRows
private theorem box30129_4_gram14_run32_eq : (box30129_4_gram14_run0.bind (run row30129Orientation.signs 32 0x721070b97195b0657564b75472542154b054605460737063406260527642654250b1b09164519041502142b864b5b265b16572647254b06240626152654260326451321042b864b561b5b2657654)) = box30129_4_gram14_run32 := by decide +kernel

private def box30129_4_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram14_run32.bind (run row30129Orientation.signs 7 0x721070b97195b0657564b7547254))).map Grid.toRows)
private def box30129_4_gram14_run64 : Option (Grid 12) := box30129_4_gram14_run64Rows.map Grid.ofRows
private theorem box30129_4_gram14_run64_eq : (box30129_4_gram14_run32.bind (run row30129Orientation.signs 7 0x721070b97195b0657564b7547254)) = box30129_4_gram14_run64 := by decide +kernel

private theorem box30129_4_gram14_run : box30129_4_gram13_left.bind (run row30129Orientation.signs 71 0x721070b97195b0657564b75472542154b054605460737063406260527642654250b1b09164519041502142b864b5b265b16572647254b06240626152654260326451321042b864b561b5b2657654b254215465823120321061ba42b8a6b586b5ba85b265b1942154658261526542614285ba42b886b564b5b495ba85b185b265b254658285ba64b8b5a886b5ba85) = box30129_4_gram14_run64 :=
  run_from_eq row30129Orientation.signs 32 39 0x721070b97195b0657564b75472542154b054605460737063406260527642654250b1b09164519041502142b864b5b265b16572647254b06240626152654260326451321042b864b561b5b2657654b254215465823120321061ba42b8a6b586b5ba85b265b1942154658261526542614285ba42b886b564b5b495ba85b185b265b254658285ba64b8b5a886b5ba85 box30129_4_gram14_run0_eq (run_from_eq row30129Orientation.signs 32 7 0x721070b97195b0657564b75472542154b054605460737063406260527642654250b1b09164519041502142b864b5b265b16572647254b06240626152654260326451321042b864b561b5b2657654 box30129_4_gram14_run32_eq (box30129_4_gram14_run64_eq))

def box30129_4_gram14 : Tree 12 := .close 71 0x721070b97195b0657564b75472542154b054605460737063406260527642654250b1b09164519041502142b864b5b265b16572647254b06240626152654260326451321042b864b561b5b2657654b254215465823120321061ba42b8a6b586b5ba85b265b1942154658261526542614285ba42b886b564b5b495ba85b185b265b254658285ba64b8b5a886b5ba85
private theorem box30129_4_gram14_checked : box30129_4_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram14_run (by decide +kernel)

private def box30129_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram13_right.bind (run row30129Orientation.signs 32 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b29421947654925460547063658250424071405150213120321042b886b564b5b265b294219476549254605470636582504260324071405150213120321042b886b564b5b265b294765421547063658260323120321042b886b564b5b265b294765465823120321042b886b564b57195b2657594b294b1942154658274b964b886b5ba85b485a285428565828652))).map Grid.toRows)
private def box30129_4_gram15_run0 : Option (Grid 12) := box30129_4_gram15_run0Rows.map Grid.ofRows
private theorem box30129_4_gram15_run0_eq : (box30129_4_gram13_right.bind (run row30129Orientation.signs 32 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b29421947654925460547063658250424071405150213120321042b886b564b5b265b294219476549254605470636582504260324071405150213120321042b886b564b5b265b294765421547063658260323120321042b886b564b5b265b294765465823120321042b886b564b57195b2657594b294b1942154658274b964b886b5ba85b485a285428565828652)) = box30129_4_gram15_run0 := by decide +kernel

private def box30129_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram15_run0.bind (run row30129Orientation.signs 32 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b29421947654925460547063658250424071405150213120321042b886b564b5b265b294219476549254605470636582504260324071405150213120321042b886b564b5b265b294765421547063))).map Grid.toRows)
private def box30129_4_gram15_run32 : Option (Grid 12) := box30129_4_gram15_run32Rows.map Grid.ofRows
private theorem box30129_4_gram15_run32_eq : (box30129_4_gram15_run0.bind (run row30129Orientation.signs 32 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b29421947654925460547063658250424071405150213120321042b886b564b5b265b294219476549254605470636582504260324071405150213120321042b886b564b5b265b294765421547063)) = box30129_4_gram15_run32 := by decide +kernel

private def box30129_4_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram15_run32.bind (run row30129Orientation.signs 32 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b294219476549254605470636582))).map Grid.toRows)
private def box30129_4_gram15_run64 : Option (Grid 12) := box30129_4_gram15_run64Rows.map Grid.ofRows
private theorem box30129_4_gram15_run64_eq : (box30129_4_gram15_run32.bind (run row30129Orientation.signs 32 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b294219476549254605470636582)) = box30129_4_gram15_run64 := by decide +kernel

private def box30129_4_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram15_run64.bind (run row30129Orientation.signs 32 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b2942194765492546054706365825042))).map Grid.toRows)
private def box30129_4_gram15_run96 : Option (Grid 12) := box30129_4_gram15_run96Rows.map Grid.ofRows
private theorem box30129_4_gram15_run96_eq : (box30129_4_gram15_run64.bind (run row30129Orientation.signs 32 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b2942194765492546054706365825042)) = box30129_4_gram15_run96 := by decide +kernel

private def box30129_4_gram15_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram15_run96.bind (run row30129Orientation.signs 25 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b052))).map Grid.toRows)
private def box30129_4_gram15_run128 : Option (Grid 12) := box30129_4_gram15_run128Rows.map Grid.ofRows
private theorem box30129_4_gram15_run128_eq : (box30129_4_gram15_run96.bind (run row30129Orientation.signs 25 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b052)) = box30129_4_gram15_run128 := by decide +kernel

private theorem box30129_4_gram15_run : box30129_4_gram13_right.bind (run row30129Orientation.signs 153 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b29421947654925460547063658250424071405150213120321042b886b564b5b265b294219476549254605470636582504260324071405150213120321042b886b564b5b265b294765421547063658260323120321042b886b564b5b265b294765465823120321042b886b564b57195b2657594b294b1942154658274b964b886b5ba85b485a285428565828652) = box30129_4_gram15_run128 :=
  run_from_eq row30129Orientation.signs 32 121 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b29421947654925460547063658250424071405150213120321042b886b564b5b265b294219476549254605470636582504260324071405150213120321042b886b564b5b265b294765421547063658260323120321042b886b564b5b265b294765465823120321042b886b564b57195b2657594b294b1942154658274b964b886b5ba85b485a285428565828652 box30129_4_gram15_run0_eq (run_from_eq row30129Orientation.signs 32 89 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b29421947654925460547063658250424071405150213120321042b886b564b5b265b294219476549254605470636582504260324071405150213120321042b886b564b5b265b294765421547063 box30129_4_gram15_run32_eq (run_from_eq row30129Orientation.signs 32 57 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b294219476549254605470636582 box30129_4_gram15_run64_eq (run_from_eq row30129Orientation.signs 32 25 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b2942194765492546054706365825042 box30129_4_gram15_run96_eq (box30129_4_gram15_run128_eq))))

private def box30129_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram15_run128 0 0 2 8 (-148674420408060) false).map Grid.toRows)
private def box30129_4_gram15_left : Option (Grid 12) := box30129_4_gram15_leftRows.map Grid.ofRows
private theorem box30129_4_gram15_left_eq : splitChild? row30129Orientation.signs box30129_4_gram15_run128 0 0 2 8 (-148674420408060) false = box30129_4_gram15_left := by decide +kernel

private def box30129_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram15_run128 0 0 2 8 (-148674420408060) true).map Grid.toRows)
private def box30129_4_gram15_right : Option (Grid 12) := box30129_4_gram15_rightRows.map Grid.ofRows
private theorem box30129_4_gram15_right_eq : splitChild? row30129Orientation.signs box30129_4_gram15_run128 0 0 2 8 (-148674420408060) true = box30129_4_gram15_right := by decide +kernel

private def box30129_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram15_left.bind (run row30129Orientation.signs 30 0x60737642604260a1a0714071645171206120721061baa6b864b842b886b5a6856485b29460547063a682658240728652a05250b14071712061207210))).map Grid.toRows)
private def box30129_4_gram16_run0 : Option (Grid 12) := box30129_4_gram16_run0Rows.map Grid.ofRows
private theorem box30129_4_gram16_run0_eq : (box30129_4_gram15_left.bind (run row30129Orientation.signs 30 0x60737642604260a1a0714071645171206120721061baa6b864b842b886b5a6856485b29460547063a682658240728652a05250b14071712061207210)) = box30129_4_gram16_run0 := by decide +kernel

private theorem box30129_4_gram16_run : box30129_4_gram15_left.bind (run row30129Orientation.signs 30 0x60737642604260a1a0714071645171206120721061baa6b864b842b886b5a6856485b29460547063a682658240728652a05250b14071712061207210) = box30129_4_gram16_run0 :=
  box30129_4_gram16_run0_eq

def box30129_4_gram16 : Tree 12 := .close 30 0x60737642604260a1a0714071645171206120721061baa6b864b842b886b5a6856485b29460547063a682658240728652a05250b14071712061207210
private theorem box30129_4_gram16_checked : box30129_4_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram16_run (by decide +kernel)

private def box30129_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram15_right.bind (run row30129Orientation.signs 14 0x6073764270424071721042b864b56495605470636492968265829842))).map Grid.toRows)
private def box30129_4_gram17_run0 : Option (Grid 12) := box30129_4_gram17_run0Rows.map Grid.ofRows
private theorem box30129_4_gram17_run0_eq : (box30129_4_gram15_right.bind (run row30129Orientation.signs 14 0x6073764270424071721042b864b56495605470636492968265829842)) = box30129_4_gram17_run0 := by decide +kernel

private theorem box30129_4_gram17_run : box30129_4_gram15_right.bind (run row30129Orientation.signs 14 0x6073764270424071721042b864b56495605470636492968265829842) = box30129_4_gram17_run0 :=
  box30129_4_gram17_run0_eq

def box30129_4_gram17 : Tree 12 := .close 14 0x6073764270424071721042b864b56495605470636492968265829842
private theorem box30129_4_gram17_checked : box30129_4_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram17_run (by decide +kernel)

def box30129_4_gram15 : Tree 12 := .split 153 0x76546054706365824072b062b052504250b1407171207210605470634072b0627120721042b886b564b5605470634072b05250424071502172307120b2654065b2942194765492547254605470636582407150217230321042b886b564b5b2654065b29421947654925460547063658250424071405150213120321042b886b564b5b265b2942194765492546054706365824071405150213120321042b886b564b5b265b29421947654925460547063658250424071405150213120321042b886b564b5b265b294219476549254605470636582504260324071405150213120321042b886b564b5b265b294765421547063658260323120321042b886b564b5b265b294765465823120321042b886b564b57195b2657594b294b1942154658274b964b886b5ba85b485a285428565828652 2 8 (-148674420408060) box30129_4_gram16 box30129_4_gram17
private theorem box30129_4_gram15_checked : box30129_4_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram15_run box30129_4_gram15_left_eq box30129_4_gram15_right_eq box30129_4_gram16_checked box30129_4_gram17_checked

def box30129_4_gram13 : Tree 12 := .split 17 0x31202154219442b8b4957594b754b254549142b872a5a285b2659854915465825491 5 8 (-110410416425343) box30129_4_gram14 box30129_4_gram15
private theorem box30129_4_gram13_checked : box30129_4_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram13_run box30129_4_gram13_left_eq box30129_4_gram13_right_eq box30129_4_gram14_checked box30129_4_gram15_checked

def box30129_4_gram5 : Tree 12 := .split 7 0xb495915454919154549142959154 2 8 (-167661301163099) box30129_4_gram6 box30129_4_gram13
theorem box30129_4_gram5_checked : box30129_4_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram5_run box30129_4_gram5_left_eq box30129_4_gram5_right_eq box30129_4_gram6_checked box30129_4_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
