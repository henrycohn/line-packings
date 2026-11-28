module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

/-! # Gram checks for row 30129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram74_left.bind (run row30129Orientation.signs 9 0x85ba42b8b2a5ba85a28585ba86b5ba85b485))).map Grid.toRows)
private def box30129_12_gram75_run0 : Option (Grid 12) := box30129_12_gram75_run0Rows.map Grid.ofRows
private theorem box30129_12_gram75_run0_eq : (box30129_12_gram74_left.bind (run row30129Orientation.signs 9 0x85ba42b8b2a5ba85a28585ba86b5ba85b485)) = box30129_12_gram75_run0 := by decide +kernel

private theorem box30129_12_gram75_run : box30129_12_gram74_left.bind (run row30129Orientation.signs 9 0x85ba42b8b2a5ba85a28585ba86b5ba85b485) = box30129_12_gram75_run0 :=
  box30129_12_gram75_run0_eq

private def box30129_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram75_run0 0 0 4 5 (73909542334549) false).map Grid.toRows)
private def box30129_12_gram75_left : Option (Grid 12) := box30129_12_gram75_leftRows.map Grid.ofRows
private theorem box30129_12_gram75_left_eq : splitChild? row30129Orientation.signs box30129_12_gram75_run0 0 0 4 5 (73909542334549) false = box30129_12_gram75_left := by decide +kernel

private def box30129_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram75_run0 0 0 4 5 (73909542334549) true).map Grid.toRows)
private def box30129_12_gram75_right : Option (Grid 12) := box30129_12_gram75_rightRows.map Grid.ofRows
private theorem box30129_12_gram75_right_eq : splitChild? row30129Orientation.signs box30129_12_gram75_run0 0 0 4 5 (73909542334549) true = box30129_12_gram75_right := by decide +kernel

private def box30129_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram75_left.bind (run row30129Orientation.signs 10 0xb485219454919154549142b872a5b49542959154))).map Grid.toRows)
private def box30129_12_gram76_run0 : Option (Grid 12) := box30129_12_gram76_run0Rows.map Grid.ofRows
private theorem box30129_12_gram76_run0_eq : (box30129_12_gram75_left.bind (run row30129Orientation.signs 10 0xb485219454919154549142b872a5b49542959154)) = box30129_12_gram76_run0 := by decide +kernel

private theorem box30129_12_gram76_run : box30129_12_gram75_left.bind (run row30129Orientation.signs 10 0xb485219454919154549142b872a5b49542959154) = box30129_12_gram76_run0 :=
  box30129_12_gram76_run0_eq

private def box30129_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram76_run0 0 0 2 8 (-103899361910065) false).map Grid.toRows)
private def box30129_12_gram76_left : Option (Grid 12) := box30129_12_gram76_leftRows.map Grid.ofRows
private theorem box30129_12_gram76_left_eq : splitChild? row30129Orientation.signs box30129_12_gram76_run0 0 0 2 8 (-103899361910065) false = box30129_12_gram76_left := by decide +kernel

private def box30129_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram76_run0 0 0 2 8 (-103899361910065) true).map Grid.toRows)
private def box30129_12_gram76_right : Option (Grid 12) := box30129_12_gram76_rightRows.map Grid.ofRows
private theorem box30129_12_gram76_right_eq : splitChild? row30129Orientation.signs box30129_12_gram76_run0 0 0 2 8 (-103899361910065) true = box30129_12_gram76_right := by decide +kernel

private def box30129_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram76_left.bind (run row30129Orientation.signs 16 0x5491612091542154549191545491b294b194915454919154549142b875949154))).map Grid.toRows)
private def box30129_12_gram77_run0 : Option (Grid 12) := box30129_12_gram77_run0Rows.map Grid.ofRows
private theorem box30129_12_gram77_run0_eq : (box30129_12_gram76_left.bind (run row30129Orientation.signs 16 0x5491612091542154549191545491b294b194915454919154549142b875949154)) = box30129_12_gram77_run0 := by decide +kernel

private theorem box30129_12_gram77_run : box30129_12_gram76_left.bind (run row30129Orientation.signs 16 0x5491612091542154549191545491b294b194915454919154549142b875949154) = box30129_12_gram77_run0 :=
  box30129_12_gram77_run0_eq

private def box30129_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram77_run0 0 0 5 8 (-112005209142664) false).map Grid.toRows)
private def box30129_12_gram77_left : Option (Grid 12) := box30129_12_gram77_leftRows.map Grid.ofRows
private theorem box30129_12_gram77_left_eq : splitChild? row30129Orientation.signs box30129_12_gram77_run0 0 0 5 8 (-112005209142664) false = box30129_12_gram77_left := by decide +kernel

private def box30129_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram77_run0 0 0 5 8 (-112005209142664) true).map Grid.toRows)
private def box30129_12_gram77_right : Option (Grid 12) := box30129_12_gram77_rightRows.map Grid.ofRows
private theorem box30129_12_gram77_right_eq : splitChild? row30129Orientation.signs box30129_12_gram77_run0 0 0 5 8 (-112005209142664) true = box30129_12_gram77_right := by decide +kernel

private def box30129_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram77_left.bind (run row30129Orientation.signs 32 0x60737642604260a1a071407164517041a021719575947063a0624062615260524052a642764265426451502174b942b8a6b564b582b5a1b561b5b7a5ba85b194b284b75472542154a4526152654264b842b861b8b5a886b581b5b2a5b485a285b185))).map Grid.toRows)
private def box30129_12_gram78_run0 : Option (Grid 12) := box30129_12_gram78_run0Rows.map Grid.ofRows
private theorem box30129_12_gram78_run0_eq : (box30129_12_gram77_left.bind (run row30129Orientation.signs 32 0x60737642604260a1a071407164517041a021719575947063a0624062615260524052a642764265426451502174b942b8a6b564b582b5a1b561b5b7a5ba85b194b284b75472542154a4526152654264b842b861b8b5a886b581b5b2a5b485a285b185)) = box30129_12_gram78_run0 := by decide +kernel

private def box30129_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram78_run0.bind (run row30129Orientation.signs 17 0x60737642604260a1a071407164517041a021719575947063a0624062615260524052))).map Grid.toRows)
private def box30129_12_gram78_run32 : Option (Grid 12) := box30129_12_gram78_run32Rows.map Grid.ofRows
private theorem box30129_12_gram78_run32_eq : (box30129_12_gram78_run0.bind (run row30129Orientation.signs 17 0x60737642604260a1a071407164517041a021719575947063a0624062615260524052)) = box30129_12_gram78_run32 := by decide +kernel

private theorem box30129_12_gram78_run : box30129_12_gram77_left.bind (run row30129Orientation.signs 49 0x60737642604260a1a071407164517041a021719575947063a0624062615260524052a642764265426451502174b942b8a6b564b582b5a1b561b5b7a5ba85b194b284b75472542154a4526152654264b842b861b8b5a886b581b5b2a5b485a285b185) = box30129_12_gram78_run32 :=
  run_from_eq row30129Orientation.signs 32 17 0x60737642604260a1a071407164517041a021719575947063a0624062615260524052a642764265426451502174b942b8a6b564b582b5a1b561b5b7a5ba85b194b284b75472542154a4526152654264b842b861b8b5a886b581b5b2a5b485a285b185 box30129_12_gram78_run0_eq (box30129_12_gram78_run32_eq)

def box30129_12_gram78 : Tree 12 := .close 49 0x60737642604260a1a071407164517041a021719575947063a0624062615260524052a642764265426451502174b942b8a6b564b582b5a1b561b5b7a5ba85b194b284b75472542154a4526152654264b842b861b8b5a886b581b5b2a5b485a285b185
private theorem box30129_12_gram78_checked : box30129_12_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram78_run (by decide +kernel)

private def box30129_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram77_right.bind (run row30129Orientation.signs 4 0x5284854242858254))).map Grid.toRows)
private def box30129_12_gram79_run0 : Option (Grid 12) := box30129_12_gram79_run0Rows.map Grid.ofRows
private theorem box30129_12_gram79_run0_eq : (box30129_12_gram77_right.bind (run row30129Orientation.signs 4 0x5284854242858254)) = box30129_12_gram79_run0 := by decide +kernel

private theorem box30129_12_gram79_run : box30129_12_gram77_right.bind (run row30129Orientation.signs 4 0x5284854242858254) = box30129_12_gram79_run0 :=
  box30129_12_gram79_run0_eq

def box30129_12_gram79 : Tree 12 := .close 4 0x5284854242858254
private theorem box30129_12_gram79_checked : box30129_12_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram79_run (by decide +kernel)

def box30129_12_gram77 : Tree 12 := .split 16 0x5491612091542154549191545491b294b194915454919154549142b875949154 5 8 (-112005209142664) box30129_12_gram78 box30129_12_gram79
private theorem box30129_12_gram77_checked : box30129_12_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram77_run box30129_12_gram77_left_eq box30129_12_gram77_right_eq box30129_12_gram78_checked box30129_12_gram79_checked

private def box30129_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram76_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254))).map Grid.toRows)
private def box30129_12_gram80_run0 : Option (Grid 12) := box30129_12_gram80_run0Rows.map Grid.ofRows
private theorem box30129_12_gram80_run0_eq : (box30129_12_gram76_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254)) = box30129_12_gram80_run0 := by decide +kernel

private theorem box30129_12_gram80_run : box30129_12_gram76_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254) = box30129_12_gram80_run0 :=
  box30129_12_gram80_run0_eq

def box30129_12_gram80 : Tree 12 := .close 9 0xa482a45242b8a2b582b5b2a5a285b284b254
private theorem box30129_12_gram80_checked : box30129_12_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram80_run (by decide +kernel)

def box30129_12_gram76 : Tree 12 := .split 10 0xb485219454919154549142b872a5b49542959154 2 8 (-103899361910065) box30129_12_gram77 box30129_12_gram80
private theorem box30129_12_gram76_checked : box30129_12_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram76_run box30129_12_gram76_left_eq box30129_12_gram76_right_eq box30129_12_gram77_checked box30129_12_gram80_checked

private def box30129_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram75_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219498549154))).map Grid.toRows)
private def box30129_12_gram81_run0 : Option (Grid 12) := box30129_12_gram81_run0Rows.map Grid.ofRows
private theorem box30129_12_gram81_run0_eq : (box30129_12_gram75_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219498549154)) = box30129_12_gram81_run0 := by decide +kernel

private theorem box30129_12_gram81_run : box30129_12_gram75_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219498549154) = box30129_12_gram81_run0 :=
  box30129_12_gram81_run0_eq

private def box30129_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram81_run0 0 0 2 8 (-103899361910065) false).map Grid.toRows)
private def box30129_12_gram81_left : Option (Grid 12) := box30129_12_gram81_leftRows.map Grid.ofRows
private theorem box30129_12_gram81_left_eq : splitChild? row30129Orientation.signs box30129_12_gram81_run0 0 0 2 8 (-103899361910065) false = box30129_12_gram81_left := by decide +kernel

private def box30129_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram81_run0 0 0 2 8 (-103899361910065) true).map Grid.toRows)
private def box30129_12_gram81_right : Option (Grid 12) := box30129_12_gram81_rightRows.map Grid.ofRows
private theorem box30129_12_gram81_right_eq : splitChild? row30129Orientation.signs box30129_12_gram81_run0 0 0 2 8 (-103899361910065) true = box30129_12_gram81_right := by decide +kernel

private def box30129_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram81_left.bind (run row30129Orientation.signs 3 0x3120219442b8))).map Grid.toRows)
private def box30129_12_gram82_run0 : Option (Grid 12) := box30129_12_gram82_run0Rows.map Grid.ofRows
private theorem box30129_12_gram82_run0_eq : (box30129_12_gram81_left.bind (run row30129Orientation.signs 3 0x3120219442b8)) = box30129_12_gram82_run0 := by decide +kernel

private theorem box30129_12_gram82_run : box30129_12_gram81_left.bind (run row30129Orientation.signs 3 0x3120219442b8) = box30129_12_gram82_run0 :=
  box30129_12_gram82_run0_eq

private def box30129_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram82_run0 0 0 5 8 (-112005209142664) false).map Grid.toRows)
private def box30129_12_gram82_left : Option (Grid 12) := box30129_12_gram82_leftRows.map Grid.ofRows
private theorem box30129_12_gram82_left_eq : splitChild? row30129Orientation.signs box30129_12_gram82_run0 0 0 5 8 (-112005209142664) false = box30129_12_gram82_left := by decide +kernel

private def box30129_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram82_run0 0 0 5 8 (-112005209142664) true).map Grid.toRows)
private def box30129_12_gram82_right : Option (Grid 12) := box30129_12_gram82_rightRows.map Grid.ofRows
private theorem box30129_12_gram82_right_eq : splitChild? row30129Orientation.signs box30129_12_gram82_run0 0 0 5 8 (-112005209142664) true = box30129_12_gram82_right := by decide +kernel

private def box30129_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram82_left.bind (run row30129Orientation.signs 32 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8a4b564b5a1b561b5b2a572a57195ba85a2857063b06261527642654260326451321085ba54b842b864b5a2b5b2a572a5ba85a285728565b261526542b25142513120321085ba54b842b861b87598a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465426142425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_12_gram83_run0 : Option (Grid 12) := box30129_12_gram83_run0Rows.map Grid.ofRows
private theorem box30129_12_gram83_run0_eq : (box30129_12_gram82_left.bind (run row30129Orientation.signs 32 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8a4b564b5a1b561b5b2a572a57195ba85a2857063b06261527642654260326451321085ba54b842b864b5a2b5b2a572a5ba85a285728565b261526542b25142513120321085ba54b842b861b87598a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465426142425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185)) = box30129_12_gram83_run0 := by decide +kernel

private def box30129_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram83_run0.bind (run row30129Orientation.signs 32 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8a4b564b5a1b561b5b2a572a57195ba85a2857063b06261527642654260326451321085ba54b842b864b5a2b5b2a572a5ba85a285728565b261526542b2514251))).map Grid.toRows)
private def box30129_12_gram83_run32 : Option (Grid 12) := box30129_12_gram83_run32Rows.map Grid.ofRows
private theorem box30129_12_gram83_run32_eq : (box30129_12_gram83_run0.bind (run row30129Orientation.signs 32 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8a4b564b5a1b561b5b2a572a57195ba85a2857063b06261527642654260326451321085ba54b842b864b5a2b5b2a572a5ba85a285728565b261526542b2514251)) = box30129_12_gram83_run32 := by decide +kernel

private def box30129_12_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram83_run32.bind (run row30129Orientation.signs 24 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8))).map Grid.toRows)
private def box30129_12_gram83_run64 : Option (Grid 12) := box30129_12_gram83_run64Rows.map Grid.ofRows
private theorem box30129_12_gram83_run64_eq : (box30129_12_gram83_run32.bind (run row30129Orientation.signs 24 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8)) = box30129_12_gram83_run64 := by decide +kernel

private theorem box30129_12_gram83_run : box30129_12_gram82_left.bind (run row30129Orientation.signs 88 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8a4b564b5a1b561b5b2a572a57195ba85a2857063b06261527642654260326451321085ba54b842b864b5a2b5b2a572a5ba85a285728565b261526542b25142513120321085ba54b842b861b87598a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465426142425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185) = box30129_12_gram83_run64 :=
  run_from_eq row30129Orientation.signs 32 56 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8a4b564b5a1b561b5b2a572a57195ba85a2857063b06261527642654260326451321085ba54b842b864b5a2b5b2a572a5ba85a285728565b261526542b25142513120321085ba54b842b861b87598a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465426142425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185 box30129_12_gram83_run0_eq (run_from_eq row30129Orientation.signs 32 24 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8a4b564b5a1b561b5b2a572a57195ba85a2857063b06261527642654260326451321085ba54b842b864b5a2b5b2a572a5ba85a285728565b261526542b2514251 box30129_12_gram83_run32_eq (box30129_12_gram83_run64_eq))

def box30129_12_gram83 : Tree 12 := .close 88 0x607360b2b0627642b0a160a1a07170417120721070634062b0526052a6427642654250b1645142515021723054b842b8a4b564b5a1b561b5b2a572a57195ba85a2857063b06261527642654260326451321085ba54b842b864b5a2b5b2a572a5ba85a285728565b261526542b25142513120321085ba54b842b861b87598a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465426142425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185
private theorem box30129_12_gram83_checked : box30129_12_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram83_run (by decide +kernel)

private def box30129_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram82_right.bind (run row30129Orientation.signs 6 0x3120219442b8b2a5a285b185))).map Grid.toRows)
private def box30129_12_gram84_run0 : Option (Grid 12) := box30129_12_gram84_run0Rows.map Grid.ofRows
private theorem box30129_12_gram84_run0_eq : (box30129_12_gram82_right.bind (run row30129Orientation.signs 6 0x3120219442b8b2a5a285b185)) = box30129_12_gram84_run0 := by decide +kernel

private theorem box30129_12_gram84_run : box30129_12_gram82_right.bind (run row30129Orientation.signs 6 0x3120219442b8b2a5a285b185) = box30129_12_gram84_run0 :=
  box30129_12_gram84_run0_eq

private def box30129_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram84_run0 0 0 4 5 (95538004748940) false).map Grid.toRows)
private def box30129_12_gram84_left : Option (Grid 12) := box30129_12_gram84_leftRows.map Grid.ofRows
private theorem box30129_12_gram84_left_eq : splitChild? row30129Orientation.signs box30129_12_gram84_run0 0 0 4 5 (95538004748940) false = box30129_12_gram84_left := by decide +kernel

private def box30129_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram84_run0 0 0 4 5 (95538004748940) true).map Grid.toRows)
private def box30129_12_gram84_right : Option (Grid 12) := box30129_12_gram84_rightRows.map Grid.ofRows
private theorem box30129_12_gram84_right_eq : splitChild? row30129Orientation.signs box30129_12_gram84_run0 0 0 4 5 (95538004748940) true = box30129_12_gram84_right := by decide +kernel

private def box30129_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram84_left.bind (run row30129Orientation.signs 3 0x7594b2944251))).map Grid.toRows)
private def box30129_12_gram85_run0 : Option (Grid 12) := box30129_12_gram85_run0Rows.map Grid.ofRows
private theorem box30129_12_gram85_run0_eq : (box30129_12_gram84_left.bind (run row30129Orientation.signs 3 0x7594b2944251)) = box30129_12_gram85_run0 := by decide +kernel

private theorem box30129_12_gram85_run : box30129_12_gram84_left.bind (run row30129Orientation.signs 3 0x7594b2944251) = box30129_12_gram85_run0 :=
  box30129_12_gram85_run0_eq

private def box30129_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram85_run0 0 0 2 8 (-121347893246494) false).map Grid.toRows)
private def box30129_12_gram85_left : Option (Grid 12) := box30129_12_gram85_leftRows.map Grid.ofRows
private theorem box30129_12_gram85_left_eq : splitChild? row30129Orientation.signs box30129_12_gram85_run0 0 0 2 8 (-121347893246494) false = box30129_12_gram85_left := by decide +kernel

private def box30129_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram85_run0 0 0 2 8 (-121347893246494) true).map Grid.toRows)
private def box30129_12_gram85_right : Option (Grid 12) := box30129_12_gram85_rightRows.map Grid.ofRows
private theorem box30129_12_gram85_right_eq : splitChild? row30129Orientation.signs box30129_12_gram85_run0 0 0 2 8 (-121347893246494) true = box30129_12_gram85_right := by decide +kernel

private def box30129_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram85_left.bind (run row30129Orientation.signs 32 0x607376426042407170417120721042b864b57195b265756470636582b562406260524052764250b164517230321061ba42b8a6b564b5b265b194b2847254706386b2ba826582b482b562b0626152b052605250213120321042b8b265b2847654215486b265823120321064b842b8b26586b2b562b284b482b498b294984242b872a5a285b2656582))).map Grid.toRows)
private def box30129_12_gram86_run0 : Option (Grid 12) := box30129_12_gram86_run0Rows.map Grid.ofRows
private theorem box30129_12_gram86_run0_eq : (box30129_12_gram85_left.bind (run row30129Orientation.signs 32 0x607376426042407170417120721042b864b57195b265756470636582b562406260524052764250b164517230321061ba42b8a6b564b5b265b194b2847254706386b2ba826582b482b562b0626152b052605250213120321042b8b265b2847654215486b265823120321064b842b8b26586b2b562b284b482b498b294984242b872a5a285b2656582)) = box30129_12_gram86_run0 := by decide +kernel

private def box30129_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram86_run0.bind (run row30129Orientation.signs 32 0x607376426042407170417120721042b864b57195b265756470636582b562406260524052764250b164517230321061ba42b8a6b564b5b265b194b2847254706386b2ba826582b482))).map Grid.toRows)
private def box30129_12_gram86_run32 : Option (Grid 12) := box30129_12_gram86_run32Rows.map Grid.ofRows
private theorem box30129_12_gram86_run32_eq : (box30129_12_gram86_run0.bind (run row30129Orientation.signs 32 0x607376426042407170417120721042b864b57195b265756470636582b562406260524052764250b164517230321061ba42b8a6b564b5b265b194b2847254706386b2ba826582b482)) = box30129_12_gram86_run32 := by decide +kernel

private def box30129_12_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram86_run32.bind (run row30129Orientation.signs 4 0x6073764260424071))).map Grid.toRows)
private def box30129_12_gram86_run64 : Option (Grid 12) := box30129_12_gram86_run64Rows.map Grid.ofRows
private theorem box30129_12_gram86_run64_eq : (box30129_12_gram86_run32.bind (run row30129Orientation.signs 4 0x6073764260424071)) = box30129_12_gram86_run64 := by decide +kernel

private theorem box30129_12_gram86_run : box30129_12_gram85_left.bind (run row30129Orientation.signs 68 0x607376426042407170417120721042b864b57195b265756470636582b562406260524052764250b164517230321061ba42b8a6b564b5b265b194b2847254706386b2ba826582b482b562b0626152b052605250213120321042b8b265b2847654215486b265823120321064b842b8b26586b2b562b284b482b498b294984242b872a5a285b2656582) = box30129_12_gram86_run64 :=
  run_from_eq row30129Orientation.signs 32 36 0x607376426042407170417120721042b864b57195b265756470636582b562406260524052764250b164517230321061ba42b8a6b564b5b265b194b2847254706386b2ba826582b482b562b0626152b052605250213120321042b8b265b2847654215486b265823120321064b842b8b26586b2b562b284b482b498b294984242b872a5a285b2656582 box30129_12_gram86_run0_eq (run_from_eq row30129Orientation.signs 32 4 0x607376426042407170417120721042b864b57195b265756470636582b562406260524052764250b164517230321061ba42b8a6b564b5b265b194b2847254706386b2ba826582b482 box30129_12_gram86_run32_eq (box30129_12_gram86_run64_eq))

def box30129_12_gram86 : Tree 12 := .close 68 0x607376426042407170417120721042b864b57195b265756470636582b562406260524052764250b164517230321061ba42b8a6b564b5b265b194b2847254706386b2ba826582b482b562b0626152b052605250213120321042b8b265b2847654215486b265823120321064b842b8b26586b2b562b284b482b498b294984242b872a5a285b2656582
private theorem box30129_12_gram86_checked : box30129_12_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram86_run (by decide +kernel)

private def box30129_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram85_right.bind (run row30129Orientation.signs 10 0xb84242b8b2656582b482b562b28486b242b8b284))).map Grid.toRows)
private def box30129_12_gram87_run0 : Option (Grid 12) := box30129_12_gram87_run0Rows.map Grid.ofRows
private theorem box30129_12_gram87_run0_eq : (box30129_12_gram85_right.bind (run row30129Orientation.signs 10 0xb84242b8b2656582b482b562b28486b242b8b284)) = box30129_12_gram87_run0 := by decide +kernel

private theorem box30129_12_gram87_run : box30129_12_gram85_right.bind (run row30129Orientation.signs 10 0xb84242b8b2656582b482b562b28486b242b8b284) = box30129_12_gram87_run0 :=
  box30129_12_gram87_run0_eq

def box30129_12_gram87 : Tree 12 := .close 10 0xb84242b8b2656582b482b562b28486b242b8b284
private theorem box30129_12_gram87_checked : box30129_12_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram87_run (by decide +kernel)

def box30129_12_gram85 : Tree 12 := .split 3 0x7594b2944251 2 8 (-121347893246494) box30129_12_gram86 box30129_12_gram87
private theorem box30129_12_gram85_checked : box30129_12_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram85_run box30129_12_gram85_left_eq box30129_12_gram85_right_eq box30129_12_gram86_checked box30129_12_gram87_checked

private def box30129_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram84_right.bind (run row30129Orientation.signs 32 0x654265b1b5616451612042b864b561b5b265b16561546542604264516450612042b864b560b5b2652194b0546582b06240624052504250b142b864b560b5b265b05486b26582b06240626052405250b1b265b284b05486b26582b062b052605250b142b864b5b26586b26582b062b052603240515021321064b82194b28486b242b8b265658286b2b194b28431203210b485b2942194915450424251))).map Grid.toRows)
private def box30129_12_gram88_run0 : Option (Grid 12) := box30129_12_gram88_run0Rows.map Grid.ofRows
private theorem box30129_12_gram88_run0_eq : (box30129_12_gram84_right.bind (run row30129Orientation.signs 32 0x654265b1b5616451612042b864b561b5b265b16561546542604264516450612042b864b560b5b2652194b0546582b06240624052504250b142b864b560b5b265b05486b26582b06240626052405250b1b265b284b05486b26582b062b052605250b142b864b5b26586b26582b062b052603240515021321064b82194b28486b242b8b265658286b2b194b28431203210b485b2942194915450424251)) = box30129_12_gram88_run0 := by decide +kernel

private def box30129_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram88_run0.bind (run row30129Orientation.signs 32 0x654265b1b5616451612042b864b561b5b265b16561546542604264516450612042b864b560b5b2652194b0546582b06240624052504250b142b864b560b5b265b05486b26582b06240626052405250b1b265b284b05486b26582b062))).map Grid.toRows)
private def box30129_12_gram88_run32 : Option (Grid 12) := box30129_12_gram88_run32Rows.map Grid.ofRows
private theorem box30129_12_gram88_run32_eq : (box30129_12_gram88_run0.bind (run row30129Orientation.signs 32 0x654265b1b5616451612042b864b561b5b265b16561546542604264516450612042b864b560b5b2652194b0546582b06240624052504250b142b864b560b5b265b05486b26582b06240626052405250b1b265b284b05486b26582b062)) = box30129_12_gram88_run32 := by decide +kernel

private def box30129_12_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram88_run32.bind (run row30129Orientation.signs 14 0x654265b1b5616451612042b864b561b5b265b1656154654260426451))).map Grid.toRows)
private def box30129_12_gram88_run64 : Option (Grid 12) := box30129_12_gram88_run64Rows.map Grid.ofRows
private theorem box30129_12_gram88_run64_eq : (box30129_12_gram88_run32.bind (run row30129Orientation.signs 14 0x654265b1b5616451612042b864b561b5b265b1656154654260426451)) = box30129_12_gram88_run64 := by decide +kernel

private theorem box30129_12_gram88_run : box30129_12_gram84_right.bind (run row30129Orientation.signs 78 0x654265b1b5616451612042b864b561b5b265b16561546542604264516450612042b864b560b5b2652194b0546582b06240624052504250b142b864b560b5b265b05486b26582b06240626052405250b1b265b284b05486b26582b062b052605250b142b864b5b26586b26582b062b052603240515021321064b82194b28486b242b8b265658286b2b194b28431203210b485b2942194915450424251) = box30129_12_gram88_run64 :=
  run_from_eq row30129Orientation.signs 32 46 0x654265b1b5616451612042b864b561b5b265b16561546542604264516450612042b864b560b5b2652194b0546582b06240624052504250b142b864b560b5b265b05486b26582b06240626052405250b1b265b284b05486b26582b062b052605250b142b864b5b26586b26582b062b052603240515021321064b82194b28486b242b8b265658286b2b194b28431203210b485b2942194915450424251 box30129_12_gram88_run0_eq (run_from_eq row30129Orientation.signs 32 14 0x654265b1b5616451612042b864b561b5b265b16561546542604264516450612042b864b560b5b2652194b0546582b06240624052504250b142b864b560b5b265b05486b26582b06240626052405250b1b265b284b05486b26582b062 box30129_12_gram88_run32_eq (box30129_12_gram88_run64_eq))

def box30129_12_gram88 : Tree 12 := .close 78 0x654265b1b5616451612042b864b561b5b265b16561546542604264516450612042b864b560b5b2652194b0546582b06240624052504250b142b864b560b5b265b05486b26582b06240626052405250b1b265b284b05486b26582b062b052605250b142b864b5b26586b26582b062b052603240515021321064b82194b28486b242b8b265658286b2b194b28431203210b485b2942194915450424251
private theorem box30129_12_gram88_checked : box30129_12_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram88_run (by decide +kernel)

def box30129_12_gram84 : Tree 12 := .split 6 0x3120219442b8b2a5a285b185 4 5 (95538004748940) box30129_12_gram85 box30129_12_gram88
private theorem box30129_12_gram84_checked : box30129_12_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram84_run box30129_12_gram84_left_eq box30129_12_gram84_right_eq box30129_12_gram85_checked box30129_12_gram88_checked

def box30129_12_gram82 : Tree 12 := .split 3 0x3120219442b8 5 8 (-112005209142664) box30129_12_gram83 box30129_12_gram84
private theorem box30129_12_gram82_checked : box30129_12_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram82_run box30129_12_gram82_left_eq box30129_12_gram82_right_eq box30129_12_gram83_checked box30129_12_gram84_checked

private def box30129_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram81_right.bind (run row30129Orientation.signs 32 0xb564b5826582b48264824251542164b842b882b5b2652194b28486b2b5826582b48242b882b5b2a5a285b28486b285b2425142b882b52194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_12_gram89_run0 : Option (Grid 12) := box30129_12_gram89_run0Rows.map Grid.ofRows
private theorem box30129_12_gram89_run0_eq : (box30129_12_gram81_right.bind (run row30129Orientation.signs 32 0xb564b5826582b48264824251542164b842b882b5b2652194b28486b2b5826582b48242b882b5b2a5a285b28486b285b2425142b882b52194b28442b8b2a5a285)) = box30129_12_gram89_run0 := by decide +kernel

private theorem box30129_12_gram89_run : box30129_12_gram81_right.bind (run row30129Orientation.signs 32 0xb564b5826582b48264824251542164b842b882b5b2652194b28486b2b5826582b48242b882b5b2a5a285b28486b285b2425142b882b52194b28442b8b2a5a285) = box30129_12_gram89_run0 :=
  box30129_12_gram89_run0_eq

def box30129_12_gram89 : Tree 12 := .close 32 0xb564b5826582b48264824251542164b842b882b5b2652194b28486b2b5826582b48242b882b5b2a5a285b28486b285b2425142b882b52194b28442b8b2a5a285
private theorem box30129_12_gram89_checked : box30129_12_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram89_run (by decide +kernel)

def box30129_12_gram81 : Tree 12 := .split 8 0x42512194425142b8b485219498549154 2 8 (-103899361910065) box30129_12_gram82 box30129_12_gram89
private theorem box30129_12_gram81_checked : box30129_12_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram81_run box30129_12_gram81_left_eq box30129_12_gram81_right_eq box30129_12_gram82_checked box30129_12_gram89_checked

def box30129_12_gram75 : Tree 12 := .split 9 0x85ba42b8b2a5ba85a28585ba86b5ba85b485 4 5 (73909542334549) box30129_12_gram76 box30129_12_gram81
theorem box30129_12_gram75_checked : box30129_12_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram75_run box30129_12_gram75_left_eq box30129_12_gram75_right_eq box30129_12_gram76_checked box30129_12_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
