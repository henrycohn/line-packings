module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

/-! # Gram checks for row 30129 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram4_left.bind (run row30129Orientation.signs 4 0x9154549142959154))).map Grid.toRows)
private def box30129_5_gram5_run0 : Option (Grid 12) := box30129_5_gram5_run0Rows.map Grid.ofRows
private theorem box30129_5_gram5_run0_eq : (box30129_5_gram4_left.bind (run row30129Orientation.signs 4 0x9154549142959154)) = box30129_5_gram5_run0 := by decide +kernel

private theorem box30129_5_gram5_run : box30129_5_gram4_left.bind (run row30129Orientation.signs 4 0x9154549142959154) = box30129_5_gram5_run0 :=
  box30129_5_gram5_run0_eq

private def box30129_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram5_run0 0 0 2 8 (-168389833083593) false).map Grid.toRows)
private def box30129_5_gram5_left : Option (Grid 12) := box30129_5_gram5_leftRows.map Grid.ofRows
private theorem box30129_5_gram5_left_eq : splitChild? row30129Orientation.signs box30129_5_gram5_run0 0 0 2 8 (-168389833083593) false = box30129_5_gram5_left := by decide +kernel

private def box30129_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram5_run0 0 0 2 8 (-168389833083593) true).map Grid.toRows)
private def box30129_5_gram5_right : Option (Grid 12) := box30129_5_gram5_rightRows.map Grid.ofRows
private theorem box30129_5_gram5_right_eq : splitChild? row30129Orientation.signs box30129_5_gram5_run0 0 0 2 8 (-168389833083593) true = box30129_5_gram5_right := by decide +kernel

private def box30129_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram5_left.bind (run row30129Orientation.signs 3 0xb49575945491))).map Grid.toRows)
private def box30129_5_gram6_run0 : Option (Grid 12) := box30129_5_gram6_run0Rows.map Grid.ofRows
private theorem box30129_5_gram6_run0_eq : (box30129_5_gram5_left.bind (run row30129Orientation.signs 3 0xb49575945491)) = box30129_5_gram6_run0 := by decide +kernel

private theorem box30129_5_gram6_run : box30129_5_gram5_left.bind (run row30129Orientation.signs 3 0xb49575945491) = box30129_5_gram6_run0 :=
  box30129_5_gram6_run0_eq

private def box30129_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram6_run0 0 0 5 8 (-110639392171849) false).map Grid.toRows)
private def box30129_5_gram6_left : Option (Grid 12) := box30129_5_gram6_leftRows.map Grid.ofRows
private theorem box30129_5_gram6_left_eq : splitChild? row30129Orientation.signs box30129_5_gram6_run0 0 0 5 8 (-110639392171849) false = box30129_5_gram6_left := by decide +kernel

private def box30129_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram6_run0 0 0 5 8 (-110639392171849) true).map Grid.toRows)
private def box30129_5_gram6_right : Option (Grid 12) := box30129_5_gram6_rightRows.map Grid.ofRows
private theorem box30129_5_gram6_right_eq : splitChild? row30129Orientation.signs box30129_5_gram6_run0 0 0 5 8 (-110639392171849) true = box30129_5_gram6_right := by decide +kernel

private def box30129_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram6_left.bind (run row30129Orientation.signs 32 0x65826152504161ba21baa6b8a2b842b8a6b586b564b5a1b5b265658286b5658286526142408185ba21ba64b842b8b2a886b581b572a5ba85a285b185b265b1946582805285ba86b5b495ba856582865285bab5a8ba85))).map Grid.toRows)
private def box30129_5_gram7_run0 : Option (Grid 12) := box30129_5_gram7_run0Rows.map Grid.ofRows
private theorem box30129_5_gram7_run0_eq : (box30129_5_gram6_left.bind (run row30129Orientation.signs 32 0x65826152504161ba21baa6b8a2b842b8a6b586b564b5a1b5b265658286b5658286526142408185ba21ba64b842b8b2a886b581b572a5ba85a285b185b265b1946582805285ba86b5b495ba856582865285bab5a8ba85)) = box30129_5_gram7_run0 := by decide +kernel

private def box30129_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram7_run0.bind (run row30129Orientation.signs 11 0x65826152504161ba21baa6b8a2b842b8a6b586b564b5))).map Grid.toRows)
private def box30129_5_gram7_run32 : Option (Grid 12) := box30129_5_gram7_run32Rows.map Grid.ofRows
private theorem box30129_5_gram7_run32_eq : (box30129_5_gram7_run0.bind (run row30129Orientation.signs 11 0x65826152504161ba21baa6b8a2b842b8a6b586b564b5)) = box30129_5_gram7_run32 := by decide +kernel

private theorem box30129_5_gram7_run : box30129_5_gram6_left.bind (run row30129Orientation.signs 43 0x65826152504161ba21baa6b8a2b842b8a6b586b564b5a1b5b265658286b5658286526142408185ba21ba64b842b8b2a886b581b572a5ba85a285b185b265b1946582805285ba86b5b495ba856582865285bab5a8ba85) = box30129_5_gram7_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x65826152504161ba21baa6b8a2b842b8a6b586b564b5a1b5b265658286b5658286526142408185ba21ba64b842b8b2a886b581b572a5ba85a285b185b265b1946582805285ba86b5b495ba856582865285bab5a8ba85 box30129_5_gram7_run0_eq (box30129_5_gram7_run32_eq)

private def box30129_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram7_run32 0 0 2 8 (-187197165831852) false).map Grid.toRows)
private def box30129_5_gram7_left : Option (Grid 12) := box30129_5_gram7_leftRows.map Grid.ofRows
private theorem box30129_5_gram7_left_eq : splitChild? row30129Orientation.signs box30129_5_gram7_run32 0 0 2 8 (-187197165831852) false = box30129_5_gram7_left := by decide +kernel

private def box30129_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram7_run32 0 0 2 8 (-187197165831852) true).map Grid.toRows)
private def box30129_5_gram7_right : Option (Grid 12) := box30129_5_gram7_rightRows.map Grid.ofRows
private theorem box30129_5_gram7_right_eq : splitChild? row30129Orientation.signs box30129_5_gram7_run32 0 0 2 8 (-187197165831852) true = box30129_5_gram7_right := by decide +kernel

private def box30129_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652))).map Grid.toRows)
private def box30129_5_gram8_run0 : Option (Grid 12) := box30129_5_gram8_run0Rows.map Grid.ofRows
private theorem box30129_5_gram8_run0_eq : (box30129_5_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652)) = box30129_5_gram8_run0 := by decide +kernel

private theorem box30129_5_gram8_run : box30129_5_gram7_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652) = box30129_5_gram8_run0 :=
  box30129_5_gram8_run0_eq

def box30129_5_gram8 : Tree 12 := .close 5 0x615261baa6b865b88652
private theorem box30129_5_gram8_checked : box30129_5_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram8_run (by decide +kernel)

private def box30129_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram7_right.bind (run row30129Orientation.signs 32 0x10b5b0655064b054605460736582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b16581657264765460546582615280526451))).map Grid.toRows)
private def box30129_5_gram9_run0 : Option (Grid 12) := box30129_5_gram9_run0Rows.map Grid.ofRows
private theorem box30129_5_gram9_run0_eq : (box30129_5_gram7_right.bind (run row30129Orientation.signs 32 0x10b5b0655064b054605460736582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b16581657264765460546582615280526451)) = box30129_5_gram9_run0 := by decide +kernel

private def box30129_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram9_run0.bind (run row30129Orientation.signs 1 0x10b5))).map Grid.toRows)
private def box30129_5_gram9_run32 : Option (Grid 12) := box30129_5_gram9_run32Rows.map Grid.ofRows
private theorem box30129_5_gram9_run32_eq : (box30129_5_gram9_run0.bind (run row30129Orientation.signs 1 0x10b5)) = box30129_5_gram9_run32 := by decide +kernel

private theorem box30129_5_gram9_run : box30129_5_gram7_right.bind (run row30129Orientation.signs 33 0x10b5b0655064b054605460736582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b16581657264765460546582615280526451) = box30129_5_gram9_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x10b5b0655064b054605460736582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b16581657264765460546582615280526451 box30129_5_gram9_run0_eq (box30129_5_gram9_run32_eq)

def box30129_5_gram9 : Tree 12 := .close 33 0x10b5b0655064b054605460736582b062406260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b16581657264765460546582615280526451
private theorem box30129_5_gram9_checked : box30129_5_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram9_run (by decide +kernel)

def box30129_5_gram7 : Tree 12 := .split 43 0x65826152504161ba21baa6b8a2b842b8a6b586b564b5a1b5b265658286b5658286526142408185ba21ba64b842b8b2a886b581b572a5ba85a285b185b265b1946582805285ba86b5b495ba856582865285bab5a8ba85 2 8 (-187197165831852) box30129_5_gram8 box30129_5_gram9
private theorem box30129_5_gram7_checked : box30129_5_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram7_run box30129_5_gram7_left_eq box30129_5_gram7_right_eq box30129_5_gram8_checked box30129_5_gram9_checked

private def box30129_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram6_right.bind (run row30129Orientation.signs 14 0xa6b8a68564b8a6b586b56582865286b56582865286b5ba8565828652))).map Grid.toRows)
private def box30129_5_gram10_run0 : Option (Grid 12) := box30129_5_gram10_run0Rows.map Grid.ofRows
private theorem box30129_5_gram10_run0_eq : (box30129_5_gram6_right.bind (run row30129Orientation.signs 14 0xa6b8a68564b8a6b586b56582865286b56582865286b5ba8565828652)) = box30129_5_gram10_run0 := by decide +kernel

private theorem box30129_5_gram10_run : box30129_5_gram6_right.bind (run row30129Orientation.signs 14 0xa6b8a68564b8a6b586b56582865286b56582865286b5ba8565828652) = box30129_5_gram10_run0 :=
  box30129_5_gram10_run0_eq

private def box30129_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram10_run0 0 0 2 8 (-187197165831852) false).map Grid.toRows)
private def box30129_5_gram10_left : Option (Grid 12) := box30129_5_gram10_leftRows.map Grid.ofRows
private theorem box30129_5_gram10_left_eq : splitChild? row30129Orientation.signs box30129_5_gram10_run0 0 0 2 8 (-187197165831852) false = box30129_5_gram10_left := by decide +kernel

private def box30129_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram10_run0 0 0 2 8 (-187197165831852) true).map Grid.toRows)
private def box30129_5_gram10_right : Option (Grid 12) := box30129_5_gram10_rightRows.map Grid.ofRows
private theorem box30129_5_gram10_right_eq : splitChild? row30129Orientation.signs box30129_5_gram10_run0 0 0 2 8 (-187197165831852) true = box30129_5_gram10_right := by decide +kernel

private def box30129_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram10_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_5_gram11_run0 : Option (Grid 12) := box30129_5_gram11_run0Rows.map Grid.ofRows
private theorem box30129_5_gram11_run0_eq : (box30129_5_gram10_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_5_gram11_run0 := by decide +kernel

private theorem box30129_5_gram11_run : box30129_5_gram10_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_5_gram11_run0 :=
  box30129_5_gram11_run0_eq

def box30129_5_gram11 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_5_gram11_checked : box30129_5_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram11_run (by decide +kernel)

private def box30129_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram10_right.bind (run row30129Orientation.signs 29 0x51b9b1a6ba86b58686b5a685b194a1846582856286526152a6b8b4a886b5a4652194a68265828562865264b842a886b5a4856485a285a4656582))).map Grid.toRows)
private def box30129_5_gram12_run0 : Option (Grid 12) := box30129_5_gram12_run0Rows.map Grid.ofRows
private theorem box30129_5_gram12_run0_eq : (box30129_5_gram10_right.bind (run row30129Orientation.signs 29 0x51b9b1a6ba86b58686b5a685b194a1846582856286526152a6b8b4a886b5a4652194a68265828562865264b842a886b5a4856485a285a4656582)) = box30129_5_gram12_run0 := by decide +kernel

private theorem box30129_5_gram12_run : box30129_5_gram10_right.bind (run row30129Orientation.signs 29 0x51b9b1a6ba86b58686b5a685b194a1846582856286526152a6b8b4a886b5a4652194a68265828562865264b842a886b5a4856485a285a4656582) = box30129_5_gram12_run0 :=
  box30129_5_gram12_run0_eq

def box30129_5_gram12 : Tree 12 := .close 29 0x51b9b1a6ba86b58686b5a685b194a1846582856286526152a6b8b4a886b5a4652194a68265828562865264b842a886b5a4856485a285a4656582
private theorem box30129_5_gram12_checked : box30129_5_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram12_run (by decide +kernel)

def box30129_5_gram10 : Tree 12 := .split 14 0xa6b8a68564b8a6b586b56582865286b56582865286b5ba8565828652 2 8 (-187197165831852) box30129_5_gram11 box30129_5_gram12
private theorem box30129_5_gram10_checked : box30129_5_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram10_run box30129_5_gram10_left_eq box30129_5_gram10_right_eq box30129_5_gram11_checked box30129_5_gram12_checked

def box30129_5_gram6 : Tree 12 := .split 3 0xb49575945491 5 8 (-110639392171849) box30129_5_gram7 box30129_5_gram10
private theorem box30129_5_gram6_checked : box30129_5_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram6_run box30129_5_gram6_left_eq box30129_5_gram6_right_eq box30129_5_gram7_checked box30129_5_gram10_checked

private def box30129_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram5_right.bind (run row30129Orientation.signs 14 0x2194549142b8b194b2549154549142b8b495b2657594915465825491))).map Grid.toRows)
private def box30129_5_gram13_run0 : Option (Grid 12) := box30129_5_gram13_run0Rows.map Grid.ofRows
private theorem box30129_5_gram13_run0_eq : (box30129_5_gram5_right.bind (run row30129Orientation.signs 14 0x2194549142b8b194b2549154549142b8b495b2657594915465825491)) = box30129_5_gram13_run0 := by decide +kernel

private theorem box30129_5_gram13_run : box30129_5_gram5_right.bind (run row30129Orientation.signs 14 0x2194549142b8b194b2549154549142b8b495b2657594915465825491) = box30129_5_gram13_run0 :=
  box30129_5_gram13_run0_eq

private def box30129_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram13_run0 0 0 5 8 (-110639392171849) false).map Grid.toRows)
private def box30129_5_gram13_left : Option (Grid 12) := box30129_5_gram13_leftRows.map Grid.ofRows
private theorem box30129_5_gram13_left_eq : splitChild? row30129Orientation.signs box30129_5_gram13_run0 0 0 5 8 (-110639392171849) false = box30129_5_gram13_left := by decide +kernel

private def box30129_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram13_run0 0 0 5 8 (-110639392171849) true).map Grid.toRows)
private def box30129_5_gram13_right : Option (Grid 12) := box30129_5_gram13_rightRows.map Grid.ofRows
private theorem box30129_5_gram13_right_eq : splitChild? row30129Orientation.signs box30129_5_gram13_run0 0 0 5 8 (-110639392171849) true = box30129_5_gram13_right := by decide +kernel

private def box30129_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram13_left.bind (run row30129Orientation.signs 32 0x21707120721021b57195b265725470636052654250b1645142b864b5b265b16572647654b254b0626152b0526542603264515021321042b864b561b5b265b25421546582615265423120321085ba61ba42b8a6b586b5ba85b185b265b19421546582614285ba42b886b564b5b495ba85b265b2542154658285ba64b8b5a886b5ba85))).map Grid.toRows)
private def box30129_5_gram14_run0 : Option (Grid 12) := box30129_5_gram14_run0Rows.map Grid.ofRows
private theorem box30129_5_gram14_run0_eq : (box30129_5_gram13_left.bind (run row30129Orientation.signs 32 0x21707120721021b57195b265725470636052654250b1645142b864b5b265b16572647654b254b0626152b0526542603264515021321042b864b561b5b265b25421546582615265423120321085ba61ba42b8a6b586b5ba85b185b265b19421546582614285ba42b886b564b5b495ba85b265b2542154658285ba64b8b5a886b5ba85)) = box30129_5_gram14_run0 := by decide +kernel

private def box30129_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram14_run0.bind (run row30129Orientation.signs 32 0x21707120721021b57195b265725470636052654250b1645142b864b5b265b16572647654b254b0626152b0526542603264515021321042b864b561b5b265b2542154))).map Grid.toRows)
private def box30129_5_gram14_run32 : Option (Grid 12) := box30129_5_gram14_run32Rows.map Grid.ofRows
private theorem box30129_5_gram14_run32_eq : (box30129_5_gram14_run0.bind (run row30129Orientation.signs 32 0x21707120721021b57195b265725470636052654250b1645142b864b5b265b16572647654b254b0626152b0526542603264515021321042b864b561b5b265b2542154)) = box30129_5_gram14_run32 := by decide +kernel

private def box30129_5_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram14_run32.bind (run row30129Orientation.signs 1 0x2170))).map Grid.toRows)
private def box30129_5_gram14_run64 : Option (Grid 12) := box30129_5_gram14_run64Rows.map Grid.ofRows
private theorem box30129_5_gram14_run64_eq : (box30129_5_gram14_run32.bind (run row30129Orientation.signs 1 0x2170)) = box30129_5_gram14_run64 := by decide +kernel

private theorem box30129_5_gram14_run : box30129_5_gram13_left.bind (run row30129Orientation.signs 65 0x21707120721021b57195b265725470636052654250b1645142b864b5b265b16572647654b254b0626152b0526542603264515021321042b864b561b5b265b25421546582615265423120321085ba61ba42b8a6b586b5ba85b185b265b19421546582614285ba42b886b564b5b495ba85b265b2542154658285ba64b8b5a886b5ba85) = box30129_5_gram14_run64 :=
  run_from_eq row30129Orientation.signs 32 33 0x21707120721021b57195b265725470636052654250b1645142b864b5b265b16572647654b254b0626152b0526542603264515021321042b864b561b5b265b25421546582615265423120321085ba61ba42b8a6b586b5ba85b185b265b19421546582614285ba42b886b564b5b495ba85b265b2542154658285ba64b8b5a886b5ba85 box30129_5_gram14_run0_eq (run_from_eq row30129Orientation.signs 32 1 0x21707120721021b57195b265725470636052654250b1645142b864b5b265b16572647654b254b0626152b0526542603264515021321042b864b561b5b265b2542154 box30129_5_gram14_run32_eq (box30129_5_gram14_run64_eq))

def box30129_5_gram14 : Tree 12 := .close 65 0x21707120721021b57195b265725470636052654250b1645142b864b5b265b16572647654b254b0626152b0526542603264515021321042b864b561b5b265b25421546582615265423120321085ba61ba42b8a6b586b5ba85b185b265b19421546582614285ba42b886b564b5b495ba85b265b2542154658285ba64b8b5a886b5ba85
private theorem box30129_5_gram14_checked : box30129_5_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram14_run (by decide +kernel)

private def box30129_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram13_right.bind (run row30129Orientation.signs 27 0x86b564b5658286b5658286b56582321086b5658250426032405150213120321086b5b2942154658264b886b5ba854285658286523120))).map Grid.toRows)
private def box30129_5_gram15_run0 : Option (Grid 12) := box30129_5_gram15_run0Rows.map Grid.ofRows
private theorem box30129_5_gram15_run0_eq : (box30129_5_gram13_right.bind (run row30129Orientation.signs 27 0x86b564b5658286b5658286b56582321086b5658250426032405150213120321086b5b2942154658264b886b5ba854285658286523120)) = box30129_5_gram15_run0 := by decide +kernel

private theorem box30129_5_gram15_run : box30129_5_gram13_right.bind (run row30129Orientation.signs 27 0x86b564b5658286b5658286b56582321086b5658250426032405150213120321086b5b2942154658264b886b5ba854285658286523120) = box30129_5_gram15_run0 :=
  box30129_5_gram15_run0_eq

private def box30129_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram15_run0 0 0 2 8 (-149582500335334) false).map Grid.toRows)
private def box30129_5_gram15_left : Option (Grid 12) := box30129_5_gram15_leftRows.map Grid.ofRows
private theorem box30129_5_gram15_left_eq : splitChild? row30129Orientation.signs box30129_5_gram15_run0 0 0 2 8 (-149582500335334) false = box30129_5_gram15_left := by decide +kernel

private def box30129_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram15_run0 0 0 2 8 (-149582500335334) true).map Grid.toRows)
private def box30129_5_gram15_right : Option (Grid 12) := box30129_5_gram15_rightRows.map Grid.ofRows
private theorem box30129_5_gram15_right_eq : splitChild? row30129Orientation.signs box30129_5_gram15_run0 0 0 2 8 (-149582500335334) true = box30129_5_gram15_right := by decide +kernel

private def box30129_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram15_left.bind (run row30129Orientation.signs 32 0x217071207210719521947564925472547063658276426451723064b842a886b561b5a485a46560547063a68265826152408161baa6b864b886b572a56485a28560857654a682658280628652815280526142))).map Grid.toRows)
private def box30129_5_gram16_run0 : Option (Grid 12) := box30129_5_gram16_run0Rows.map Grid.ofRows
private theorem box30129_5_gram16_run0_eq : (box30129_5_gram15_left.bind (run row30129Orientation.signs 32 0x217071207210719521947564925472547063658276426451723064b842a886b561b5a485a46560547063a68265826152408161baa6b864b886b572a56485a28560857654a682658280628652815280526142)) = box30129_5_gram16_run0 := by decide +kernel

private def box30129_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram16_run0.bind (run row30129Orientation.signs 9 0x217071207210719521947564925472547063))).map Grid.toRows)
private def box30129_5_gram16_run32 : Option (Grid 12) := box30129_5_gram16_run32Rows.map Grid.ofRows
private theorem box30129_5_gram16_run32_eq : (box30129_5_gram16_run0.bind (run row30129Orientation.signs 9 0x217071207210719521947564925472547063)) = box30129_5_gram16_run32 := by decide +kernel

private theorem box30129_5_gram16_run : box30129_5_gram15_left.bind (run row30129Orientation.signs 41 0x217071207210719521947564925472547063658276426451723064b842a886b561b5a485a46560547063a68265826152408161baa6b864b886b572a56485a28560857654a682658280628652815280526142) = box30129_5_gram16_run32 :=
  run_from_eq row30129Orientation.signs 32 9 0x217071207210719521947564925472547063658276426451723064b842a886b561b5a485a46560547063a68265826152408161baa6b864b886b572a56485a28560857654a682658280628652815280526142 box30129_5_gram16_run0_eq (box30129_5_gram16_run32_eq)

def box30129_5_gram16 : Tree 12 := .close 41 0x217071207210719521947564925472547063658276426451723064b842a886b561b5a485a46560547063a68265826152408161baa6b864b886b572a56485a28560857654a682658280628652815280526142
private theorem box30129_5_gram16_checked : box30129_5_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram16_run (by decide +kernel)

private def box30129_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram15_right.bind (run row30129Orientation.signs 6 0x52848254854242b8b2656582))).map Grid.toRows)
private def box30129_5_gram17_run0 : Option (Grid 12) := box30129_5_gram17_run0Rows.map Grid.ofRows
private theorem box30129_5_gram17_run0_eq : (box30129_5_gram15_right.bind (run row30129Orientation.signs 6 0x52848254854242b8b2656582)) = box30129_5_gram17_run0 := by decide +kernel

private theorem box30129_5_gram17_run : box30129_5_gram15_right.bind (run row30129Orientation.signs 6 0x52848254854242b8b2656582) = box30129_5_gram17_run0 :=
  box30129_5_gram17_run0_eq

def box30129_5_gram17 : Tree 12 := .close 6 0x52848254854242b8b2656582
private theorem box30129_5_gram17_checked : box30129_5_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram17_run (by decide +kernel)

def box30129_5_gram15 : Tree 12 := .split 27 0x86b564b5658286b5658286b56582321086b5658250426032405150213120321086b5b2942154658264b886b5ba854285658286523120 2 8 (-149582500335334) box30129_5_gram16 box30129_5_gram17
private theorem box30129_5_gram15_checked : box30129_5_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram15_run box30129_5_gram15_left_eq box30129_5_gram15_right_eq box30129_5_gram16_checked box30129_5_gram17_checked

def box30129_5_gram13 : Tree 12 := .split 14 0x2194549142b8b194b2549154549142b8b495b2657594915465825491 5 8 (-110639392171849) box30129_5_gram14 box30129_5_gram15
private theorem box30129_5_gram13_checked : box30129_5_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram13_run box30129_5_gram13_left_eq box30129_5_gram13_right_eq box30129_5_gram14_checked box30129_5_gram15_checked

def box30129_5_gram5 : Tree 12 := .split 4 0x9154549142959154 2 8 (-168389833083593) box30129_5_gram6 box30129_5_gram13
theorem box30129_5_gram5_checked : box30129_5_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram5_run box30129_5_gram5_left_eq box30129_5_gram5_right_eq box30129_5_gram6_checked box30129_5_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
