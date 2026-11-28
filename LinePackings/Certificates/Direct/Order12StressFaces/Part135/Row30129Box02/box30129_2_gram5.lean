module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

/-! # Gram checks for row 30129 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram4_left.bind (run row30129Orientation.signs 14 0xb4957594915454919154549191545491915454919154549142959154))).map Grid.toRows)
private def box30129_2_gram5_run0 : Option (Grid 12) := box30129_2_gram5_run0Rows.map Grid.ofRows
private theorem box30129_2_gram5_run0_eq : (box30129_2_gram4_left.bind (run row30129Orientation.signs 14 0xb4957594915454919154549191545491915454919154549142959154)) = box30129_2_gram5_run0 := by decide +kernel

private theorem box30129_2_gram5_run : box30129_2_gram4_left.bind (run row30129Orientation.signs 14 0xb4957594915454919154549191545491915454919154549142959154) = box30129_2_gram5_run0 :=
  box30129_2_gram5_run0_eq

private def box30129_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram5_run0 0 0 2 8 (-166224890194741) false).map Grid.toRows)
private def box30129_2_gram5_left : Option (Grid 12) := box30129_2_gram5_leftRows.map Grid.ofRows
private theorem box30129_2_gram5_left_eq : splitChild? row30129Orientation.signs box30129_2_gram5_run0 0 0 2 8 (-166224890194741) false = box30129_2_gram5_left := by decide +kernel

private def box30129_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram5_run0 0 0 2 8 (-166224890194741) true).map Grid.toRows)
private def box30129_2_gram5_right : Option (Grid 12) := box30129_2_gram5_rightRows.map Grid.ofRows
private theorem box30129_2_gram5_right_eq : splitChild? row30129Orientation.signs box30129_2_gram5_run0 0 0 2 8 (-166224890194741) true = box30129_2_gram5_right := by decide +kernel

private def box30129_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram5_left.bind (run row30129Orientation.signs 1 0xb754))).map Grid.toRows)
private def box30129_2_gram6_run0 : Option (Grid 12) := box30129_2_gram6_run0Rows.map Grid.ofRows
private theorem box30129_2_gram6_run0_eq : (box30129_2_gram5_left.bind (run row30129Orientation.signs 1 0xb754)) = box30129_2_gram6_run0 := by decide +kernel

private theorem box30129_2_gram6_run : box30129_2_gram5_left.bind (run row30129Orientation.signs 1 0xb754) = box30129_2_gram6_run0 :=
  box30129_2_gram6_run0_eq

private def box30129_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram6_run0 0 0 5 8 (-109520149020720) false).map Grid.toRows)
private def box30129_2_gram6_left : Option (Grid 12) := box30129_2_gram6_leftRows.map Grid.ofRows
private theorem box30129_2_gram6_left_eq : splitChild? row30129Orientation.signs box30129_2_gram6_run0 0 0 5 8 (-109520149020720) false = box30129_2_gram6_left := by decide +kernel

private def box30129_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram6_run0 0 0 5 8 (-109520149020720) true).map Grid.toRows)
private def box30129_2_gram6_right : Option (Grid 12) := box30129_2_gram6_rightRows.map Grid.ofRows
private theorem box30129_2_gram6_right_eq : splitChild? row30129Orientation.signs box30129_2_gram6_run0 0 0 5 8 (-109520149020720) true = box30129_2_gram6_right := by decide +kernel

private def box30129_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram6_left.bind (run row30129Orientation.signs 32 0x42b886b5765465826152645161ba21baa6b8a2b886b564b5a1b5a285b2656582b1a6a6b586b5ba85658286526152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b265b1946582865285ba64b886b5b495ba856582865285bab5a8ba85))).map Grid.toRows)
private def box30129_2_gram7_run0 : Option (Grid 12) := box30129_2_gram7_run0Rows.map Grid.ofRows
private theorem box30129_2_gram7_run0_eq : (box30129_2_gram6_left.bind (run row30129Orientation.signs 32 0x42b886b5765465826152645161ba21baa6b8a2b886b564b5a1b5a285b2656582b1a6a6b586b5ba85658286526152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b265b1946582865285ba64b886b5b495ba856582865285bab5a8ba85)) = box30129_2_gram7_run0 := by decide +kernel

private def box30129_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram7_run0.bind (run row30129Orientation.signs 17 0x42b886b5765465826152645161ba21baa6b8a2b886b564b5a1b5a285b2656582b1a6))).map Grid.toRows)
private def box30129_2_gram7_run32 : Option (Grid 12) := box30129_2_gram7_run32Rows.map Grid.ofRows
private theorem box30129_2_gram7_run32_eq : (box30129_2_gram7_run0.bind (run row30129Orientation.signs 17 0x42b886b5765465826152645161ba21baa6b8a2b886b564b5a1b5a285b2656582b1a6)) = box30129_2_gram7_run32 := by decide +kernel

private theorem box30129_2_gram7_run : box30129_2_gram6_left.bind (run row30129Orientation.signs 49 0x42b886b5765465826152645161ba21baa6b8a2b886b564b5a1b5a285b2656582b1a6a6b586b5ba85658286526152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b265b1946582865285ba64b886b5b495ba856582865285bab5a8ba85) = box30129_2_gram7_run32 :=
  run_from_eq row30129Orientation.signs 32 17 0x42b886b5765465826152645161ba21baa6b8a2b886b564b5a1b5a285b2656582b1a6a6b586b5ba85658286526152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b265b1946582865285ba64b886b5b495ba856582865285bab5a8ba85 box30129_2_gram7_run0_eq (box30129_2_gram7_run32_eq)

private def box30129_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram7_run32 0 0 2 8 (-185560540527027) false).map Grid.toRows)
private def box30129_2_gram7_left : Option (Grid 12) := box30129_2_gram7_leftRows.map Grid.ofRows
private theorem box30129_2_gram7_left_eq : splitChild? row30129Orientation.signs box30129_2_gram7_run32 0 0 2 8 (-185560540527027) false = box30129_2_gram7_left := by decide +kernel

private def box30129_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram7_run32 0 0 2 8 (-185560540527027) true).map Grid.toRows)
private def box30129_2_gram7_right : Option (Grid 12) := box30129_2_gram7_rightRows.map Grid.ofRows
private theorem box30129_2_gram7_right_eq : splitChild? row30129Orientation.signs box30129_2_gram7_run32 0 0 2 8 (-185560540527027) true = box30129_2_gram7_right := by decide +kernel

private def box30129_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram7_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652))).map Grid.toRows)
private def box30129_2_gram8_run0 : Option (Grid 12) := box30129_2_gram8_run0Rows.map Grid.ofRows
private theorem box30129_2_gram8_run0_eq : (box30129_2_gram7_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652)) = box30129_2_gram8_run0 := by decide +kernel

private theorem box30129_2_gram8_run : box30129_2_gram7_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652) = box30129_2_gram8_run0 :=
  box30129_2_gram8_run0_eq

def box30129_2_gram8 : Tree 12 := .close 6 0x615261baa6b865b865828652
private theorem box30129_2_gram8_checked : box30129_2_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram8_run (by decide +kernel)

private def box30129_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram7_right.bind (run row30129Orientation.signs 32 0x1065506460546073706350b26582b0624062615260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726460736582615280526451))).map Grid.toRows)
private def box30129_2_gram9_run0 : Option (Grid 12) := box30129_2_gram9_run0Rows.map Grid.ofRows
private theorem box30129_2_gram9_run0_eq : (box30129_2_gram7_right.bind (run row30129Orientation.signs 32 0x1065506460546073706350b26582b0624062615260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726460736582615280526451)) = box30129_2_gram9_run0 := by decide +kernel

private def box30129_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram9_run0.bind (run row30129Orientation.signs 1 0x1065))).map Grid.toRows)
private def box30129_2_gram9_run32 : Option (Grid 12) := box30129_2_gram9_run32Rows.map Grid.ofRows
private theorem box30129_2_gram9_run32_eq : (box30129_2_gram9_run0.bind (run row30129Orientation.signs 1 0x1065)) = box30129_2_gram9_run32 := by decide +kernel

private theorem box30129_2_gram9_run : box30129_2_gram7_right.bind (run row30129Orientation.signs 33 0x1065506460546073706350b26582b0624062615260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726460736582615280526451) = box30129_2_gram9_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x1065506460546073706350b26582b0624062615260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726460736582615280526451 box30129_2_gram9_run0_eq (box30129_2_gram9_run32_eq)

def box30129_2_gram9 : Tree 12 := .close 33 0x1065506460546073706350b26582b0624062615260527642408150616451502142b8b2a886b564b561b521b572a5a285b265b1658165726460736582615280526451
private theorem box30129_2_gram9_checked : box30129_2_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram9_run (by decide +kernel)

def box30129_2_gram7 : Tree 12 := .split 49 0x42b886b5765465826152645161ba21baa6b8a2b886b564b5a1b5a285b2656582b1a6a6b586b5ba85658286526152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b265b1946582865285ba64b886b5b495ba856582865285bab5a8ba85 2 8 (-185560540527027) box30129_2_gram8 box30129_2_gram9
private theorem box30129_2_gram7_checked : box30129_2_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram7_run box30129_2_gram7_left_eq box30129_2_gram7_right_eq box30129_2_gram8_checked box30129_2_gram9_checked

private def box30129_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram6_right.bind (run row30129Orientation.signs 23 0xa6b865b886b56582865286b581746582865286b587a571957594b1946582865274b9a6b586b5ba85b48565828652))).map Grid.toRows)
private def box30129_2_gram10_run0 : Option (Grid 12) := box30129_2_gram10_run0Rows.map Grid.ofRows
private theorem box30129_2_gram10_run0_eq : (box30129_2_gram6_right.bind (run row30129Orientation.signs 23 0xa6b865b886b56582865286b581746582865286b587a571957594b1946582865274b9a6b586b5ba85b48565828652)) = box30129_2_gram10_run0 := by decide +kernel

private theorem box30129_2_gram10_run : box30129_2_gram6_right.bind (run row30129Orientation.signs 23 0xa6b865b886b56582865286b581746582865286b587a571957594b1946582865274b9a6b586b5ba85b48565828652) = box30129_2_gram10_run0 :=
  box30129_2_gram10_run0_eq

private def box30129_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram10_run0 0 0 2 8 (-185560540527027) false).map Grid.toRows)
private def box30129_2_gram10_left : Option (Grid 12) := box30129_2_gram10_leftRows.map Grid.ofRows
private theorem box30129_2_gram10_left_eq : splitChild? row30129Orientation.signs box30129_2_gram10_run0 0 0 2 8 (-185560540527027) false = box30129_2_gram10_left := by decide +kernel

private def box30129_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram10_run0 0 0 2 8 (-185560540527027) true).map Grid.toRows)
private def box30129_2_gram10_right : Option (Grid 12) := box30129_2_gram10_rightRows.map Grid.ofRows
private theorem box30129_2_gram10_right_eq : splitChild? row30129Orientation.signs box30129_2_gram10_run0 0 0 2 8 (-185560540527027) true = box30129_2_gram10_right := by decide +kernel

private def box30129_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram10_left.bind (run row30129Orientation.signs 4 0x86b5658285628652))).map Grid.toRows)
private def box30129_2_gram11_run0 : Option (Grid 12) := box30129_2_gram11_run0Rows.map Grid.ofRows
private theorem box30129_2_gram11_run0_eq : (box30129_2_gram10_left.bind (run row30129Orientation.signs 4 0x86b5658285628652)) = box30129_2_gram11_run0 := by decide +kernel

private theorem box30129_2_gram11_run : box30129_2_gram10_left.bind (run row30129Orientation.signs 4 0x86b5658285628652) = box30129_2_gram11_run0 :=
  box30129_2_gram11_run0_eq

def box30129_2_gram11 : Tree 12 := .close 4 0x86b5658285628652
private theorem box30129_2_gram11_checked : box30129_2_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram11_run (by decide +kernel)

private def box30129_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram10_right.bind (run row30129Orientation.signs 20 0xb1a6ba8686b5a1b5b195ba85a685b165658285628652615261baa6b861a8b58686b5a68565828652))).map Grid.toRows)
private def box30129_2_gram12_run0 : Option (Grid 12) := box30129_2_gram12_run0Rows.map Grid.ofRows
private theorem box30129_2_gram12_run0_eq : (box30129_2_gram10_right.bind (run row30129Orientation.signs 20 0xb1a6ba8686b5a1b5b195ba85a685b165658285628652615261baa6b861a8b58686b5a68565828652)) = box30129_2_gram12_run0 := by decide +kernel

private theorem box30129_2_gram12_run : box30129_2_gram10_right.bind (run row30129Orientation.signs 20 0xb1a6ba8686b5a1b5b195ba85a685b165658285628652615261baa6b861a8b58686b5a68565828652) = box30129_2_gram12_run0 :=
  box30129_2_gram12_run0_eq

def box30129_2_gram12 : Tree 12 := .close 20 0xb1a6ba8686b5a1b5b195ba85a685b165658285628652615261baa6b861a8b58686b5a68565828652
private theorem box30129_2_gram12_checked : box30129_2_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram12_run (by decide +kernel)

def box30129_2_gram10 : Tree 12 := .split 23 0xa6b865b886b56582865286b581746582865286b587a571957594b1946582865274b9a6b586b5ba85b48565828652 2 8 (-185560540527027) box30129_2_gram11 box30129_2_gram12
private theorem box30129_2_gram10_checked : box30129_2_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram10_run box30129_2_gram10_left_eq box30129_2_gram10_right_eq box30129_2_gram11_checked box30129_2_gram12_checked

def box30129_2_gram6 : Tree 12 := .split 1 0xb754 5 8 (-109520149020720) box30129_2_gram7 box30129_2_gram10
private theorem box30129_2_gram6_checked : box30129_2_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram6_run box30129_2_gram6_left_eq box30129_2_gram6_right_eq box30129_2_gram7_checked box30129_2_gram10_checked

private def box30129_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram5_right.bind (run row30129Orientation.signs 19 0x60323210215431202194b254725442b8b254549142b872a57195a285b265b754915465825491))).map Grid.toRows)
private def box30129_2_gram13_run0 : Option (Grid 12) := box30129_2_gram13_run0Rows.map Grid.ofRows
private theorem box30129_2_gram13_run0_eq : (box30129_2_gram5_right.bind (run row30129Orientation.signs 19 0x60323210215431202194b254725442b8b254549142b872a57195a285b265b754915465825491)) = box30129_2_gram13_run0 := by decide +kernel

private theorem box30129_2_gram13_run : box30129_2_gram5_right.bind (run row30129Orientation.signs 19 0x60323210215431202194b254725442b8b254549142b872a57195a285b265b754915465825491) = box30129_2_gram13_run0 :=
  box30129_2_gram13_run0_eq

private def box30129_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram13_run0 0 0 5 8 (-109520149020720) false).map Grid.toRows)
private def box30129_2_gram13_left : Option (Grid 12) := box30129_2_gram13_leftRows.map Grid.ofRows
private theorem box30129_2_gram13_left_eq : splitChild? row30129Orientation.signs box30129_2_gram13_run0 0 0 5 8 (-109520149020720) false = box30129_2_gram13_left := by decide +kernel

private def box30129_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram13_run0 0 0 5 8 (-109520149020720) true).map Grid.toRows)
private def box30129_2_gram13_right : Option (Grid 12) := box30129_2_gram13_rightRows.map Grid.ofRows
private theorem box30129_2_gram13_right_eq : splitChild? row30129Orientation.signs box30129_2_gram13_run0 0 0 5 8 (-109520149020720) true = box30129_2_gram13_right := by decide +kernel

private def box30129_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram13_left.bind (run row30129Orientation.signs 32 0x7210725471637063615260527642654250b1645172303120321042b864b561b5b185b265219470636582b0626152b0527642603250213120321085ba61ba42b8a6b586b564b5ba85b265b2549254215465826142312085ba42b886b564b5ba85b265b194b2542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85))).map Grid.toRows)
private def box30129_2_gram14_run0 : Option (Grid 12) := box30129_2_gram14_run0Rows.map Grid.ofRows
private theorem box30129_2_gram14_run0_eq : (box30129_2_gram13_left.bind (run row30129Orientation.signs 32 0x7210725471637063615260527642654250b1645172303120321042b864b561b5b185b265219470636582b0626152b0527642603250213120321085ba61ba42b8a6b586b564b5ba85b265b2549254215465826142312085ba42b886b564b5ba85b265b194b2542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85)) = box30129_2_gram14_run0 := by decide +kernel

private def box30129_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram14_run0.bind (run row30129Orientation.signs 32 0x7210725471637063615260527642654250b1645172303120321042b864b561b5b185b265219470636582b0626152b0527642603250213120321085ba61ba42b8a6b5))).map Grid.toRows)
private def box30129_2_gram14_run32 : Option (Grid 12) := box30129_2_gram14_run32Rows.map Grid.ofRows
private theorem box30129_2_gram14_run32_eq : (box30129_2_gram14_run0.bind (run row30129Orientation.signs 32 0x7210725471637063615260527642654250b1645172303120321042b864b561b5b185b265219470636582b0626152b0527642603250213120321085ba61ba42b8a6b5)) = box30129_2_gram14_run32 := by decide +kernel

private def box30129_2_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram14_run32.bind (run row30129Orientation.signs 1 0x7210))).map Grid.toRows)
private def box30129_2_gram14_run64 : Option (Grid 12) := box30129_2_gram14_run64Rows.map Grid.ofRows
private theorem box30129_2_gram14_run64_eq : (box30129_2_gram14_run32.bind (run row30129Orientation.signs 1 0x7210)) = box30129_2_gram14_run64 := by decide +kernel

private theorem box30129_2_gram14_run : box30129_2_gram13_left.bind (run row30129Orientation.signs 65 0x7210725471637063615260527642654250b1645172303120321042b864b561b5b185b265219470636582b0626152b0527642603250213120321085ba61ba42b8a6b586b564b5ba85b265b2549254215465826142312085ba42b886b564b5ba85b265b194b2542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85) = box30129_2_gram14_run64 :=
  run_from_eq row30129Orientation.signs 32 33 0x7210725471637063615260527642654250b1645172303120321042b864b561b5b185b265219470636582b0626152b0527642603250213120321085ba61ba42b8a6b586b564b5ba85b265b2549254215465826142312085ba42b886b564b5ba85b265b194b2542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85 box30129_2_gram14_run0_eq (run_from_eq row30129Orientation.signs 32 1 0x7210725471637063615260527642654250b1645172303120321042b864b561b5b185b265219470636582b0626152b0527642603250213120321085ba61ba42b8a6b5 box30129_2_gram14_run32_eq (box30129_2_gram14_run64_eq))

def box30129_2_gram14 : Tree 12 := .close 65 0x7210725471637063615260527642654250b1645172303120321042b864b561b5b185b265219470636582b0626152b0527642603250213120321085ba61ba42b8a6b586b564b5ba85b265b2549254215465826142312085ba42b886b564b5ba85b265b194b2542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85
private theorem box30129_2_gram14_checked : box30129_2_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram14_run (by decide +kernel)

private def box30129_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram13_right.bind (run row30129Orientation.signs 32 0x542121707120721070b9b065219492547254b05460737063b062b05290417041502142b8b2654065765421546054658240714051502142b886b564b57195b2657594b2942194925470636582764274b964b842b886b5b485b26565828652))).map Grid.toRows)
private def box30129_2_gram15_run0 : Option (Grid 12) := box30129_2_gram15_run0Rows.map Grid.ofRows
private theorem box30129_2_gram15_run0_eq : (box30129_2_gram13_right.bind (run row30129Orientation.signs 32 0x542121707120721070b9b065219492547254b05460737063b062b05290417041502142b8b2654065765421546054658240714051502142b886b564b57195b2657594b2942194925470636582764274b964b842b886b5b485b26565828652)) = box30129_2_gram15_run0 := by decide +kernel

private def box30129_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram15_run0.bind (run row30129Orientation.signs 15 0x542121707120721070b9b065219492547254b05460737063b062b0529041))).map Grid.toRows)
private def box30129_2_gram15_run32 : Option (Grid 12) := box30129_2_gram15_run32Rows.map Grid.ofRows
private theorem box30129_2_gram15_run32_eq : (box30129_2_gram15_run0.bind (run row30129Orientation.signs 15 0x542121707120721070b9b065219492547254b05460737063b062b0529041)) = box30129_2_gram15_run32 := by decide +kernel

private theorem box30129_2_gram15_run : box30129_2_gram13_right.bind (run row30129Orientation.signs 47 0x542121707120721070b9b065219492547254b05460737063b062b05290417041502142b8b2654065765421546054658240714051502142b886b564b57195b2657594b2942194925470636582764274b964b842b886b5b485b26565828652) = box30129_2_gram15_run32 :=
  run_from_eq row30129Orientation.signs 32 15 0x542121707120721070b9b065219492547254b05460737063b062b05290417041502142b8b2654065765421546054658240714051502142b886b564b57195b2657594b2942194925470636582764274b964b842b886b5b485b26565828652 box30129_2_gram15_run0_eq (box30129_2_gram15_run32_eq)

def box30129_2_gram15 : Tree 12 := .close 47 0x542121707120721070b9b065219492547254b05460737063b062b05290417041502142b8b2654065765421546054658240714051502142b886b564b57195b2657594b2942194925470636582764274b964b842b886b5b485b26565828652
private theorem box30129_2_gram15_checked : box30129_2_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram15_run (by decide +kernel)

def box30129_2_gram13 : Tree 12 := .split 19 0x60323210215431202194b254725442b8b254549142b872a57195a285b265b754915465825491 5 8 (-109520149020720) box30129_2_gram14 box30129_2_gram15
private theorem box30129_2_gram13_checked : box30129_2_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram13_run box30129_2_gram13_left_eq box30129_2_gram13_right_eq box30129_2_gram14_checked box30129_2_gram15_checked

def box30129_2_gram5 : Tree 12 := .split 14 0xb4957594915454919154549191545491915454919154549142959154 2 8 (-166224890194741) box30129_2_gram6 box30129_2_gram13
theorem box30129_2_gram5_checked : box30129_2_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram5_run box30129_2_gram5_left_eq box30129_2_gram5_right_eq box30129_2_gram6_checked box30129_2_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
