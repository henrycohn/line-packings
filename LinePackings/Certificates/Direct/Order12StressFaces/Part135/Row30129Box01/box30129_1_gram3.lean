module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01.Bounds

/-! # Gram checks for row 30129 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_1_gram3_run : box30129_1_gram2_left.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram2_left :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram2_left

private def box30129_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram2_left 0 0 5 8 (-79141623271361) false).map Grid.toRows)
private def box30129_1_gram3_left : Option (Grid 12) := box30129_1_gram3_leftRows.map Grid.ofRows
private theorem box30129_1_gram3_left_eq : splitChild? row30129Orientation.signs box30129_1_gram2_left 0 0 5 8 (-79141623271361) false = box30129_1_gram3_left := by decide +kernel

private def box30129_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram2_left 0 0 5 8 (-79141623271361) true).map Grid.toRows)
private def box30129_1_gram3_right : Option (Grid 12) := box30129_1_gram3_rightRows.map Grid.ofRows
private theorem box30129_1_gram3_right_eq : splitChild? row30129Orientation.signs box30129_1_gram2_left 0 0 5 8 (-79141623271361) true = box30129_1_gram3_right := by decide +kernel

private def box30129_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85))).map Grid.toRows)
private def box30129_1_gram4_run0 : Option (Grid 12) := box30129_1_gram4_run0Rows.map Grid.ofRows
private theorem box30129_1_gram4_run0_eq : (box30129_1_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85)) = box30129_1_gram4_run0 := by decide +kernel

private theorem box30129_1_gram4_run : box30129_1_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85) = box30129_1_gram4_run0 :=
  box30129_1_gram4_run0_eq

private def box30129_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram4_run0 0 0 4 5 (65744366799136) false).map Grid.toRows)
private def box30129_1_gram4_left : Option (Grid 12) := box30129_1_gram4_leftRows.map Grid.ofRows
private theorem box30129_1_gram4_left_eq : splitChild? row30129Orientation.signs box30129_1_gram4_run0 0 0 4 5 (65744366799136) false = box30129_1_gram4_left := by decide +kernel

private def box30129_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram4_run0 0 0 4 5 (65744366799136) true).map Grid.toRows)
private def box30129_1_gram4_right : Option (Grid 12) := box30129_1_gram4_rightRows.map Grid.ofRows
private theorem box30129_1_gram4_right_eq : splitChild? row30129Orientation.signs box30129_1_gram4_run0 0 0 4 5 (65744366799136) true = box30129_1_gram4_right := by decide +kernel

private def box30129_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram4_left.bind (run row30129Orientation.signs 9 0x71957594b495915454919154549142959154))).map Grid.toRows)
private def box30129_1_gram5_run0 : Option (Grid 12) := box30129_1_gram5_run0Rows.map Grid.ofRows
private theorem box30129_1_gram5_run0_eq : (box30129_1_gram4_left.bind (run row30129Orientation.signs 9 0x71957594b495915454919154549142959154)) = box30129_1_gram5_run0 := by decide +kernel

private theorem box30129_1_gram5_run : box30129_1_gram4_left.bind (run row30129Orientation.signs 9 0x71957594b495915454919154549142959154) = box30129_1_gram5_run0 :=
  box30129_1_gram5_run0_eq

private def box30129_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram5_run0 0 0 2 8 (-165516784780698) false).map Grid.toRows)
private def box30129_1_gram5_left : Option (Grid 12) := box30129_1_gram5_leftRows.map Grid.ofRows
private theorem box30129_1_gram5_left_eq : splitChild? row30129Orientation.signs box30129_1_gram5_run0 0 0 2 8 (-165516784780698) false = box30129_1_gram5_left := by decide +kernel

private def box30129_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram5_run0 0 0 2 8 (-165516784780698) true).map Grid.toRows)
private def box30129_1_gram5_right : Option (Grid 12) := box30129_1_gram5_rightRows.map Grid.ofRows
private theorem box30129_1_gram5_right_eq : splitChild? row30129Orientation.signs box30129_1_gram5_run0 0 0 2 8 (-165516784780698) true = box30129_1_gram5_right := by decide +kernel

private def box30129_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram5_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_1_gram6_run0 : Option (Grid 12) := box30129_1_gram6_run0Rows.map Grid.ofRows
private theorem box30129_1_gram6_run0_eq : (box30129_1_gram5_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_1_gram6_run0 := by decide +kernel

private theorem box30129_1_gram6_run : box30129_1_gram5_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_1_gram6_run0 :=
  box30129_1_gram6_run0_eq

private def box30129_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram6_run0 0 0 5 8 (-109204936526827) false).map Grid.toRows)
private def box30129_1_gram6_left : Option (Grid 12) := box30129_1_gram6_leftRows.map Grid.ofRows
private theorem box30129_1_gram6_left_eq : splitChild? row30129Orientation.signs box30129_1_gram6_run0 0 0 5 8 (-109204936526827) false = box30129_1_gram6_left := by decide +kernel

private def box30129_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram6_run0 0 0 5 8 (-109204936526827) true).map Grid.toRows)
private def box30129_1_gram6_right : Option (Grid 12) := box30129_1_gram6_rightRows.map Grid.ofRows
private theorem box30129_1_gram6_right_eq : splitChild? row30129Orientation.signs box30129_1_gram6_run0 0 0 5 8 (-109204936526827) true = box30129_1_gram6_right := by decide +kernel

private def box30129_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram6_left.bind (run row30129Orientation.signs 32 0x72646152645161baa2b8b1a686b5ba85a685b265765465826152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba85b5a8))).map Grid.toRows)
private def box30129_1_gram7_run0 : Option (Grid 12) := box30129_1_gram7_run0Rows.map Grid.ofRows
private theorem box30129_1_gram7_run0_eq : (box30129_1_gram6_left.bind (run row30129Orientation.signs 32 0x72646152645161baa2b8b1a686b5ba85a685b265765465826152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba85b5a8)) = box30129_1_gram7_run0 := by decide +kernel

private def box30129_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram7_run0.bind (run row30129Orientation.signs 8 0x72646152645161baa2b8b1a686b5ba85))).map Grid.toRows)
private def box30129_1_gram7_run32 : Option (Grid 12) := box30129_1_gram7_run32Rows.map Grid.ofRows
private theorem box30129_1_gram7_run32_eq : (box30129_1_gram7_run0.bind (run row30129Orientation.signs 8 0x72646152645161baa2b8b1a686b5ba85)) = box30129_1_gram7_run32 := by decide +kernel

private theorem box30129_1_gram7_run : box30129_1_gram6_left.bind (run row30129Orientation.signs 40 0x72646152645161baa2b8b1a686b5ba85a685b265765465826152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba85b5a8) = box30129_1_gram7_run32 :=
  run_from_eq row30129Orientation.signs 32 8 0x72646152645161baa2b8b1a686b5ba85a685b265765465826152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba85b5a8 box30129_1_gram7_run0_eq (box30129_1_gram7_run32_eq)

private def box30129_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram7_run32 0 0 2 8 (-185021769866539) false).map Grid.toRows)
private def box30129_1_gram7_left : Option (Grid 12) := box30129_1_gram7_leftRows.map Grid.ofRows
private theorem box30129_1_gram7_left_eq : splitChild? row30129Orientation.signs box30129_1_gram7_run32 0 0 2 8 (-185021769866539) false = box30129_1_gram7_left := by decide +kernel

private def box30129_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram7_run32 0 0 2 8 (-185021769866539) true).map Grid.toRows)
private def box30129_1_gram7_right : Option (Grid 12) := box30129_1_gram7_rightRows.map Grid.ofRows
private theorem box30129_1_gram7_right_eq : splitChild? row30129Orientation.signs box30129_1_gram7_run32 0 0 2 8 (-185021769866539) true = box30129_1_gram7_right := by decide +kernel

private def box30129_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram7_left.bind (run row30129Orientation.signs 8 0x615261baa6b865b8a1b5b16565828652))).map Grid.toRows)
private def box30129_1_gram8_run0 : Option (Grid 12) := box30129_1_gram8_run0Rows.map Grid.ofRows
private theorem box30129_1_gram8_run0_eq : (box30129_1_gram7_left.bind (run row30129Orientation.signs 8 0x615261baa6b865b8a1b5b16565828652)) = box30129_1_gram8_run0 := by decide +kernel

private theorem box30129_1_gram8_run : box30129_1_gram7_left.bind (run row30129Orientation.signs 8 0x615261baa6b865b8a1b5b16565828652) = box30129_1_gram8_run0 :=
  box30129_1_gram8_run0_eq

def box30129_1_gram8 : Tree 12 := .close 8 0x615261baa6b865b8a1b5b16565828652
private theorem box30129_1_gram8_checked : box30129_1_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram8_run (by decide +kernel)

private def box30129_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram7_right.bind (run row30129Orientation.signs 31 0x6320321031a721b57195a1657564716460737063a682658261527642a3613120321021baa2b842b8b2a8a6b586b564b5a1b561b572a5a285b265b1656582))).map Grid.toRows)
private def box30129_1_gram9_run0 : Option (Grid 12) := box30129_1_gram9_run0Rows.map Grid.ofRows
private theorem box30129_1_gram9_run0_eq : (box30129_1_gram7_right.bind (run row30129Orientation.signs 31 0x6320321031a721b57195a1657564716460737063a682658261527642a3613120321021baa2b842b8b2a8a6b586b564b5a1b561b572a5a285b265b1656582)) = box30129_1_gram9_run0 := by decide +kernel

private theorem box30129_1_gram9_run : box30129_1_gram7_right.bind (run row30129Orientation.signs 31 0x6320321031a721b57195a1657564716460737063a682658261527642a3613120321021baa2b842b8b2a8a6b586b564b5a1b561b572a5a285b265b1656582) = box30129_1_gram9_run0 :=
  box30129_1_gram9_run0_eq

def box30129_1_gram9 : Tree 12 := .close 31 0x6320321031a721b57195a1657564716460737063a682658261527642a3613120321021baa2b842b8b2a8a6b586b564b5a1b561b572a5a285b265b1656582
private theorem box30129_1_gram9_checked : box30129_1_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram9_run (by decide +kernel)

def box30129_1_gram7 : Tree 12 := .split 40 0x72646152645161baa2b8b1a686b5ba85a685b265765465826152614285ba21baa6b8a2b842b8b2a886b564b572a5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba85b5a8 2 8 (-185021769866539) box30129_1_gram8 box30129_1_gram9
private theorem box30129_1_gram7_checked : box30129_1_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram7_run box30129_1_gram7_left_eq box30129_1_gram7_right_eq box30129_1_gram8_checked box30129_1_gram9_checked

private def box30129_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram6_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652))).map Grid.toRows)
private def box30129_1_gram10_run0 : Option (Grid 12) := box30129_1_gram10_run0Rows.map Grid.ofRows
private theorem box30129_1_gram10_run0_eq : (box30129_1_gram6_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652)) = box30129_1_gram10_run0 := by decide +kernel

private theorem box30129_1_gram10_run : box30129_1_gram6_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652) = box30129_1_gram10_run0 :=
  box30129_1_gram10_run0_eq

def box30129_1_gram10 : Tree 12 := .close 9 0x865265b886b56582865265b886b565828652
private theorem box30129_1_gram10_checked : box30129_1_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram10_run (by decide +kernel)

def box30129_1_gram6 : Tree 12 := .split 2 0x65828652 5 8 (-109204936526827) box30129_1_gram7 box30129_1_gram10
private theorem box30129_1_gram6_checked : box30129_1_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram6_run box30129_1_gram6_left_eq box30129_1_gram6_right_eq box30129_1_gram7_checked box30129_1_gram10_checked

private def box30129_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram5_right.bind (run row30129Orientation.signs 18 0x603232103120b2547254215442b82194b254549142b872a5a285b265b754915465825491))).map Grid.toRows)
private def box30129_1_gram11_run0 : Option (Grid 12) := box30129_1_gram11_run0Rows.map Grid.ofRows
private theorem box30129_1_gram11_run0_eq : (box30129_1_gram5_right.bind (run row30129Orientation.signs 18 0x603232103120b2547254215442b82194b254549142b872a5a285b265b754915465825491)) = box30129_1_gram11_run0 := by decide +kernel

private theorem box30129_1_gram11_run : box30129_1_gram5_right.bind (run row30129Orientation.signs 18 0x603232103120b2547254215442b82194b254549142b872a5a285b265b754915465825491) = box30129_1_gram11_run0 :=
  box30129_1_gram11_run0_eq

private def box30129_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram11_run0 0 0 5 8 (-109204936526827) false).map Grid.toRows)
private def box30129_1_gram11_left : Option (Grid 12) := box30129_1_gram11_leftRows.map Grid.ofRows
private theorem box30129_1_gram11_left_eq : splitChild? row30129Orientation.signs box30129_1_gram11_run0 0 0 5 8 (-109204936526827) false = box30129_1_gram11_left := by decide +kernel

private def box30129_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram11_run0 0 0 5 8 (-109204936526827) true).map Grid.toRows)
private def box30129_1_gram11_right : Option (Grid 12) := box30129_1_gram11_rightRows.map Grid.ofRows
private theorem box30129_1_gram11_right_eq : splitChild? row30129Orientation.signs box30129_1_gram11_run0 0 0 5 8 (-109204936526827) true = box30129_1_gram11_right := by decide +kernel

private def box30129_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram11_left.bind (run row30129Orientation.signs 32 0x6073764270416450721064b540b5b065605470636582b0527642504250b1407140515021723085ba42b886b564b5ba85b185b2657254215470636582b062b052764260325021321042b886b5b265b254725421546582312042b886b564b5b265b1942154658285ba42b886b5b495ba85b26564b8b5a886b5))).map Grid.toRows)
private def box30129_1_gram12_run0 : Option (Grid 12) := box30129_1_gram12_run0Rows.map Grid.ofRows
private theorem box30129_1_gram12_run0_eq : (box30129_1_gram11_left.bind (run row30129Orientation.signs 32 0x6073764270416450721064b540b5b065605470636582b0527642504250b1407140515021723085ba42b886b564b5ba85b185b2657254215470636582b062b052764260325021321042b886b5b265b254725421546582312042b886b564b5b265b1942154658285ba42b886b5b495ba85b26564b8b5a886b5)) = box30129_1_gram12_run0 := by decide +kernel

private def box30129_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram12_run0.bind (run row30129Orientation.signs 28 0x6073764270416450721064b540b5b065605470636582b0527642504250b1407140515021723085ba42b886b564b5ba85b185b26572542154))).map Grid.toRows)
private def box30129_1_gram12_run32 : Option (Grid 12) := box30129_1_gram12_run32Rows.map Grid.ofRows
private theorem box30129_1_gram12_run32_eq : (box30129_1_gram12_run0.bind (run row30129Orientation.signs 28 0x6073764270416450721064b540b5b065605470636582b0527642504250b1407140515021723085ba42b886b564b5ba85b185b26572542154)) = box30129_1_gram12_run32 := by decide +kernel

private theorem box30129_1_gram12_run : box30129_1_gram11_left.bind (run row30129Orientation.signs 60 0x6073764270416450721064b540b5b065605470636582b0527642504250b1407140515021723085ba42b886b564b5ba85b185b2657254215470636582b062b052764260325021321042b886b5b265b254725421546582312042b886b564b5b265b1942154658285ba42b886b5b495ba85b26564b8b5a886b5) = box30129_1_gram12_run32 :=
  run_from_eq row30129Orientation.signs 32 28 0x6073764270416450721064b540b5b065605470636582b0527642504250b1407140515021723085ba42b886b564b5ba85b185b2657254215470636582b062b052764260325021321042b886b5b265b254725421546582312042b886b564b5b265b1942154658285ba42b886b5b495ba85b26564b8b5a886b5 box30129_1_gram12_run0_eq (box30129_1_gram12_run32_eq)

def box30129_1_gram12 : Tree 12 := .close 60 0x6073764270416450721064b540b5b065605470636582b0527642504250b1407140515021723085ba42b886b564b5ba85b185b2657254215470636582b062b052764260325021321042b886b5b265b254725421546582312042b886b564b5b265b1942154658285ba42b886b5b495ba85b26564b8b5a886b5
private theorem box30129_1_gram12_checked : box30129_1_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram12_run (by decide +kernel)

private def box30129_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram11_right.bind (run row30129Orientation.signs 32 0x6073764170416421612061b886b540652194817492546054658286526142504240714051502142b886b564b587a57195b2657594b294b19421949254825470636582764274b964b842b886b5b485b26565828652))).map Grid.toRows)
private def box30129_1_gram13_run0 : Option (Grid 12) := box30129_1_gram13_run0Rows.map Grid.ofRows
private theorem box30129_1_gram13_run0_eq : (box30129_1_gram11_right.bind (run row30129Orientation.signs 32 0x6073764170416421612061b886b540652194817492546054658286526142504240714051502142b886b564b587a57195b2657594b294b19421949254825470636582764274b964b842b886b5b485b26565828652)) = box30129_1_gram13_run0 := by decide +kernel

private def box30129_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram13_run0.bind (run row30129Orientation.signs 10 0x6073764170416421612061b886b5406521948174))).map Grid.toRows)
private def box30129_1_gram13_run32 : Option (Grid 12) := box30129_1_gram13_run32Rows.map Grid.ofRows
private theorem box30129_1_gram13_run32_eq : (box30129_1_gram13_run0.bind (run row30129Orientation.signs 10 0x6073764170416421612061b886b5406521948174)) = box30129_1_gram13_run32 := by decide +kernel

private theorem box30129_1_gram13_run : box30129_1_gram11_right.bind (run row30129Orientation.signs 42 0x6073764170416421612061b886b540652194817492546054658286526142504240714051502142b886b564b587a57195b2657594b294b19421949254825470636582764274b964b842b886b5b485b26565828652) = box30129_1_gram13_run32 :=
  run_from_eq row30129Orientation.signs 32 10 0x6073764170416421612061b886b540652194817492546054658286526142504240714051502142b886b564b587a57195b2657594b294b19421949254825470636582764274b964b842b886b5b485b26565828652 box30129_1_gram13_run0_eq (box30129_1_gram13_run32_eq)

def box30129_1_gram13 : Tree 12 := .close 42 0x6073764170416421612061b886b540652194817492546054658286526142504240714051502142b886b564b587a57195b2657594b294b19421949254825470636582764274b964b842b886b5b485b26565828652
private theorem box30129_1_gram13_checked : box30129_1_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram13_run (by decide +kernel)

def box30129_1_gram11 : Tree 12 := .split 18 0x603232103120b2547254215442b82194b254549142b872a5a285b265b754915465825491 5 8 (-109204936526827) box30129_1_gram12 box30129_1_gram13
private theorem box30129_1_gram11_checked : box30129_1_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram11_run box30129_1_gram11_left_eq box30129_1_gram11_right_eq box30129_1_gram12_checked box30129_1_gram13_checked

def box30129_1_gram5 : Tree 12 := .split 9 0x71957594b495915454919154549142959154 2 8 (-165516784780698) box30129_1_gram6 box30129_1_gram11
private theorem box30129_1_gram5_checked : box30129_1_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram5_run box30129_1_gram5_left_eq box30129_1_gram5_right_eq box30129_1_gram6_checked box30129_1_gram11_checked

private def box30129_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_1_gram14_run0 : Option (Grid 12) := box30129_1_gram14_run0Rows.map Grid.ofRows
private theorem box30129_1_gram14_run0_eq : (box30129_1_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_1_gram14_run0 := by decide +kernel

private theorem box30129_1_gram14_run : box30129_1_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_1_gram14_run0 :=
  box30129_1_gram14_run0_eq

private def box30129_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram14_run0 0 0 2 8 (-165516784780698) false).map Grid.toRows)
private def box30129_1_gram14_left : Option (Grid 12) := box30129_1_gram14_leftRows.map Grid.ofRows
private theorem box30129_1_gram14_left_eq : splitChild? row30129Orientation.signs box30129_1_gram14_run0 0 0 2 8 (-165516784780698) false = box30129_1_gram14_left := by decide +kernel

private def box30129_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram14_run0 0 0 2 8 (-165516784780698) true).map Grid.toRows)
private def box30129_1_gram14_right : Option (Grid 12) := box30129_1_gram14_rightRows.map Grid.ofRows
private theorem box30129_1_gram14_right_eq : splitChild? row30129Orientation.signs box30129_1_gram14_run0 0 0 2 8 (-165516784780698) true = box30129_1_gram14_right := by decide +kernel

private def box30129_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram14_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_1_gram15_run0 : Option (Grid 12) := box30129_1_gram15_run0Rows.map Grid.ofRows
private theorem box30129_1_gram15_run0_eq : (box30129_1_gram14_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_1_gram15_run0 := by decide +kernel

private theorem box30129_1_gram15_run : box30129_1_gram14_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_1_gram15_run0 :=
  box30129_1_gram15_run0_eq

private def box30129_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram15_run0 0 0 5 8 (-109204936526827) false).map Grid.toRows)
private def box30129_1_gram15_left : Option (Grid 12) := box30129_1_gram15_leftRows.map Grid.ofRows
private theorem box30129_1_gram15_left_eq : splitChild? row30129Orientation.signs box30129_1_gram15_run0 0 0 5 8 (-109204936526827) false = box30129_1_gram15_left := by decide +kernel

private def box30129_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram15_run0 0 0 5 8 (-109204936526827) true).map Grid.toRows)
private def box30129_1_gram15_right : Option (Grid 12) := box30129_1_gram15_rightRows.map Grid.ofRows
private theorem box30129_1_gram15_right_eq : splitChild? row30129Orientation.signs box30129_1_gram15_run0 0 0 5 8 (-109204936526827) true = box30129_1_gram15_right := by decide +kernel

private def box30129_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram15_left.bind (run row30129Orientation.signs 30 0xb2656582615221baa6b864b8a2b842b8b2a886b5ba85a685a285b185b2656582865285baa6b586b5ba856582865285ba86b5ba85b1946582b5a8b485))).map Grid.toRows)
private def box30129_1_gram16_run0 : Option (Grid 12) := box30129_1_gram16_run0Rows.map Grid.ofRows
private theorem box30129_1_gram16_run0_eq : (box30129_1_gram15_left.bind (run row30129Orientation.signs 30 0xb2656582615221baa6b864b8a2b842b8b2a886b5ba85a685a285b185b2656582865285baa6b586b5ba856582865285ba86b5ba85b1946582b5a8b485)) = box30129_1_gram16_run0 := by decide +kernel

private theorem box30129_1_gram16_run : box30129_1_gram15_left.bind (run row30129Orientation.signs 30 0xb2656582615221baa6b864b8a2b842b8b2a886b5ba85a685a285b185b2656582865285baa6b586b5ba856582865285ba86b5ba85b1946582b5a8b485) = box30129_1_gram16_run0 :=
  box30129_1_gram16_run0_eq

private def box30129_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram16_run0 0 0 4 5 (88874764824676) false).map Grid.toRows)
private def box30129_1_gram16_left : Option (Grid 12) := box30129_1_gram16_leftRows.map Grid.ofRows
private theorem box30129_1_gram16_left_eq : splitChild? row30129Orientation.signs box30129_1_gram16_run0 0 0 4 5 (88874764824676) false = box30129_1_gram16_left := by decide +kernel

private def box30129_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram16_run0 0 0 4 5 (88874764824676) true).map Grid.toRows)
private def box30129_1_gram16_right : Option (Grid 12) := box30129_1_gram16_rightRows.map Grid.ofRows
private theorem box30129_1_gram16_right_eq : splitChild? row30129Orientation.signs box30129_1_gram16_run0 0 0 4 5 (88874764824676) true = box30129_1_gram16_right := by decide +kernel

private def box30129_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram16_left.bind (run row30129Orientation.signs 16 0x21bab194a1b5b465b16572647654645161bab1a6614221ba64b572a575944251))).map Grid.toRows)
private def box30129_1_gram17_run0 : Option (Grid 12) := box30129_1_gram17_run0Rows.map Grid.ofRows
private theorem box30129_1_gram17_run0_eq : (box30129_1_gram16_left.bind (run row30129Orientation.signs 16 0x21bab194a1b5b465b16572647654645161bab1a6614221ba64b572a575944251)) = box30129_1_gram17_run0 := by decide +kernel

private theorem box30129_1_gram17_run : box30129_1_gram16_left.bind (run row30129Orientation.signs 16 0x21bab194a1b5b465b16572647654645161bab1a6614221ba64b572a575944251) = box30129_1_gram17_run0 :=
  box30129_1_gram17_run0_eq

private def box30129_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram17_run0 0 0 2 8 (-185021769866539) false).map Grid.toRows)
private def box30129_1_gram17_left : Option (Grid 12) := box30129_1_gram17_leftRows.map Grid.ofRows
private theorem box30129_1_gram17_left_eq : splitChild? row30129Orientation.signs box30129_1_gram17_run0 0 0 2 8 (-185021769866539) false = box30129_1_gram17_left := by decide +kernel

private def box30129_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram17_run0 0 0 2 8 (-185021769866539) true).map Grid.toRows)
private def box30129_1_gram17_right : Option (Grid 12) := box30129_1_gram17_rightRows.map Grid.ofRows
private theorem box30129_1_gram17_right_eq : splitChild? row30129Orientation.signs box30129_1_gram17_run0 0 0 2 8 (-185021769866539) true = box30129_1_gram17_right := by decide +kernel

private def box30129_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram17_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652))).map Grid.toRows)
private def box30129_1_gram18_run0 : Option (Grid 12) := box30129_1_gram18_run0Rows.map Grid.ofRows
private theorem box30129_1_gram18_run0_eq : (box30129_1_gram17_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652)) = box30129_1_gram18_run0 := by decide +kernel

private theorem box30129_1_gram18_run : box30129_1_gram17_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652) = box30129_1_gram18_run0 :=
  box30129_1_gram18_run0_eq

def box30129_1_gram18 : Tree 12 := .close 6 0x615261baa6b865b865828652
private theorem box30129_1_gram18_checked : box30129_1_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram18_run (by decide +kernel)

private def box30129_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram17_right.bind (run row30129Orientation.signs 21 0x50646073706340626052764240815061502142b864b561b521b572a5a285b265b1658165756465828052))).map Grid.toRows)
private def box30129_1_gram19_run0 : Option (Grid 12) := box30129_1_gram19_run0Rows.map Grid.ofRows
private theorem box30129_1_gram19_run0_eq : (box30129_1_gram17_right.bind (run row30129Orientation.signs 21 0x50646073706340626052764240815061502142b864b561b521b572a5a285b265b1658165756465828052)) = box30129_1_gram19_run0 := by decide +kernel

private theorem box30129_1_gram19_run : box30129_1_gram17_right.bind (run row30129Orientation.signs 21 0x50646073706340626052764240815061502142b864b561b521b572a5a285b265b1658165756465828052) = box30129_1_gram19_run0 :=
  box30129_1_gram19_run0_eq

def box30129_1_gram19 : Tree 12 := .close 21 0x50646073706340626052764240815061502142b864b561b521b572a5a285b265b1658165756465828052
private theorem box30129_1_gram19_checked : box30129_1_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram19_run (by decide +kernel)

def box30129_1_gram17 : Tree 12 := .split 16 0x21bab194a1b5b465b16572647654645161bab1a6614221ba64b572a575944251 2 8 (-185021769866539) box30129_1_gram18 box30129_1_gram19
private theorem box30129_1_gram17_checked : box30129_1_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram17_run box30129_1_gram17_left_eq box30129_1_gram17_right_eq box30129_1_gram18_checked box30129_1_gram19_checked

private def box30129_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram16_right.bind (run row30129Orientation.signs 8 0x86b161b8b1a681b5b194915461424251))).map Grid.toRows)
private def box30129_1_gram20_run0 : Option (Grid 12) := box30129_1_gram20_run0Rows.map Grid.ofRows
private theorem box30129_1_gram20_run0_eq : (box30129_1_gram16_right.bind (run row30129Orientation.signs 8 0x86b161b8b1a681b5b194915461424251)) = box30129_1_gram20_run0 := by decide +kernel

private theorem box30129_1_gram20_run : box30129_1_gram16_right.bind (run row30129Orientation.signs 8 0x86b161b8b1a681b5b194915461424251) = box30129_1_gram20_run0 :=
  box30129_1_gram20_run0_eq

def box30129_1_gram20 : Tree 12 := .close 8 0x86b161b8b1a681b5b194915461424251
private theorem box30129_1_gram20_checked : box30129_1_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram20_run (by decide +kernel)

def box30129_1_gram16 : Tree 12 := .split 30 0xb2656582615221baa6b864b8a2b842b8b2a886b5ba85a685a285b185b2656582865285baa6b586b5ba856582865285ba86b5ba85b1946582b5a8b485 4 5 (88874764824676) box30129_1_gram17 box30129_1_gram20
private theorem box30129_1_gram16_checked : box30129_1_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram16_run box30129_1_gram16_left_eq box30129_1_gram16_right_eq box30129_1_gram17_checked box30129_1_gram20_checked

private def box30129_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram15_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652))).map Grid.toRows)
private def box30129_1_gram21_run0 : Option (Grid 12) := box30129_1_gram21_run0Rows.map Grid.ofRows
private theorem box30129_1_gram21_run0_eq : (box30129_1_gram15_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652)) = box30129_1_gram21_run0 := by decide +kernel

private theorem box30129_1_gram21_run : box30129_1_gram15_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652) = box30129_1_gram21_run0 :=
  box30129_1_gram21_run0_eq

def box30129_1_gram21 : Tree 12 := .close 9 0x865265b886b56582865265b886b565828652
private theorem box30129_1_gram21_checked : box30129_1_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram21_run (by decide +kernel)

def box30129_1_gram15 : Tree 12 := .split 2 0x65828652 5 8 (-109204936526827) box30129_1_gram16 box30129_1_gram21
private theorem box30129_1_gram15_checked : box30129_1_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram15_run box30129_1_gram15_left_eq box30129_1_gram15_right_eq box30129_1_gram16_checked box30129_1_gram21_checked

private def box30129_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram14_right.bind (run row30129Orientation.signs 2 0xb2656582))).map Grid.toRows)
private def box30129_1_gram22_run0 : Option (Grid 12) := box30129_1_gram22_run0Rows.map Grid.ofRows
private theorem box30129_1_gram22_run0_eq : (box30129_1_gram14_right.bind (run row30129Orientation.signs 2 0xb2656582)) = box30129_1_gram22_run0 := by decide +kernel

private theorem box30129_1_gram22_run : box30129_1_gram14_right.bind (run row30129Orientation.signs 2 0xb2656582) = box30129_1_gram22_run0 :=
  box30129_1_gram22_run0_eq

private def box30129_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram22_run0 0 0 5 8 (-109204936526827) false).map Grid.toRows)
private def box30129_1_gram22_left : Option (Grid 12) := box30129_1_gram22_leftRows.map Grid.ofRows
private theorem box30129_1_gram22_left_eq : splitChild? row30129Orientation.signs box30129_1_gram22_run0 0 0 5 8 (-109204936526827) false = box30129_1_gram22_left := by decide +kernel

private def box30129_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram22_run0 0 0 5 8 (-109204936526827) true).map Grid.toRows)
private def box30129_1_gram22_right : Option (Grid 12) := box30129_1_gram22_rightRows.map Grid.ofRows
private theorem box30129_1_gram22_right_eq : splitChild? row30129Orientation.signs box30129_1_gram22_run0 0 0 5 8 (-109204936526827) true = box30129_1_gram22_right := by decide +kernel

private def box30129_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram22_left.bind (run row30129Orientation.signs 32 0x86b564b5b265b2942194658242b886b5b26565823120321086b5b2942194658242b886b5a285b265658285ba86b572a5ba85658286b56582425185ba64b8a6b586b5ba85b194219485ba42b8b5a8b2a8ba85b485a285))).map Grid.toRows)
private def box30129_1_gram23_run0 : Option (Grid 12) := box30129_1_gram23_run0Rows.map Grid.ofRows
private theorem box30129_1_gram23_run0_eq : (box30129_1_gram22_left.bind (run row30129Orientation.signs 32 0x86b564b5b265b2942194658242b886b5b26565823120321086b5b2942194658242b886b5a285b265658285ba86b572a5ba85658286b56582425185ba64b8a6b586b5ba85b194219485ba42b8b5a8b2a8ba85b485a285)) = box30129_1_gram23_run0 := by decide +kernel

private def box30129_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram23_run0.bind (run row30129Orientation.signs 11 0x86b564b5b265b2942194658242b886b5b26565823120))).map Grid.toRows)
private def box30129_1_gram23_run32 : Option (Grid 12) := box30129_1_gram23_run32Rows.map Grid.ofRows
private theorem box30129_1_gram23_run32_eq : (box30129_1_gram23_run0.bind (run row30129Orientation.signs 11 0x86b564b5b265b2942194658242b886b5b26565823120)) = box30129_1_gram23_run32 := by decide +kernel

private theorem box30129_1_gram23_run : box30129_1_gram22_left.bind (run row30129Orientation.signs 43 0x86b564b5b265b2942194658242b886b5b26565823120321086b5b2942194658242b886b5a285b265658285ba86b572a5ba85658286b56582425185ba64b8a6b586b5ba85b194219485ba42b8b5a8b2a8ba85b485a285) = box30129_1_gram23_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x86b564b5b265b2942194658242b886b5b26565823120321086b5b2942194658242b886b5a285b265658285ba86b572a5ba85658286b56582425185ba64b8a6b586b5ba85b194219485ba42b8b5a8b2a8ba85b485a285 box30129_1_gram23_run0_eq (box30129_1_gram23_run32_eq)

private def box30129_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram23_run32 0 0 4 5 (88874764824676) false).map Grid.toRows)
private def box30129_1_gram23_left : Option (Grid 12) := box30129_1_gram23_leftRows.map Grid.ofRows
private theorem box30129_1_gram23_left_eq : splitChild? row30129Orientation.signs box30129_1_gram23_run32 0 0 4 5 (88874764824676) false = box30129_1_gram23_left := by decide +kernel

private def box30129_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram23_run32 0 0 4 5 (88874764824676) true).map Grid.toRows)
private def box30129_1_gram23_right : Option (Grid 12) := box30129_1_gram23_rightRows.map Grid.ofRows
private theorem box30129_1_gram23_right_eq : splitChild? row30129Orientation.signs box30129_1_gram23_run32 0 0 4 5 (88874764824676) true = box30129_1_gram23_right := by decide +kernel

private def box30129_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram23_left.bind (run row30129Orientation.signs 32 0x50b660b5b0655074b0546073706340626052405276426542504250b1645172306120321061b5b06540657254605470636582b0624062b05260524052504250b1405150213120321061ba42b886b564b5a685b265759476542154b1a26582b062b05261426032425150213210))).map Grid.toRows)
private def box30129_1_gram24_run0 : Option (Grid 12) := box30129_1_gram24_run0Rows.map Grid.ofRows
private theorem box30129_1_gram24_run0_eq : (box30129_1_gram23_left.bind (run row30129Orientation.signs 32 0x50b660b5b0655074b0546073706340626052405276426542504250b1645172306120321061b5b06540657254605470636582b0624062b05260524052504250b1405150213120321061ba42b886b564b5a685b265759476542154b1a26582b062b05261426032425150213210)) = box30129_1_gram24_run0 := by decide +kernel

private def box30129_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram24_run0.bind (run row30129Orientation.signs 22 0x50b660b5b0655074b0546073706340626052405276426542504250b1645172306120321061b5b06540657254))).map Grid.toRows)
private def box30129_1_gram24_run32 : Option (Grid 12) := box30129_1_gram24_run32Rows.map Grid.ofRows
private theorem box30129_1_gram24_run32_eq : (box30129_1_gram24_run0.bind (run row30129Orientation.signs 22 0x50b660b5b0655074b0546073706340626052405276426542504250b1645172306120321061b5b06540657254)) = box30129_1_gram24_run32 := by decide +kernel

private theorem box30129_1_gram24_run : box30129_1_gram23_left.bind (run row30129Orientation.signs 54 0x50b660b5b0655074b0546073706340626052405276426542504250b1645172306120321061b5b06540657254605470636582b0624062b05260524052504250b1405150213120321061ba42b886b564b5a685b265759476542154b1a26582b062b05261426032425150213210) = box30129_1_gram24_run32 :=
  run_from_eq row30129Orientation.signs 32 22 0x50b660b5b0655074b0546073706340626052405276426542504250b1645172306120321061b5b06540657254605470636582b0624062b05260524052504250b1405150213120321061ba42b886b564b5a685b265759476542154b1a26582b062b05261426032425150213210 box30129_1_gram24_run0_eq (box30129_1_gram24_run32_eq)

def box30129_1_gram24 : Tree 12 := .close 54 0x50b660b5b0655074b0546073706340626052405276426542504250b1645172306120321061b5b06540657254605470636582b0624062b05260524052504250b1405150213120321061ba42b886b564b5a685b265759476542154b1a26582b062b05261426032425150213210
private theorem box30129_1_gram24_checked : box30129_1_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram24_run (by decide +kernel)

private def box30129_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram23_right.bind (run row30129Orientation.signs 14 0x65b4b5646542645161b864b581b5b485b1949154b1a2615261424251))).map Grid.toRows)
private def box30129_1_gram25_run0 : Option (Grid 12) := box30129_1_gram25_run0Rows.map Grid.ofRows
private theorem box30129_1_gram25_run0_eq : (box30129_1_gram23_right.bind (run row30129Orientation.signs 14 0x65b4b5646542645161b864b581b5b485b1949154b1a2615261424251)) = box30129_1_gram25_run0 := by decide +kernel

private theorem box30129_1_gram25_run : box30129_1_gram23_right.bind (run row30129Orientation.signs 14 0x65b4b5646542645161b864b581b5b485b1949154b1a2615261424251) = box30129_1_gram25_run0 :=
  box30129_1_gram25_run0_eq

def box30129_1_gram25 : Tree 12 := .close 14 0x65b4b5646542645161b864b581b5b485b1949154b1a2615261424251
private theorem box30129_1_gram25_checked : box30129_1_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram25_run (by decide +kernel)

def box30129_1_gram23 : Tree 12 := .split 43 0x86b564b5b265b2942194658242b886b5b26565823120321086b5b2942194658242b886b5a285b265658285ba86b572a5ba85658286b56582425185ba64b8a6b586b5ba85b194219485ba42b8b5a8b2a8ba85b485a285 4 5 (88874764824676) box30129_1_gram24 box30129_1_gram25
private theorem box30129_1_gram23_checked : box30129_1_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram23_run box30129_1_gram23_left_eq box30129_1_gram23_right_eq box30129_1_gram24_checked box30129_1_gram25_checked

private def box30129_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram22_right.bind (run row30129Orientation.signs 19 0x615286b5b265658286b521946582a6b864b842b8a6b586b5ba85b285a285b185b26565828652))).map Grid.toRows)
private def box30129_1_gram26_run0 : Option (Grid 12) := box30129_1_gram26_run0Rows.map Grid.ofRows
private theorem box30129_1_gram26_run0_eq : (box30129_1_gram22_right.bind (run row30129Orientation.signs 19 0x615286b5b265658286b521946582a6b864b842b8a6b586b5ba85b285a285b185b26565828652)) = box30129_1_gram26_run0 := by decide +kernel

private theorem box30129_1_gram26_run : box30129_1_gram22_right.bind (run row30129Orientation.signs 19 0x615286b5b265658286b521946582a6b864b842b8a6b586b5ba85b285a285b185b26565828652) = box30129_1_gram26_run0 :=
  box30129_1_gram26_run0_eq

private def box30129_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram26_run0 0 0 4 5 (88874764824676) false).map Grid.toRows)
private def box30129_1_gram26_left : Option (Grid 12) := box30129_1_gram26_leftRows.map Grid.ofRows
private theorem box30129_1_gram26_left_eq : splitChild? row30129Orientation.signs box30129_1_gram26_run0 0 0 4 5 (88874764824676) false = box30129_1_gram26_left := by decide +kernel

private def box30129_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram26_run0 0 0 4 5 (88874764824676) true).map Grid.toRows)
private def box30129_1_gram26_right : Option (Grid 12) := box30129_1_gram26_rightRows.map Grid.ofRows
private theorem box30129_1_gram26_right_eq : splitChild? row30129Orientation.signs box30129_1_gram26_run0 0 0 4 5 (88874764824676) true = box30129_1_gram26_right := by decide +kernel

private def box30129_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram26_left.bind (run row30129Orientation.signs 16 0x72307063603232107654614250213120321064b5648575949854915421544251))).map Grid.toRows)
private def box30129_1_gram27_run0 : Option (Grid 12) := box30129_1_gram27_run0Rows.map Grid.ofRows
private theorem box30129_1_gram27_run0_eq : (box30129_1_gram26_left.bind (run row30129Orientation.signs 16 0x72307063603232107654614250213120321064b5648575949854915421544251)) = box30129_1_gram27_run0 := by decide +kernel

private theorem box30129_1_gram27_run : box30129_1_gram26_left.bind (run row30129Orientation.signs 16 0x72307063603232107654614250213120321064b5648575949854915421544251) = box30129_1_gram27_run0 :=
  box30129_1_gram27_run0_eq

private def box30129_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram27_run0 0 0 2 8 (-146011799694857) false).map Grid.toRows)
private def box30129_1_gram27_left : Option (Grid 12) := box30129_1_gram27_leftRows.map Grid.ofRows
private theorem box30129_1_gram27_left_eq : splitChild? row30129Orientation.signs box30129_1_gram27_run0 0 0 2 8 (-146011799694857) false = box30129_1_gram27_left := by decide +kernel

private def box30129_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram27_run0 0 0 2 8 (-146011799694857) true).map Grid.toRows)
private def box30129_1_gram27_right : Option (Grid 12) := box30129_1_gram27_rightRows.map Grid.ofRows
private theorem box30129_1_gram27_right_eq : splitChild? row30129Orientation.signs box30129_1_gram27_run0 0 0 2 8 (-146011799694857) true = box30129_1_gram27_right := by decide +kernel

private def box30129_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram27_left.bind (run row30129Orientation.signs 31 0x602121707120721072a57195218575648164615460547063406261527642645161baa6b864b842b886b572a5a6856485b285a28560856582806286528052))).map Grid.toRows)
private def box30129_1_gram28_run0 : Option (Grid 12) := box30129_1_gram28_run0Rows.map Grid.ofRows
private theorem box30129_1_gram28_run0_eq : (box30129_1_gram27_left.bind (run row30129Orientation.signs 31 0x602121707120721072a57195218575648164615460547063406261527642645161baa6b864b842b886b572a5a6856485b285a28560856582806286528052)) = box30129_1_gram28_run0 := by decide +kernel

private theorem box30129_1_gram28_run : box30129_1_gram27_left.bind (run row30129Orientation.signs 31 0x602121707120721072a57195218575648164615460547063406261527642645161baa6b864b842b886b572a5a6856485b285a28560856582806286528052) = box30129_1_gram28_run0 :=
  box30129_1_gram28_run0_eq

def box30129_1_gram28 : Tree 12 := .close 31 0x602121707120721072a57195218575648164615460547063406261527642645161baa6b864b842b886b572a5a6856485b285a28560856582806286528052
private theorem box30129_1_gram28_checked : box30129_1_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram28_run (by decide +kernel)

private def box30129_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram27_right.bind (run row30129Orientation.signs 32 0x607360b2b062b05260527642645170415021712061b864b572a57195a285b265b19481942194b2847564726492547063649296826582b4824062605298428542614242b8b49886b564b56495b285b265765464929682658281529842))).map Grid.toRows)
private def box30129_1_gram29_run0 : Option (Grid 12) := box30129_1_gram29_run0Rows.map Grid.ofRows
private theorem box30129_1_gram29_run0_eq : (box30129_1_gram27_right.bind (run row30129Orientation.signs 32 0x607360b2b062b05260527642645170415021712061b864b572a57195a285b265b19481942194b2847564726492547063649296826582b4824062605298428542614242b8b49886b564b56495b285b265765464929682658281529842)) = box30129_1_gram29_run0 := by decide +kernel

private def box30129_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram29_run0.bind (run row30129Orientation.signs 14 0x607360b2b062b05260527642645170415021712061b864b572a57195))).map Grid.toRows)
private def box30129_1_gram29_run32 : Option (Grid 12) := box30129_1_gram29_run32Rows.map Grid.ofRows
private theorem box30129_1_gram29_run32_eq : (box30129_1_gram29_run0.bind (run row30129Orientation.signs 14 0x607360b2b062b05260527642645170415021712061b864b572a57195)) = box30129_1_gram29_run32 := by decide +kernel

private theorem box30129_1_gram29_run : box30129_1_gram27_right.bind (run row30129Orientation.signs 46 0x607360b2b062b05260527642645170415021712061b864b572a57195a285b265b19481942194b2847564726492547063649296826582b4824062605298428542614242b8b49886b564b56495b285b265765464929682658281529842) = box30129_1_gram29_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0x607360b2b062b05260527642645170415021712061b864b572a57195a285b265b19481942194b2847564726492547063649296826582b4824062605298428542614242b8b49886b564b56495b285b265765464929682658281529842 box30129_1_gram29_run0_eq (box30129_1_gram29_run32_eq)

def box30129_1_gram29 : Tree 12 := .close 46 0x607360b2b062b05260527642645170415021712061b864b572a57195a285b265b19481942194b2847564726492547063649296826582b4824062605298428542614242b8b49886b564b56495b285b265765464929682658281529842
private theorem box30129_1_gram29_checked : box30129_1_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram29_run (by decide +kernel)

def box30129_1_gram27 : Tree 12 := .split 16 0x72307063603232107654614250213120321064b5648575949854915421544251 2 8 (-146011799694857) box30129_1_gram28 box30129_1_gram29
private theorem box30129_1_gram27_checked : box30129_1_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram27_run box30129_1_gram27_left_eq box30129_1_gram27_right_eq box30129_1_gram28_checked box30129_1_gram29_checked

private def box30129_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram26_right.bind (run row30129Orientation.signs 30 0xb564b46265426451612061ba6054b1a2406261425021a26521946054a6b14051502142b8b294b19421946142504242b864b5a685b485648591544251))).map Grid.toRows)
private def box30129_1_gram30_run0 : Option (Grid 12) := box30129_1_gram30_run0Rows.map Grid.ofRows
private theorem box30129_1_gram30_run0_eq : (box30129_1_gram26_right.bind (run row30129Orientation.signs 30 0xb564b46265426451612061ba6054b1a2406261425021a26521946054a6b14051502142b8b294b19421946142504242b864b5a685b485648591544251)) = box30129_1_gram30_run0 := by decide +kernel

private theorem box30129_1_gram30_run : box30129_1_gram26_right.bind (run row30129Orientation.signs 30 0xb564b46265426451612061ba6054b1a2406261425021a26521946054a6b14051502142b8b294b19421946142504242b864b5a685b485648591544251) = box30129_1_gram30_run0 :=
  box30129_1_gram30_run0_eq

def box30129_1_gram30 : Tree 12 := .close 30 0xb564b46265426451612061ba6054b1a2406261425021a26521946054a6b14051502142b8b294b19421946142504242b864b5a685b485648591544251
private theorem box30129_1_gram30_checked : box30129_1_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram30_run (by decide +kernel)

def box30129_1_gram26 : Tree 12 := .split 19 0x615286b5b265658286b521946582a6b864b842b8a6b586b5ba85b285a285b185b26565828652 4 5 (88874764824676) box30129_1_gram27 box30129_1_gram30
private theorem box30129_1_gram26_checked : box30129_1_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram26_run box30129_1_gram26_left_eq box30129_1_gram26_right_eq box30129_1_gram27_checked box30129_1_gram30_checked

def box30129_1_gram22 : Tree 12 := .split 2 0xb2656582 5 8 (-109204936526827) box30129_1_gram23 box30129_1_gram26
private theorem box30129_1_gram22_checked : box30129_1_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram22_run box30129_1_gram22_left_eq box30129_1_gram22_right_eq box30129_1_gram23_checked box30129_1_gram26_checked

def box30129_1_gram14 : Tree 12 := .split 3 0xb194b4859154 2 8 (-165516784780698) box30129_1_gram15 box30129_1_gram22
private theorem box30129_1_gram14_checked : box30129_1_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram14_run box30129_1_gram14_left_eq box30129_1_gram14_right_eq box30129_1_gram15_checked box30129_1_gram22_checked

def box30129_1_gram4 : Tree 12 := .split 4 0x85baba8585baba85 4 5 (65744366799136) box30129_1_gram5 box30129_1_gram14
private theorem box30129_1_gram4_checked : box30129_1_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram4_run box30129_1_gram4_left_eq box30129_1_gram4_right_eq box30129_1_gram5_checked box30129_1_gram14_checked

private def box30129_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram3_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_1_gram31_run0 : Option (Grid 12) := box30129_1_gram31_run0Rows.map Grid.ofRows
private theorem box30129_1_gram31_run0_eq : (box30129_1_gram3_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_1_gram31_run0 := by decide +kernel

private theorem box30129_1_gram31_run : box30129_1_gram3_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_1_gram31_run0 :=
  box30129_1_gram31_run0_eq

private def box30129_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram31_run0 0 0 4 5 (65744366799136) false).map Grid.toRows)
private def box30129_1_gram31_left : Option (Grid 12) := box30129_1_gram31_leftRows.map Grid.ofRows
private theorem box30129_1_gram31_left_eq : splitChild? row30129Orientation.signs box30129_1_gram31_run0 0 0 4 5 (65744366799136) false = box30129_1_gram31_left := by decide +kernel

private def box30129_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram31_run0 0 0 4 5 (65744366799136) true).map Grid.toRows)
private def box30129_1_gram31_right : Option (Grid 12) := box30129_1_gram31_rightRows.map Grid.ofRows
private theorem box30129_1_gram31_right_eq : splitChild? row30129Orientation.signs box30129_1_gram31_run0 0 0 4 5 (65744366799136) true = box30129_1_gram31_right := by decide +kernel

private def box30129_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram31_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754))).map Grid.toRows)
private def box30129_1_gram32_run0 : Option (Grid 12) := box30129_1_gram32_run0Rows.map Grid.ofRows
private theorem box30129_1_gram32_run0_eq : (box30129_1_gram31_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754)) = box30129_1_gram32_run0 := by decide +kernel

private theorem box30129_1_gram32_run : box30129_1_gram31_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754) = box30129_1_gram32_run0 :=
  box30129_1_gram32_run0_eq

def box30129_1_gram32 : Tree 12 := .close 9 0xb874b754875474b954b9b495b4857594b754
private theorem box30129_1_gram32_checked : box30129_1_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram32_run (by decide +kernel)

private theorem box30129_1_gram33_run : box30129_1_gram31_right.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram31_right :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram31_right

private def box30129_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram31_right 0 0 2 8 (-165516784780698) false).map Grid.toRows)
private def box30129_1_gram33_left : Option (Grid 12) := box30129_1_gram33_leftRows.map Grid.ofRows
private theorem box30129_1_gram33_left_eq : splitChild? row30129Orientation.signs box30129_1_gram31_right 0 0 2 8 (-165516784780698) false = box30129_1_gram33_left := by decide +kernel

private def box30129_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram31_right 0 0 2 8 (-165516784780698) true).map Grid.toRows)
private def box30129_1_gram33_right : Option (Grid 12) := box30129_1_gram33_rightRows.map Grid.ofRows
private theorem box30129_1_gram33_right_eq : splitChild? row30129Orientation.signs box30129_1_gram31_right 0 0 2 8 (-165516784780698) true = box30129_1_gram33_right := by decide +kernel

private def box30129_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram33_left.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_1_gram34_run0 : Option (Grid 12) := box30129_1_gram34_run0Rows.map Grid.ofRows
private theorem box30129_1_gram34_run0_eq : (box30129_1_gram33_left.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_1_gram34_run0 := by decide +kernel

private theorem box30129_1_gram34_run : box30129_1_gram33_left.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_1_gram34_run0 :=
  box30129_1_gram34_run0_eq

def box30129_1_gram34 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_1_gram34_checked : box30129_1_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram34_run (by decide +kernel)

private def box30129_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram33_right.bind (run row30129Orientation.signs 9 0x865265b88562865286b56582856286b56582))).map Grid.toRows)
private def box30129_1_gram35_run0 : Option (Grid 12) := box30129_1_gram35_run0Rows.map Grid.ofRows
private theorem box30129_1_gram35_run0_eq : (box30129_1_gram33_right.bind (run row30129Orientation.signs 9 0x865265b88562865286b56582856286b56582)) = box30129_1_gram35_run0 := by decide +kernel

private theorem box30129_1_gram35_run : box30129_1_gram33_right.bind (run row30129Orientation.signs 9 0x865265b88562865286b56582856286b56582) = box30129_1_gram35_run0 :=
  box30129_1_gram35_run0_eq

def box30129_1_gram35 : Tree 12 := .close 9 0x865265b88562865286b56582856286b56582
private theorem box30129_1_gram35_checked : box30129_1_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram35_run (by decide +kernel)

def box30129_1_gram33 : Tree 12 := .split 0 0x0 2 8 (-165516784780698) box30129_1_gram34 box30129_1_gram35
private theorem box30129_1_gram33_checked : box30129_1_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram33_run box30129_1_gram33_left_eq box30129_1_gram33_right_eq box30129_1_gram34_checked box30129_1_gram35_checked

def box30129_1_gram31 : Tree 12 := .split 1 0x8652 4 5 (65744366799136) box30129_1_gram32 box30129_1_gram33
private theorem box30129_1_gram31_checked : box30129_1_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram31_run box30129_1_gram31_left_eq box30129_1_gram31_right_eq box30129_1_gram32_checked box30129_1_gram33_checked

def box30129_1_gram3 : Tree 12 := .split 0 0x0 5 8 (-79141623271361) box30129_1_gram4 box30129_1_gram31
theorem box30129_1_gram3_checked : box30129_1_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram3_run box30129_1_gram3_left_eq box30129_1_gram3_right_eq box30129_1_gram4_checked box30129_1_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
