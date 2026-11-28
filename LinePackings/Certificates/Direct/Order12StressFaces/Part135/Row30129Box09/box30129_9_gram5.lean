module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

/-! # Gram checks for row 30129 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram4_left.bind (run row30129Orientation.signs 8 0x91545491915454919154549142959154))).map Grid.toRows)
private def box30129_9_gram5_run0 : Option (Grid 12) := box30129_9_gram5_run0Rows.map Grid.ofRows
private theorem box30129_9_gram5_run0_eq : (box30129_9_gram4_left.bind (run row30129Orientation.signs 8 0x91545491915454919154549142959154)) = box30129_9_gram5_run0 := by decide +kernel

private theorem box30129_9_gram5_run : box30129_9_gram4_left.bind (run row30129Orientation.signs 8 0x91545491915454919154549142959154) = box30129_9_gram5_run0 :=
  box30129_9_gram5_run0_eq

private def box30129_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram5_run0 0 0 2 8 (-171375553287005) false).map Grid.toRows)
private def box30129_9_gram5_left : Option (Grid 12) := box30129_9_gram5_leftRows.map Grid.ofRows
private theorem box30129_9_gram5_left_eq : splitChild? row30129Orientation.signs box30129_9_gram5_run0 0 0 2 8 (-171375553287005) false = box30129_9_gram5_left := by decide +kernel

private def box30129_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram5_run0 0 0 2 8 (-171375553287005) true).map Grid.toRows)
private def box30129_9_gram5_right : Option (Grid 12) := box30129_9_gram5_rightRows.map Grid.ofRows
private theorem box30129_9_gram5_right_eq : splitChild? row30129Orientation.signs box30129_9_gram5_run0 0 0 2 8 (-171375553287005) true = box30129_9_gram5_right := by decide +kernel

private def box30129_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram5_left.bind (run row30129Orientation.signs 4 0xb495549191545491))).map Grid.toRows)
private def box30129_9_gram6_run0 : Option (Grid 12) := box30129_9_gram6_run0Rows.map Grid.ofRows
private theorem box30129_9_gram6_run0_eq : (box30129_9_gram5_left.bind (run row30129Orientation.signs 4 0xb495549191545491)) = box30129_9_gram6_run0 := by decide +kernel

private theorem box30129_9_gram6_run : box30129_9_gram5_left.bind (run row30129Orientation.signs 4 0xb495549191545491) = box30129_9_gram6_run0 :=
  box30129_9_gram6_run0_eq

private def box30129_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram6_run0 0 0 5 8 (-111497408321091) false).map Grid.toRows)
private def box30129_9_gram6_left : Option (Grid 12) := box30129_9_gram6_leftRows.map Grid.ofRows
private theorem box30129_9_gram6_left_eq : splitChild? row30129Orientation.signs box30129_9_gram6_run0 0 0 5 8 (-111497408321091) false = box30129_9_gram6_left := by decide +kernel

private def box30129_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram6_run0 0 0 5 8 (-111497408321091) true).map Grid.toRows)
private def box30129_9_gram6_right : Option (Grid 12) := box30129_9_gram6_rightRows.map Grid.ofRows
private theorem box30129_9_gram6_right_eq : splitChild? row30129Orientation.signs box30129_9_gram6_run0 0 0 5 8 (-111497408321091) true = box30129_9_gram6_right := by decide +kernel

private def box30129_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram6_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061645171206120721061baa6b8a6b564b5a0b5605470636582b06240628652b052a05260a1a0815081408185ba61ba42b8765460546152a052805240815021a6b586b564b5a1b581b521b572a5ba85a285b265658285ba21baa6b864b8a2b886b5a1b5b265658286528052b2a886b57195ba85a2857594b19485bab495ba856582865285bab5a8ba85b185))).map Grid.toRows)
private def box30129_9_gram7_run0 : Option (Grid 12) := box30129_9_gram7_run0Rows.map Grid.ofRows
private theorem box30129_9_gram7_run0_eq : (box30129_9_gram6_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061645171206120721061baa6b8a6b564b5a0b5605470636582b06240628652b052a05260a1a0815081408185ba61ba42b8765460546152a052805240815021a6b586b564b5a1b581b521b572a5ba85a285b265658285ba21baa6b864b8a2b886b5a1b5b265658286528052b2a886b57195ba85a2857594b19485bab495ba856582865285bab5a8ba85b185)) = box30129_9_gram7_run0 := by decide +kernel

private def box30129_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram7_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061645171206120721061baa6b8a6b564b5a0b5605470636582b06240628652b052a05260a1a0815081408185ba61ba42b8765460546152a052805240815021a6b586b564b5a1b581b521b5))).map Grid.toRows)
private def box30129_9_gram7_run32 : Option (Grid 12) := box30129_9_gram7_run32Rows.map Grid.ofRows
private theorem box30129_9_gram7_run32_eq : (box30129_9_gram7_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061645171206120721061baa6b8a6b564b5a0b5605470636582b06240628652b052a05260a1a0815081408185ba61ba42b8765460546152a052805240815021a6b586b564b5a1b581b521b5)) = box30129_9_gram7_run32 := by decide +kernel

private def box30129_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram7_run32.bind (run row30129Orientation.signs 11 0x6073764270a160a1a071a061645171206120721061ba))).map Grid.toRows)
private def box30129_9_gram7_run64 : Option (Grid 12) := box30129_9_gram7_run64Rows.map Grid.ofRows
private theorem box30129_9_gram7_run64_eq : (box30129_9_gram7_run32.bind (run row30129Orientation.signs 11 0x6073764270a160a1a071a061645171206120721061ba)) = box30129_9_gram7_run64 := by decide +kernel

private theorem box30129_9_gram7_run : box30129_9_gram6_left.bind (run row30129Orientation.signs 75 0x6073764270a160a1a071a061645171206120721061baa6b8a6b564b5a0b5605470636582b06240628652b052a05260a1a0815081408185ba61ba42b8765460546152a052805240815021a6b586b564b5a1b581b521b572a5ba85a285b265658285ba21baa6b864b8a2b886b5a1b5b265658286528052b2a886b57195ba85a2857594b19485bab495ba856582865285bab5a8ba85b185) = box30129_9_gram7_run64 :=
  run_from_eq row30129Orientation.signs 32 43 0x6073764270a160a1a071a061645171206120721061baa6b8a6b564b5a0b5605470636582b06240628652b052a05260a1a0815081408185ba61ba42b8765460546152a052805240815021a6b586b564b5a1b581b521b572a5ba85a285b265658285ba21baa6b864b8a2b886b5a1b5b265658286528052b2a886b57195ba85a2857594b19485bab495ba856582865285bab5a8ba85b185 box30129_9_gram7_run0_eq (run_from_eq row30129Orientation.signs 32 11 0x6073764270a160a1a071a061645171206120721061baa6b8a6b564b5a0b5605470636582b06240628652b052a05260a1a0815081408185ba61ba42b8765460546152a052805240815021a6b586b564b5a1b581b521b5 box30129_9_gram7_run32_eq (box30129_9_gram7_run64_eq))

def box30129_9_gram7 : Tree 12 := .close 75 0x6073764270a160a1a071a061645171206120721061baa6b8a6b564b5a0b5605470636582b06240628652b052a05260a1a0815081408185ba61ba42b8765460546152a052805240815021a6b586b564b5a1b581b521b572a5ba85a285b265658285ba21baa6b864b8a2b886b5a1b5b265658286528052b2a886b57195ba85a2857594b19485bab495ba856582865285bab5a8ba85b185
private theorem box30129_9_gram7_checked : box30129_9_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram7_run (by decide +kernel)

private def box30129_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram6_right.bind (run row30129Orientation.signs 3 0xba8565828652))).map Grid.toRows)
private def box30129_9_gram8_run0 : Option (Grid 12) := box30129_9_gram8_run0Rows.map Grid.ofRows
private theorem box30129_9_gram8_run0_eq : (box30129_9_gram6_right.bind (run row30129Orientation.signs 3 0xba8565828652)) = box30129_9_gram8_run0 := by decide +kernel

private theorem box30129_9_gram8_run : box30129_9_gram6_right.bind (run row30129Orientation.signs 3 0xba8565828652) = box30129_9_gram8_run0 :=
  box30129_9_gram8_run0_eq

private def box30129_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram8_run0 0 0 2 8 (-189428897747423) false).map Grid.toRows)
private def box30129_9_gram8_left : Option (Grid 12) := box30129_9_gram8_leftRows.map Grid.ofRows
private theorem box30129_9_gram8_left_eq : splitChild? row30129Orientation.signs box30129_9_gram8_run0 0 0 2 8 (-189428897747423) false = box30129_9_gram8_left := by decide +kernel

private def box30129_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram8_run0 0 0 2 8 (-189428897747423) true).map Grid.toRows)
private def box30129_9_gram8_right : Option (Grid 12) := box30129_9_gram8_rightRows.map Grid.ofRows
private theorem box30129_9_gram8_right_eq : splitChild? row30129Orientation.signs box30129_9_gram8_run0 0 0 2 8 (-189428897747423) true = box30129_9_gram8_right := by decide +kernel

private def box30129_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram8_left.bind (run row30129Orientation.signs 13 0x865265b8b5a886b565828562865286b56582856286b565828652))).map Grid.toRows)
private def box30129_9_gram9_run0 : Option (Grid 12) := box30129_9_gram9_run0Rows.map Grid.ofRows
private theorem box30129_9_gram9_run0_eq : (box30129_9_gram8_left.bind (run row30129Orientation.signs 13 0x865265b8b5a886b565828562865286b56582856286b565828652)) = box30129_9_gram9_run0 := by decide +kernel

private theorem box30129_9_gram9_run : box30129_9_gram8_left.bind (run row30129Orientation.signs 13 0x865265b8b5a886b565828562865286b56582856286b565828652) = box30129_9_gram9_run0 :=
  box30129_9_gram9_run0_eq

def box30129_9_gram9 : Tree 12 := .close 13 0x865265b8b5a886b565828562865286b56582856286b565828652
private theorem box30129_9_gram9_checked : box30129_9_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram9_run (by decide +kernel)

private def box30129_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram8_right.bind (run row30129Orientation.signs 32 0x61baa6b864b874a8b1a686b5a685b465a46575a4b19465828652615286b5a4652194a18465828652a6b864b842a8648786b5a685a4658764765465828652a6b864b886b5a68564856582865286b565828652a6b586b5a2856582))).map Grid.toRows)
private def box30129_9_gram10_run0 : Option (Grid 12) := box30129_9_gram10_run0Rows.map Grid.ofRows
private theorem box30129_9_gram10_run0_eq : (box30129_9_gram8_right.bind (run row30129Orientation.signs 32 0x61baa6b864b874a8b1a686b5a685b465a46575a4b19465828652615286b5a4652194a18465828652a6b864b842a8648786b5a685a4658764765465828652a6b864b886b5a68564856582865286b565828652a6b586b5a2856582)) = box30129_9_gram10_run0 := by decide +kernel

private def box30129_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram10_run0.bind (run row30129Orientation.signs 13 0x61baa6b864b874a8b1a686b5a685b465a46575a4b19465828652))).map Grid.toRows)
private def box30129_9_gram10_run32 : Option (Grid 12) := box30129_9_gram10_run32Rows.map Grid.ofRows
private theorem box30129_9_gram10_run32_eq : (box30129_9_gram10_run0.bind (run row30129Orientation.signs 13 0x61baa6b864b874a8b1a686b5a685b465a46575a4b19465828652)) = box30129_9_gram10_run32 := by decide +kernel

private theorem box30129_9_gram10_run : box30129_9_gram8_right.bind (run row30129Orientation.signs 45 0x61baa6b864b874a8b1a686b5a685b465a46575a4b19465828652615286b5a4652194a18465828652a6b864b842a8648786b5a685a4658764765465828652a6b864b886b5a68564856582865286b565828652a6b586b5a2856582) = box30129_9_gram10_run32 :=
  run_from_eq row30129Orientation.signs 32 13 0x61baa6b864b874a8b1a686b5a685b465a46575a4b19465828652615286b5a4652194a18465828652a6b864b842a8648786b5a685a4658764765465828652a6b864b886b5a68564856582865286b565828652a6b586b5a2856582 box30129_9_gram10_run0_eq (box30129_9_gram10_run32_eq)

private def box30129_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram10_run32 0 0 5 8 (-97851727768929) false).map Grid.toRows)
private def box30129_9_gram10_left : Option (Grid 12) := box30129_9_gram10_leftRows.map Grid.ofRows
private theorem box30129_9_gram10_left_eq : splitChild? row30129Orientation.signs box30129_9_gram10_run32 0 0 5 8 (-97851727768929) false = box30129_9_gram10_left := by decide +kernel

private def box30129_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram10_run32 0 0 5 8 (-97851727768929) true).map Grid.toRows)
private def box30129_9_gram10_right : Option (Grid 12) := box30129_9_gram10_rightRows.map Grid.ofRows
private theorem box30129_9_gram10_right_eq : splitChild? row30129Orientation.signs box30129_9_gram10_run32 0 0 5 8 (-97851727768929) true = box30129_9_gram10_right := by decide +kernel

private def box30129_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram10_left.bind (run row30129Orientation.signs 32 0x50646054607350828062406260527642408150616451502161baa6b864b8b4a874a842a886b572a5ba85a465a16575a4b19481949864215460736582865261528052b49164b8a2b8b5a8b4a842a8b1a6b28686b5ba85a685a285a465b194a1847654658296516451))).map Grid.toRows)
private def box30129_9_gram11_run0 : Option (Grid 12) := box30129_9_gram11_run0Rows.map Grid.ofRows
private theorem box30129_9_gram11_run0_eq : (box30129_9_gram10_left.bind (run row30129Orientation.signs 32 0x50646054607350828062406260527642408150616451502161baa6b864b8b4a874a842a886b572a5ba85a465a16575a4b19481949864215460736582865261528052b49164b8a2b8b5a8b4a842a8b1a6b28686b5ba85a685a285a465b194a1847654658296516451)) = box30129_9_gram11_run0 := by decide +kernel

private def box30129_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram11_run0.bind (run row30129Orientation.signs 20 0x50646054607350828062406260527642408150616451502161baa6b864b8b4a874a842a886b572a5))).map Grid.toRows)
private def box30129_9_gram11_run32 : Option (Grid 12) := box30129_9_gram11_run32Rows.map Grid.ofRows
private theorem box30129_9_gram11_run32_eq : (box30129_9_gram11_run0.bind (run row30129Orientation.signs 20 0x50646054607350828062406260527642408150616451502161baa6b864b8b4a874a842a886b572a5)) = box30129_9_gram11_run32 := by decide +kernel

private theorem box30129_9_gram11_run : box30129_9_gram10_left.bind (run row30129Orientation.signs 52 0x50646054607350828062406260527642408150616451502161baa6b864b8b4a874a842a886b572a5ba85a465a16575a4b19481949864215460736582865261528052b49164b8a2b8b5a8b4a842a8b1a6b28686b5ba85a685a285a465b194a1847654658296516451) = box30129_9_gram11_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0x50646054607350828062406260527642408150616451502161baa6b864b8b4a874a842a886b572a5ba85a465a16575a4b19481949864215460736582865261528052b49164b8a2b8b5a8b4a842a8b1a6b28686b5ba85a685a285a465b194a1847654658296516451 box30129_9_gram11_run0_eq (box30129_9_gram11_run32_eq)

def box30129_9_gram11 : Tree 12 := .close 52 0x50646054607350828062406260527642408150616451502161baa6b864b8b4a874a842a886b572a5ba85a465a16575a4b19481949864215460736582865261528052b49164b8a2b8b5a8b4a842a8b1a6b28686b5ba85a685a285a465b194a1847654658296516451
private theorem box30129_9_gram11_checked : box30129_9_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram11_run (by decide +kernel)

private def box30129_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram10_right.bind (run row30129Orientation.signs 7 0x51b9b1a6b58686b5ba8565828652))).map Grid.toRows)
private def box30129_9_gram12_run0 : Option (Grid 12) := box30129_9_gram12_run0Rows.map Grid.ofRows
private theorem box30129_9_gram12_run0_eq : (box30129_9_gram10_right.bind (run row30129Orientation.signs 7 0x51b9b1a6b58686b5ba8565828652)) = box30129_9_gram12_run0 := by decide +kernel

private theorem box30129_9_gram12_run : box30129_9_gram10_right.bind (run row30129Orientation.signs 7 0x51b9b1a6b58686b5ba8565828652) = box30129_9_gram12_run0 :=
  box30129_9_gram12_run0_eq

def box30129_9_gram12 : Tree 12 := .close 7 0x51b9b1a6b58686b5ba8565828652
private theorem box30129_9_gram12_checked : box30129_9_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram12_run (by decide +kernel)

def box30129_9_gram10 : Tree 12 := .split 45 0x61baa6b864b874a8b1a686b5a685b465a46575a4b19465828652615286b5a4652194a18465828652a6b864b842a8648786b5a685a4658764765465828652a6b864b886b5a68564856582865286b565828652a6b586b5a2856582 5 8 (-97851727768929) box30129_9_gram11 box30129_9_gram12
private theorem box30129_9_gram10_checked : box30129_9_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram10_run box30129_9_gram10_left_eq box30129_9_gram10_right_eq box30129_9_gram11_checked box30129_9_gram12_checked

def box30129_9_gram8 : Tree 12 := .split 3 0xba8565828652 2 8 (-189428897747423) box30129_9_gram9 box30129_9_gram10
private theorem box30129_9_gram8_checked : box30129_9_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram8_run box30129_9_gram8_left_eq box30129_9_gram8_right_eq box30129_9_gram9_checked box30129_9_gram10_checked

def box30129_9_gram6 : Tree 12 := .split 4 0xb495549191545491 5 8 (-111497408321091) box30129_9_gram7 box30129_9_gram8
private theorem box30129_9_gram6_checked : box30129_9_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram6_run box30129_9_gram6_left_eq box30129_9_gram6_right_eq box30129_9_gram7_checked box30129_9_gram8_checked

private def box30129_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram5_right.bind (run row30129Orientation.signs 12 0x54919154549171957594b194985491545491b49591545491))).map Grid.toRows)
private def box30129_9_gram13_run0 : Option (Grid 12) := box30129_9_gram13_run0Rows.map Grid.ofRows
private theorem box30129_9_gram13_run0_eq : (box30129_9_gram5_right.bind (run row30129Orientation.signs 12 0x54919154549171957594b194985491545491b49591545491)) = box30129_9_gram13_run0 := by decide +kernel

private theorem box30129_9_gram13_run : box30129_9_gram5_right.bind (run row30129Orientation.signs 12 0x54919154549171957594b194985491545491b49591545491) = box30129_9_gram13_run0 :=
  box30129_9_gram13_run0_eq

private def box30129_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram13_run0 0 0 5 8 (-111497408321091) false).map Grid.toRows)
private def box30129_9_gram13_left : Option (Grid 12) := box30129_9_gram13_leftRows.map Grid.ofRows
private theorem box30129_9_gram13_left_eq : splitChild? row30129Orientation.signs box30129_9_gram13_run0 0 0 5 8 (-111497408321091) false = box30129_9_gram13_left := by decide +kernel

private def box30129_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram13_run0 0 0 5 8 (-111497408321091) true).map Grid.toRows)
private def box30129_9_gram13_right : Option (Grid 12) := box30129_9_gram13_rightRows.map Grid.ofRows
private theorem box30129_9_gram13_right_eq : splitChild? row30129Orientation.signs box30129_9_gram13_run0 0 0 5 8 (-111497408321091) true = box30129_9_gram13_right := by decide +kernel

private def box30129_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram13_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264b254725460737063406261527642654260326451321042b864b521b572a5a285b26572647654b2547254615265426451317085ba61ba42b864b5a1b57195ba85b2657594b19461526542614285ba74b964b842b8a6b586b564b5b7a5b495ba85b2652194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_9_gram14_run0 : Option (Grid 12) := box30129_9_gram14_run0Rows.map Grid.ofRows
private theorem box30129_9_gram14_run0_eq : (box30129_9_gram13_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264b254725460737063406261527642654260326451321042b864b521b572a5a285b26572647654b2547254615265426451317085ba61ba42b864b5a1b57195ba85b2657594b19461526542614285ba74b964b842b8a6b586b564b5b7a5b495ba85b2652194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185)) = box30129_9_gram14_run0 := by decide +kernel

private def box30129_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram14_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264b254725460737063406261527642654260326451321042b864b521b572a5a285b26572647654b2547254615265426451317085ba61ba42b864b5a1b57195ba85))).map Grid.toRows)
private def box30129_9_gram14_run32 : Option (Grid 12) := box30129_9_gram14_run32Rows.map Grid.ofRows
private theorem box30129_9_gram14_run32_eq : (box30129_9_gram14_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264b254725460737063406261527642654260326451321042b864b521b572a5a285b26572647654b2547254615265426451317085ba61ba42b864b5a1b57195ba85)) = box30129_9_gram14_run32 := by decide +kernel

private def box30129_9_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram14_run32.bind (run row30129Orientation.signs 24 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264))).map Grid.toRows)
private def box30129_9_gram14_run64 : Option (Grid 12) := box30129_9_gram14_run64Rows.map Grid.ofRows
private theorem box30129_9_gram14_run64_eq : (box30129_9_gram14_run32.bind (run row30129Orientation.signs 24 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264)) = box30129_9_gram14_run64 := by decide +kernel

private theorem box30129_9_gram14_run : box30129_9_gram13_left.bind (run row30129Orientation.signs 88 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264b254725460737063406261527642654260326451321042b864b521b572a5a285b26572647654b2547254615265426451317085ba61ba42b864b5a1b57195ba85b2657594b19461526542614285ba74b964b842b8a6b586b564b5b7a5b495ba85b2652194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185) = box30129_9_gram14_run64 :=
  run_from_eq row30129Orientation.signs 32 56 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264b254725460737063406261527642654260326451321042b864b521b572a5a285b26572647654b2547254615265426451317085ba61ba42b864b5a1b57195ba85b2657594b19461526542614285ba74b964b842b8a6b586b564b5b7a5b495ba85b2652194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185 box30129_9_gram14_run0_eq (run_from_eq row30129Orientation.signs 32 24 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264b254725460737063406261527642654260326451321042b864b521b572a5a285b26572647654b2547254615265426451317085ba61ba42b864b5a1b57195ba85 box30129_9_gram14_run32_eq (box30129_9_gram14_run64_eq))

def box30129_9_gram14 : Tree 12 := .close 88 0x6021217071206120721061b521b5b2657254605460737063605276426542407150616451504142b864b561b5b2657264b254725460737063406261527642654260326451321042b864b521b572a5a285b26572647654b2547254615265426451317085ba61ba42b864b5a1b57195ba85b2657594b19461526542614285ba74b964b842b8a6b586b564b5b7a5b495ba85b2652194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185
private theorem box30129_9_gram14_checked : box30129_9_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram14_run (by decide +kernel)

private def box30129_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram13_right.bind (run row30129Orientation.signs 9 0x219464b842b886b5ba85b285b26565828652))).map Grid.toRows)
private def box30129_9_gram15_run0 : Option (Grid 12) := box30129_9_gram15_run0Rows.map Grid.ofRows
private theorem box30129_9_gram15_run0_eq : (box30129_9_gram13_right.bind (run row30129Orientation.signs 9 0x219464b842b886b5ba85b285b26565828652)) = box30129_9_gram15_run0 := by decide +kernel

private theorem box30129_9_gram15_run : box30129_9_gram13_right.bind (run row30129Orientation.signs 9 0x219464b842b886b5ba85b285b26565828652) = box30129_9_gram15_run0 :=
  box30129_9_gram15_run0_eq

private def box30129_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram15_run0 0 0 2 8 (-153322208826587) false).map Grid.toRows)
private def box30129_9_gram15_left : Option (Grid 12) := box30129_9_gram15_leftRows.map Grid.ofRows
private theorem box30129_9_gram15_left_eq : splitChild? row30129Orientation.signs box30129_9_gram15_run0 0 0 2 8 (-153322208826587) false = box30129_9_gram15_left := by decide +kernel

private def box30129_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram15_run0 0 0 2 8 (-153322208826587) true).map Grid.toRows)
private def box30129_9_gram15_right : Option (Grid 12) := box30129_9_gram15_rightRows.map Grid.ofRows
private theorem box30129_9_gram15_right_eq : splitChild? row30129Orientation.signs box30129_9_gram15_run0 0 0 2 8 (-153322208826587) true = box30129_9_gram15_right := by decide +kernel

private def box30129_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram15_left.bind (run row30129Orientation.signs 32 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a05240816451904150415021a6b8765492547254215460546073406286528152615280526032408164515021321042b886b564b5a685b4657264a95476542154658281526152805264515021317061ba42a8b1a686b564b5a4856485a465b26521546582865261526142a6b886b564b564852194a6826582b2a886b5a285428565828652))).map Grid.toRows)
private def box30129_9_gram16_run0 : Option (Grid 12) := box30129_9_gram16_run0Rows.map Grid.ofRows
private theorem box30129_9_gram16_run0_eq : (box30129_9_gram15_left.bind (run row30129Orientation.signs 32 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a05240816451904150415021a6b8765492547254215460546073406286528152615280526032408164515021321042b886b564b5a685b4657264a95476542154658281526152805264515021317061ba42a8b1a686b564b5a4856485a465b26521546582865261526142a6b886b564b564852194a6826582b2a886b5a285428565828652)) = box30129_9_gram16_run0 := by decide +kernel

private def box30129_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram16_run0.bind (run row30129Orientation.signs 32 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a05240816451904150415021a6b8765492547254215460546073406286528152615280526032408164515021321042b886b564b5a685b4657264a9547654215465828152))).map Grid.toRows)
private def box30129_9_gram16_run32 : Option (Grid 12) := box30129_9_gram16_run32Rows.map Grid.ofRows
private theorem box30129_9_gram16_run32_eq : (box30129_9_gram16_run0.bind (run row30129Orientation.signs 32 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a05240816451904150415021a6b8765492547254215460546073406286528152615280526032408164515021321042b886b564b5a685b4657264a9547654215465828152)) = box30129_9_gram16_run32 := by decide +kernel

private def box30129_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram16_run32.bind (run row30129Orientation.signs 25 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a0524081))).map Grid.toRows)
private def box30129_9_gram16_run64 : Option (Grid 12) := box30129_9_gram16_run64Rows.map Grid.ofRows
private theorem box30129_9_gram16_run64_eq : (box30129_9_gram16_run32.bind (run row30129Orientation.signs 25 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a0524081)) = box30129_9_gram16_run64 := by decide +kernel

private theorem box30129_9_gram16_run : box30129_9_gram15_left.bind (run row30129Orientation.signs 89 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a05240816451904150415021a6b8765492547254215460546073406286528152615280526032408164515021321042b886b564b5a685b4657264a95476542154658281526152805264515021317061ba42a8b1a686b564b5a4856485a465b26521546582865261526142a6b886b564b564852194a6826582b2a886b5a285428565828652) = box30129_9_gram16_run64 :=
  run_from_eq row30129Orientation.signs 32 57 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a05240816451904150415021a6b8765492547254215460546073406286528152615280526032408164515021321042b886b564b5a685b4657264a95476542154658281526152805264515021317061ba42a8b1a686b564b5a4856485a465b26521546582865261526142a6b886b564b564852194a6826582b2a886b5a285428565828652 box30129_9_gram16_run0_eq (run_from_eq row30129Orientation.signs 32 25 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a05240816451904150415021a6b8765492547254215460546073406286528152615280526032408164515021321042b886b564b5a685b4657264a9547654215465828152 box30129_9_gram16_run32_eq (box30129_9_gram16_run64_eq))

def box30129_9_gram16 : Tree 12 := .close 89 0x6073604260a1a0714071645170417120721042b864b561b5a685b465a165b1947063a09240626152605465824062a05240816451904150415021a6b8765492547254215460546073406286528152615280526032408164515021321042b886b564b5a685b4657264a95476542154658281526152805264515021317061ba42a8b1a686b564b5a4856485a465b26521546582865261526142a6b886b564b564852194a6826582b2a886b5a285428565828652
private theorem box30129_9_gram16_checked : box30129_9_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram16_run (by decide +kernel)

private def box30129_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram15_right.bind (run row30129Orientation.signs 32 0x60546073764250424071704150416450712072107254706365824062605276425021721042b886b564b56495b265b294219492547254706396826582605298427642502142b8b49886b564b56485b265b2949254725421546582984242b8b2a886b572a5a285b2656582))).map Grid.toRows)
private def box30129_9_gram17_run0 : Option (Grid 12) := box30129_9_gram17_run0Rows.map Grid.ofRows
private theorem box30129_9_gram17_run0_eq : (box30129_9_gram15_right.bind (run row30129Orientation.signs 32 0x60546073764250424071704150416450712072107254706365824062605276425021721042b886b564b56495b265b294219492547254706396826582605298427642502142b8b49886b564b56485b265b2949254725421546582984242b8b2a886b572a5a285b2656582)) = box30129_9_gram17_run0 := by decide +kernel

private def box30129_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram17_run0.bind (run row30129Orientation.signs 21 0x60546073764250424071704150416450712072107254706365824062605276425021721042b886b564b5))).map Grid.toRows)
private def box30129_9_gram17_run32 : Option (Grid 12) := box30129_9_gram17_run32Rows.map Grid.ofRows
private theorem box30129_9_gram17_run32_eq : (box30129_9_gram17_run0.bind (run row30129Orientation.signs 21 0x60546073764250424071704150416450712072107254706365824062605276425021721042b886b564b5)) = box30129_9_gram17_run32 := by decide +kernel

private theorem box30129_9_gram17_run : box30129_9_gram15_right.bind (run row30129Orientation.signs 53 0x60546073764250424071704150416450712072107254706365824062605276425021721042b886b564b56495b265b294219492547254706396826582605298427642502142b8b49886b564b56485b265b2949254725421546582984242b8b2a886b572a5a285b2656582) = box30129_9_gram17_run32 :=
  run_from_eq row30129Orientation.signs 32 21 0x60546073764250424071704150416450712072107254706365824062605276425021721042b886b564b56495b265b294219492547254706396826582605298427642502142b8b49886b564b56485b265b2949254725421546582984242b8b2a886b572a5a285b2656582 box30129_9_gram17_run0_eq (box30129_9_gram17_run32_eq)

def box30129_9_gram17 : Tree 12 := .close 53 0x60546073764250424071704150416450712072107254706365824062605276425021721042b886b564b56495b265b294219492547254706396826582605298427642502142b8b49886b564b56485b265b2949254725421546582984242b8b2a886b572a5a285b2656582
private theorem box30129_9_gram17_checked : box30129_9_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram17_run (by decide +kernel)

def box30129_9_gram15 : Tree 12 := .split 9 0x219464b842b886b5ba85b285b26565828652 2 8 (-153322208826587) box30129_9_gram16 box30129_9_gram17
private theorem box30129_9_gram15_checked : box30129_9_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram15_run box30129_9_gram15_left_eq box30129_9_gram15_right_eq box30129_9_gram16_checked box30129_9_gram17_checked

def box30129_9_gram13 : Tree 12 := .split 12 0x54919154549171957594b194985491545491b49591545491 5 8 (-111497408321091) box30129_9_gram14 box30129_9_gram15
private theorem box30129_9_gram13_checked : box30129_9_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram13_run box30129_9_gram13_left_eq box30129_9_gram13_right_eq box30129_9_gram14_checked box30129_9_gram15_checked

def box30129_9_gram5 : Tree 12 := .split 8 0x91545491915454919154549142959154 2 8 (-171375553287005) box30129_9_gram6 box30129_9_gram13
theorem box30129_9_gram5_checked : box30129_9_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram5_run box30129_9_gram5_left_eq box30129_9_gram5_right_eq box30129_9_gram6_checked box30129_9_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
