module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram4_left.bind (run row30129Orientation.signs 2 0x42959154))).map Grid.toRows)
private def box30129_13_gram5_run0 : Option (Grid 12) := box30129_13_gram5_run0Rows.map Grid.ofRows
private theorem box30129_13_gram5_run0_eq : (box30129_13_gram4_left.bind (run row30129Orientation.signs 2 0x42959154)) = box30129_13_gram5_run0 := by decide +kernel

private theorem box30129_13_gram5_run : box30129_13_gram4_left.bind (run row30129Orientation.signs 2 0x42959154) = box30129_13_gram5_run0 :=
  box30129_13_gram5_run0_eq

private def box30129_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram5_run0 0 0 2 8 (-174481804124896) false).map Grid.toRows)
private def box30129_13_gram5_left : Option (Grid 12) := box30129_13_gram5_leftRows.map Grid.ofRows
private theorem box30129_13_gram5_left_eq : splitChild? row30129Orientation.signs box30129_13_gram5_run0 0 0 2 8 (-174481804124896) false = box30129_13_gram5_left := by decide +kernel

private def box30129_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram5_run0 0 0 2 8 (-174481804124896) true).map Grid.toRows)
private def box30129_13_gram5_right : Option (Grid 12) := box30129_13_gram5_rightRows.map Grid.ofRows
private theorem box30129_13_gram5_right_eq : splitChild? row30129Orientation.signs box30129_13_gram5_run0 0 0 2 8 (-174481804124896) true = box30129_13_gram5_right := by decide +kernel

private def box30129_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram5_left.bind (run row30129Orientation.signs 11 0x54919154549191545491b48591545491915486525491))).map Grid.toRows)
private def box30129_13_gram6_run0 : Option (Grid 12) := box30129_13_gram6_run0Rows.map Grid.ofRows
private theorem box30129_13_gram6_run0_eq : (box30129_13_gram5_left.bind (run row30129Orientation.signs 11 0x54919154549191545491b48591545491915486525491)) = box30129_13_gram6_run0 := by decide +kernel

private theorem box30129_13_gram6_run : box30129_13_gram5_left.bind (run row30129Orientation.signs 11 0x54919154549191545491b48591545491915486525491) = box30129_13_gram6_run0 :=
  box30129_13_gram6_run0_eq

private def box30129_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram6_run0 0 0 5 8 (-112154747085334) false).map Grid.toRows)
private def box30129_13_gram6_left : Option (Grid 12) := box30129_13_gram6_leftRows.map Grid.ofRows
private theorem box30129_13_gram6_left_eq : splitChild? row30129Orientation.signs box30129_13_gram6_run0 0 0 5 8 (-112154747085334) false = box30129_13_gram6_left := by decide +kernel

private def box30129_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram6_run0 0 0 5 8 (-112154747085334) true).map Grid.toRows)
private def box30129_13_gram6_right : Option (Grid 12) := box30129_13_gram6_rightRows.map Grid.ofRows
private theorem box30129_13_gram6_right_eq : splitChild? row30129Orientation.signs box30129_13_gram6_run0 0 0 5 8 (-112154747085334) true = box30129_13_gram6_right := by decide +kernel

private def box30129_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram6_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a28542852185b26575947063a09265828652764260a1a0819051a94185ba61ba21ba74b9a6b864b8a2b842b8b2a8a6b586b5a4b564b5a1b581b572a5ba85a2854285b2657594b7546054658286526152a0525081408185ba21ba74b9a2b886b564b581b5b7a5ba85a285b265b194b75465828652805285ba64b8b5a8ba85b485b185))).map Grid.toRows)
private def box30129_13_gram7_run0 : Option (Grid 12) := box30129_13_gram7_run0Rows.map Grid.ofRows
private theorem box30129_13_gram7_run0_eq : (box30129_13_gram6_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a28542852185b26575947063a09265828652764260a1a0819051a94185ba61ba21ba74b9a6b864b8a2b842b8b2a8a6b586b5a4b564b5a1b581b572a5ba85a2854285b2657594b7546054658286526152a0525081408185ba21ba74b9a2b886b564b581b5b7a5ba85a285b265b194b75465828652805285ba64b8b5a8ba85b485b185)) = box30129_13_gram7_run0 := by decide +kernel

private def box30129_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram7_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a28542852185b26575947063a09265828652764260a1a0819051a94185ba61ba21ba74b9a6b864b8a2b842b8b2a8a6b586b5a4b564b5a1b581b572a5ba85a2854285))).map Grid.toRows)
private def box30129_13_gram7_run32 : Option (Grid 12) := box30129_13_gram7_run32Rows.map Grid.ofRows
private theorem box30129_13_gram7_run32_eq : (box30129_13_gram7_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a28542852185b26575947063a09265828652764260a1a0819051a94185ba61ba21ba74b9a6b864b8a2b842b8b2a8a6b586b5a4b564b5a1b581b572a5ba85a2854285)) = box30129_13_gram7_run32 := by decide +kernel

private def box30129_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram7_run32.bind (run row30129Orientation.signs 21 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a285))).map Grid.toRows)
private def box30129_13_gram7_run64 : Option (Grid 12) := box30129_13_gram7_run64Rows.map Grid.ofRows
private theorem box30129_13_gram7_run64_eq : (box30129_13_gram7_run32.bind (run row30129Orientation.signs 21 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a285)) = box30129_13_gram7_run64 := by decide +kernel

private theorem box30129_13_gram7_run : box30129_13_gram6_left.bind (run row30129Orientation.signs 85 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a28542852185b26575947063a09265828652764260a1a0819051a94185ba61ba21ba74b9a6b864b8a2b842b8b2a8a6b586b5a4b564b5a1b581b572a5ba85a2854285b2657594b7546054658286526152a0525081408185ba21ba74b9a2b886b564b581b5b7a5ba85a285b265b194b75465828652805285ba64b8b5a8ba85b485b185) = box30129_13_gram7_run64 :=
  run_from_eq row30129Orientation.signs 32 53 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a28542852185b26575947063a09265828652764260a1a0819051a94185ba61ba21ba74b9a6b864b8a2b842b8b2a8a6b586b5a4b564b5a1b581b572a5ba85a2854285b2657594b7546054658286526152a0525081408185ba21ba74b9a2b886b564b581b5b7a5ba85a285b265b194b75465828652805285ba64b8b5a8ba85b485b185 box30129_13_gram7_run0_eq (run_from_eq row30129Orientation.signs 32 21 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a28542852185b26575947063a09265828652764260a1a0819051a94185ba61ba21ba74b9a6b864b8a2b842b8b2a8a6b586b5a4b564b5a1b581b572a5ba85a2854285 box30129_13_gram7_run32_eq (box30129_13_gram7_run64_eq))

def box30129_13_gram7 : Tree 12 := .close 85 0x6073764270a160a1a071a0616451425171206120721061baa6b8a6b564b5a1b521b572a57195ba85a28542852185b26575947063a09265828652764260a1a0819051a94185ba61ba21ba74b9a6b864b8a2b842b8b2a8a6b586b5a4b564b5a1b581b572a5ba85a2854285b2657594b7546054658286526152a0525081408185ba21ba74b9a2b886b564b581b5b7a5ba85a285b265b194b75465828652805285ba64b8b5a8ba85b485b185
private theorem box30129_13_gram7_checked : box30129_13_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram7_run (by decide +kernel)

private def box30129_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram6_right.bind (run row30129Orientation.signs 1 0x64b8))).map Grid.toRows)
private def box30129_13_gram8_run0 : Option (Grid 12) := box30129_13_gram8_run0Rows.map Grid.ofRows
private theorem box30129_13_gram8_run0_eq : (box30129_13_gram6_right.bind (run row30129Orientation.signs 1 0x64b8)) = box30129_13_gram8_run0 := by decide +kernel

private theorem box30129_13_gram8_run : box30129_13_gram6_right.bind (run row30129Orientation.signs 1 0x64b8) = box30129_13_gram8_run0 :=
  box30129_13_gram8_run0_eq

private def box30129_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram8_run0 0 0 2 8 (-191720894980235) false).map Grid.toRows)
private def box30129_13_gram8_left : Option (Grid 12) := box30129_13_gram8_leftRows.map Grid.ofRows
private theorem box30129_13_gram8_left_eq : splitChild? row30129Orientation.signs box30129_13_gram8_run0 0 0 2 8 (-191720894980235) false = box30129_13_gram8_left := by decide +kernel

private def box30129_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram8_run0 0 0 2 8 (-191720894980235) true).map Grid.toRows)
private def box30129_13_gram8_right : Option (Grid 12) := box30129_13_gram8_rightRows.map Grid.ofRows
private theorem box30129_13_gram8_right_eq : splitChild? row30129Orientation.signs box30129_13_gram8_run0 0 0 2 8 (-191720894980235) true = box30129_13_gram8_right := by decide +kernel

private def box30129_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram8_left.bind (run row30129Orientation.signs 8 0x86b5658286b565828652658286526582))).map Grid.toRows)
private def box30129_13_gram9_run0 : Option (Grid 12) := box30129_13_gram9_run0Rows.map Grid.ofRows
private theorem box30129_13_gram9_run0_eq : (box30129_13_gram8_left.bind (run row30129Orientation.signs 8 0x86b5658286b565828652658286526582)) = box30129_13_gram9_run0 := by decide +kernel

private theorem box30129_13_gram9_run : box30129_13_gram8_left.bind (run row30129Orientation.signs 8 0x86b5658286b565828652658286526582) = box30129_13_gram9_run0 :=
  box30129_13_gram9_run0_eq

private def box30129_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram9_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram9_left : Option (Grid 12) := box30129_13_gram9_leftRows.map Grid.ofRows
private theorem box30129_13_gram9_left_eq : splitChild? row30129Orientation.signs box30129_13_gram9_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram9_left := by decide +kernel

private def box30129_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram9_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram9_right : Option (Grid 12) := box30129_13_gram9_rightRows.map Grid.ofRows
private theorem box30129_13_gram9_right_eq : splitChild? row30129Orientation.signs box30129_13_gram9_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram9_right := by decide +kernel

private def box30129_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram9_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652))).map Grid.toRows)
private def box30129_13_gram10_run0 : Option (Grid 12) := box30129_13_gram10_run0Rows.map Grid.ofRows
private theorem box30129_13_gram10_run0_eq : (box30129_13_gram9_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652)) = box30129_13_gram10_run0 := by decide +kernel

private theorem box30129_13_gram10_run : box30129_13_gram9_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652) = box30129_13_gram10_run0 :=
  box30129_13_gram10_run0_eq

def box30129_13_gram10 : Tree 12 := .close 6 0x865265b8b5a886b565828652
private theorem box30129_13_gram10_checked : box30129_13_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram10_run (by decide +kernel)

private def box30129_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram9_right.bind (run row30129Orientation.signs 3 0x865265b886b5))).map Grid.toRows)
private def box30129_13_gram11_run0 : Option (Grid 12) := box30129_13_gram11_run0Rows.map Grid.ofRows
private theorem box30129_13_gram11_run0_eq : (box30129_13_gram9_right.bind (run row30129Orientation.signs 3 0x865265b886b5)) = box30129_13_gram11_run0 := by decide +kernel

private theorem box30129_13_gram11_run : box30129_13_gram9_right.bind (run row30129Orientation.signs 3 0x865265b886b5) = box30129_13_gram11_run0 :=
  box30129_13_gram11_run0_eq

def box30129_13_gram11 : Tree 12 := .close 3 0x865265b886b5
private theorem box30129_13_gram11_checked : box30129_13_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram11_run (by decide +kernel)

def box30129_13_gram9 : Tree 12 := .split 8 0x86b5658286b565828652658286526582 5 8 (-99360185795851) box30129_13_gram10 box30129_13_gram11
private theorem box30129_13_gram9_checked : box30129_13_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram9_run box30129_13_gram9_left_eq box30129_13_gram9_right_eq box30129_13_gram10_checked box30129_13_gram11_checked

private def box30129_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram8_right.bind (run row30129Orientation.signs 28 0x86b5658286b56582865286b5658286b56582a465a6b886b564b5a6852194a05290515041a68265828652408142b8b2a8a285b26565828052))).map Grid.toRows)
private def box30129_13_gram12_run0 : Option (Grid 12) := box30129_13_gram12_run0Rows.map Grid.ofRows
private theorem box30129_13_gram12_run0_eq : (box30129_13_gram8_right.bind (run row30129Orientation.signs 28 0x86b5658286b56582865286b5658286b56582a465a6b886b564b5a6852194a05290515041a68265828652408142b8b2a8a285b26565828052)) = box30129_13_gram12_run0 := by decide +kernel

private theorem box30129_13_gram12_run : box30129_13_gram8_right.bind (run row30129Orientation.signs 28 0x86b5658286b56582865286b5658286b56582a465a6b886b564b5a6852194a05290515041a68265828652408142b8b2a8a285b26565828052) = box30129_13_gram12_run0 :=
  box30129_13_gram12_run0_eq

private def box30129_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram12_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram12_left : Option (Grid 12) := box30129_13_gram12_leftRows.map Grid.ofRows
private theorem box30129_13_gram12_left_eq : splitChild? row30129Orientation.signs box30129_13_gram12_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram12_left := by decide +kernel

private def box30129_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram12_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram12_right : Option (Grid 12) := box30129_13_gram12_rightRows.map Grid.ofRows
private theorem box30129_13_gram12_right_eq : splitChild? row30129Orientation.signs box30129_13_gram12_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram12_right := by decide +kernel

private def box30129_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram12_left.bind (run row30129Orientation.signs 32 0x2170721072a5719575a4215470636051504161baa465a16560a476846073a092a682658286526152764240819051504161baa6b864b8a2b842b8b286a6b586b581b572a5ba85648575a4b1942194a954658286526142408142b8b5a874a8b2a886b564b5b485a485a285b18521858154658286528052))).map Grid.toRows)
private def box30129_13_gram13_run0 : Option (Grid 12) := box30129_13_gram13_run0Rows.map Grid.ofRows
private theorem box30129_13_gram13_run0_eq : (box30129_13_gram12_left.bind (run row30129Orientation.signs 32 0x2170721072a5719575a4215470636051504161baa465a16560a476846073a092a682658286526152764240819051504161baa6b864b8a2b842b8b286a6b586b581b572a5ba85648575a4b1942194a954658286526142408142b8b5a874a8b2a886b564b5b485a485a285b18521858154658286528052)) = box30129_13_gram13_run0 := by decide +kernel

private def box30129_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram13_run0.bind (run row30129Orientation.signs 27 0x2170721072a5719575a4215470636051504161baa465a16560a476846073a092a682658286526152764240819051504161baa6b864b8))).map Grid.toRows)
private def box30129_13_gram13_run32 : Option (Grid 12) := box30129_13_gram13_run32Rows.map Grid.ofRows
private theorem box30129_13_gram13_run32_eq : (box30129_13_gram13_run0.bind (run row30129Orientation.signs 27 0x2170721072a5719575a4215470636051504161baa465a16560a476846073a092a682658286526152764240819051504161baa6b864b8)) = box30129_13_gram13_run32 := by decide +kernel

private theorem box30129_13_gram13_run : box30129_13_gram12_left.bind (run row30129Orientation.signs 59 0x2170721072a5719575a4215470636051504161baa465a16560a476846073a092a682658286526152764240819051504161baa6b864b8a2b842b8b286a6b586b581b572a5ba85648575a4b1942194a954658286526142408142b8b5a874a8b2a886b564b5b485a485a285b18521858154658286528052) = box30129_13_gram13_run32 :=
  run_from_eq row30129Orientation.signs 32 27 0x2170721072a5719575a4215470636051504161baa465a16560a476846073a092a682658286526152764240819051504161baa6b864b8a2b842b8b286a6b586b581b572a5ba85648575a4b1942194a954658286526142408142b8b5a874a8b2a886b564b5b485a485a285b18521858154658286528052 box30129_13_gram13_run0_eq (box30129_13_gram13_run32_eq)

def box30129_13_gram13 : Tree 12 := .close 59 0x2170721072a5719575a4215470636051504161baa465a16560a476846073a092a682658286526152764240819051504161baa6b864b8a2b842b8b286a6b586b581b572a5ba85648575a4b1942194a954658286526142408142b8b5a874a8b2a886b564b5b485a485a285b18521858154658286528052
private theorem box30129_13_gram13_checked : box30129_13_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram13_run (by decide +kernel)

private def box30129_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram12_right.bind (run row30129Orientation.signs 32 0x1087719575848174875470638062764260a161baa6b864b887a572a57195a685648575a471a4b1947684a184a09286526152a0526142a94164b8b4a874a886b5ba85a485a2854285))).map Grid.toRows)
private def box30129_13_gram14_run0 : Option (Grid 12) := box30129_13_gram14_run0Rows.map Grid.ofRows
private theorem box30129_13_gram14_run0_eq : (box30129_13_gram12_right.bind (run row30129Orientation.signs 32 0x1087719575848174875470638062764260a161baa6b864b887a572a57195a685648575a471a4b1947684a184a09286526152a0526142a94164b8b4a874a886b5ba85a485a2854285)) = box30129_13_gram14_run0 := by decide +kernel

private def box30129_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram14_run0.bind (run row30129Orientation.signs 4 0x1087719575848174))).map Grid.toRows)
private def box30129_13_gram14_run32 : Option (Grid 12) := box30129_13_gram14_run32Rows.map Grid.ofRows
private theorem box30129_13_gram14_run32_eq : (box30129_13_gram14_run0.bind (run row30129Orientation.signs 4 0x1087719575848174)) = box30129_13_gram14_run32 := by decide +kernel

private theorem box30129_13_gram14_run : box30129_13_gram12_right.bind (run row30129Orientation.signs 36 0x1087719575848174875470638062764260a161baa6b864b887a572a57195a685648575a471a4b1947684a184a09286526152a0526142a94164b8b4a874a886b5ba85a485a2854285) = box30129_13_gram14_run32 :=
  run_from_eq row30129Orientation.signs 32 4 0x1087719575848174875470638062764260a161baa6b864b887a572a57195a685648575a471a4b1947684a184a09286526152a0526142a94164b8b4a874a886b5ba85a485a2854285 box30129_13_gram14_run0_eq (box30129_13_gram14_run32_eq)

def box30129_13_gram14 : Tree 12 := .close 36 0x1087719575848174875470638062764260a161baa6b864b887a572a57195a685648575a471a4b1947684a184a09286526152a0526142a94164b8b4a874a886b5ba85a485a2854285
private theorem box30129_13_gram14_checked : box30129_13_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram14_run (by decide +kernel)

def box30129_13_gram12 : Tree 12 := .split 28 0x86b5658286b56582865286b5658286b56582a465a6b886b564b5a6852194a05290515041a68265828652408142b8b2a8a285b26565828052 5 8 (-99360185795851) box30129_13_gram13 box30129_13_gram14
private theorem box30129_13_gram12_checked : box30129_13_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram12_run box30129_13_gram12_left_eq box30129_13_gram12_right_eq box30129_13_gram13_checked box30129_13_gram14_checked

def box30129_13_gram8 : Tree 12 := .split 1 0x64b8 2 8 (-191720894980235) box30129_13_gram9 box30129_13_gram12
private theorem box30129_13_gram8_checked : box30129_13_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram8_run box30129_13_gram8_left_eq box30129_13_gram8_right_eq box30129_13_gram9_checked box30129_13_gram12_checked

def box30129_13_gram6 : Tree 12 := .split 11 0x54919154549191545491b48591545491915486525491 5 8 (-112154747085334) box30129_13_gram7 box30129_13_gram8
private theorem box30129_13_gram6_checked : box30129_13_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram6_run box30129_13_gram6_left_eq box30129_13_gram6_right_eq box30129_13_gram7_checked box30129_13_gram8_checked

private def box30129_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram5_right.bind (run row30129Orientation.signs 21 0x549171957594b19491545491b48591545491915454919154549191545491915454919154549191545491))).map Grid.toRows)
private def box30129_13_gram15_run0 : Option (Grid 12) := box30129_13_gram15_run0Rows.map Grid.ofRows
private theorem box30129_13_gram15_run0_eq : (box30129_13_gram5_right.bind (run row30129Orientation.signs 21 0x549171957594b19491545491b48591545491915454919154549191545491915454919154549191545491)) = box30129_13_gram15_run0 := by decide +kernel

private theorem box30129_13_gram15_run : box30129_13_gram5_right.bind (run row30129Orientation.signs 21 0x549171957594b19491545491b48591545491915454919154549191545491915454919154549191545491) = box30129_13_gram15_run0 :=
  box30129_13_gram15_run0_eq

private def box30129_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram15_run0 0 0 5 8 (-112154747085334) false).map Grid.toRows)
private def box30129_13_gram15_left : Option (Grid 12) := box30129_13_gram15_leftRows.map Grid.ofRows
private theorem box30129_13_gram15_left_eq : splitChild? row30129Orientation.signs box30129_13_gram15_run0 0 0 5 8 (-112154747085334) false = box30129_13_gram15_left := by decide +kernel

private def box30129_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram15_run0 0 0 5 8 (-112154747085334) true).map Grid.toRows)
private def box30129_13_gram15_right : Option (Grid 12) := box30129_13_gram15_rightRows.map Grid.ofRows
private theorem box30129_13_gram15_right_eq : splitChild? row30129Orientation.signs box30129_13_gram15_run0 0 0 5 8 (-112154747085334) true = box30129_13_gram15_right := by decide +kernel

private def box30129_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram15_left.bind (run row30129Orientation.signs 32 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b0624062605276426542504250b14071645185ba42b864b572547063b062406261527642654260326451b2515021321042b864b521b572a57195ba85a285b2657594a07461526542b251317085ba74b942b861b8a4b564b581b561b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_13_gram16_run0 : Option (Grid 12) := box30129_13_gram16_run0Rows.map Grid.ofRows
private theorem box30129_13_gram16_run0_eq : (box30129_13_gram15_left.bind (run row30129Orientation.signs 32 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b0624062605276426542504250b14071645185ba42b864b572547063b062406261527642654260326451b2515021321042b864b521b572a57195ba85a285b2657594a07461526542b251317085ba74b942b861b8a4b564b581b561b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185)) = box30129_13_gram16_run0 := by decide +kernel

private def box30129_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram16_run0.bind (run row30129Orientation.signs 32 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b0624062605276426542504250b14071645185ba42b864b572547063b062406261527642654260326451b2515021321042b864b521b572a57195ba85a285b2657594))).map Grid.toRows)
private def box30129_13_gram16_run32 : Option (Grid 12) := box30129_13_gram16_run32Rows.map Grid.ofRows
private theorem box30129_13_gram16_run32_eq : (box30129_13_gram16_run0.bind (run row30129Orientation.signs 32 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b0624062605276426542504250b14071645185ba42b864b572547063b062406261527642654260326451b2515021321042b864b521b572a57195ba85a285b2657594)) = box30129_13_gram16_run32 := by decide +kernel

private def box30129_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram16_run32.bind (run row30129Orientation.signs 21 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b062))).map Grid.toRows)
private def box30129_13_gram16_run64 : Option (Grid 12) := box30129_13_gram16_run64Rows.map Grid.ofRows
private theorem box30129_13_gram16_run64_eq : (box30129_13_gram16_run32.bind (run row30129Orientation.signs 21 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b062)) = box30129_13_gram16_run64 := by decide +kernel

private theorem box30129_13_gram16_run : box30129_13_gram15_left.bind (run row30129Orientation.signs 85 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b0624062605276426542504250b14071645185ba42b864b572547063b062406261527642654260326451b2515021321042b864b521b572a57195ba85a285b2657594a07461526542b251317085ba74b942b861b8a4b564b581b561b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185) = box30129_13_gram16_run64 :=
  run_from_eq row30129Orientation.signs 32 53 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b0624062605276426542504250b14071645185ba42b864b572547063b062406261527642654260326451b2515021321042b864b521b572a57195ba85a285b2657594a07461526542b251317085ba74b942b861b8a4b564b581b561b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185 box30129_13_gram16_run0_eq (run_from_eq row30129Orientation.signs 32 21 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b0624062605276426542504250b14071645185ba42b864b572547063b062406261527642654260326451b2515021321042b864b521b572a57195ba85a285b2657594 box30129_13_gram16_run32_eq (box30129_13_gram16_run64_eq))

def box30129_13_gram16 : Tree 12 := .close 85 0x6073764260a1a07164517041712061207210a6b564b5a1b561b5a0b572a5ba85a285b05460547063b0624062605276426542504250b14071645185ba42b864b572547063b062406261527642654260326451b2515021321042b864b521b572a57195ba85a285b2657594a07461526542b251317085ba74b942b861b8a4b564b581b561b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185
private theorem box30129_13_gram16_checked : box30129_13_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram16_run (by decide +kernel)

private def box30129_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram15_right.bind (run row30129Orientation.signs 8 0x219464b842b8b2a8a285b26565828652))).map Grid.toRows)
private def box30129_13_gram17_run0 : Option (Grid 12) := box30129_13_gram17_run0Rows.map Grid.ofRows
private theorem box30129_13_gram17_run0_eq : (box30129_13_gram15_right.bind (run row30129Orientation.signs 8 0x219464b842b8b2a8a285b26565828652)) = box30129_13_gram17_run0 := by decide +kernel

private theorem box30129_13_gram17_run : box30129_13_gram15_right.bind (run row30129Orientation.signs 8 0x219464b842b8b2a8a285b26565828652) = box30129_13_gram17_run0 :=
  box30129_13_gram17_run0_eq

private def box30129_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram17_run0 0 0 2 8 (-157242713269558) false).map Grid.toRows)
private def box30129_13_gram17_left : Option (Grid 12) := box30129_13_gram17_leftRows.map Grid.ofRows
private theorem box30129_13_gram17_left_eq : splitChild? row30129Orientation.signs box30129_13_gram17_run0 0 0 2 8 (-157242713269558) false = box30129_13_gram17_left := by decide +kernel

private def box30129_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram17_run0 0 0 2 8 (-157242713269558) true).map Grid.toRows)
private def box30129_13_gram17_right : Option (Grid 12) := box30129_13_gram17_rightRows.map Grid.ofRows
private theorem box30129_13_gram17_right_eq : splitChild? row30129Orientation.signs box30129_13_gram17_run0 0 0 2 8 (-157242713269558) true = box30129_13_gram17_right := by decide +kernel

private def box30129_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram17_left.bind (run row30129Orientation.signs 32 0xa6b8765460544062805240816451504160544062615280524081504161546054658240628052408150416054406280524081504186b564b560546582406286528052504160546582406286b564b560546582406286526451504186b564b56054658286524081504161b886b56582865281526152805240814051502186b564b56485215465828652815286b521946582865286b54285a682658286528052))).map Grid.toRows)
private def box30129_13_gram18_run0 : Option (Grid 12) := box30129_13_gram18_run0Rows.map Grid.ofRows
private theorem box30129_13_gram18_run0_eq : (box30129_13_gram17_left.bind (run row30129Orientation.signs 32 0xa6b8765460544062805240816451504160544062615280524081504161546054658240628052408150416054406280524081504186b564b560546582406286528052504160546582406286b564b560546582406286526451504186b564b56054658286524081504161b886b56582865281526152805240814051502186b564b56485215465828652815286b521946582865286b54285a682658286528052)) = box30129_13_gram18_run0 := by decide +kernel

private def box30129_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram18_run0.bind (run row30129Orientation.signs 32 0xa6b8765460544062805240816451504160544062615280524081504161546054658240628052408150416054406280524081504186b564b560546582406286528052504160546582406286b564b560546582406286526451504186b564b5))).map Grid.toRows)
private def box30129_13_gram18_run32 : Option (Grid 12) := box30129_13_gram18_run32Rows.map Grid.ofRows
private theorem box30129_13_gram18_run32_eq : (box30129_13_gram18_run0.bind (run row30129Orientation.signs 32 0xa6b8765460544062805240816451504160544062615280524081504161546054658240628052408150416054406280524081504186b564b560546582406286528052504160546582406286b564b560546582406286526451504186b564b5)) = box30129_13_gram18_run32 := by decide +kernel

private def box30129_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram18_run32.bind (run row30129Orientation.signs 15 0xa6b876546054406280524081645150416054406261528052408150416154))).map Grid.toRows)
private def box30129_13_gram18_run64 : Option (Grid 12) := box30129_13_gram18_run64Rows.map Grid.ofRows
private theorem box30129_13_gram18_run64_eq : (box30129_13_gram18_run32.bind (run row30129Orientation.signs 15 0xa6b876546054406280524081645150416054406261528052408150416154)) = box30129_13_gram18_run64 := by decide +kernel

private theorem box30129_13_gram18_run : box30129_13_gram17_left.bind (run row30129Orientation.signs 79 0xa6b8765460544062805240816451504160544062615280524081504161546054658240628052408150416054406280524081504186b564b560546582406286528052504160546582406286b564b560546582406286526451504186b564b56054658286524081504161b886b56582865281526152805240814051502186b564b56485215465828652815286b521946582865286b54285a682658286528052) = box30129_13_gram18_run64 :=
  run_from_eq row30129Orientation.signs 32 47 0xa6b8765460544062805240816451504160544062615280524081504161546054658240628052408150416054406280524081504186b564b560546582406286528052504160546582406286b564b560546582406286526451504186b564b56054658286524081504161b886b56582865281526152805240814051502186b564b56485215465828652815286b521946582865286b54285a682658286528052 box30129_13_gram18_run0_eq (run_from_eq row30129Orientation.signs 32 15 0xa6b8765460544062805240816451504160544062615280524081504161546054658240628052408150416054406280524081504186b564b560546582406286528052504160546582406286b564b560546582406286526451504186b564b5 box30129_13_gram18_run32_eq (box30129_13_gram18_run64_eq))

private def box30129_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram18_run64 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram18_left : Option (Grid 12) := box30129_13_gram18_leftRows.map Grid.ofRows
private theorem box30129_13_gram18_left_eq : splitChild? row30129Orientation.signs box30129_13_gram18_run64 0 0 5 8 (-99360185795851) false = box30129_13_gram18_left := by decide +kernel

private def box30129_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram18_run64 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram18_right : Option (Grid 12) := box30129_13_gram18_rightRows.map Grid.ofRows
private theorem box30129_13_gram18_right_eq : splitChild? row30129Orientation.signs box30129_13_gram18_run64 0 0 5 8 (-99360185795851) true = box30129_13_gram18_right := by decide +kernel

private def box30129_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram18_left.bind (run row30129Orientation.signs 17 0x21707210719521547063764275917120721072a5a285428560547063658240815041))).map Grid.toRows)
private def box30129_13_gram19_run0 : Option (Grid 12) := box30129_13_gram19_run0Rows.map Grid.ofRows
private theorem box30129_13_gram19_run0_eq : (box30129_13_gram18_left.bind (run row30129Orientation.signs 17 0x21707210719521547063764275917120721072a5a285428560547063658240815041)) = box30129_13_gram19_run0 := by decide +kernel

private theorem box30129_13_gram19_run : box30129_13_gram18_left.bind (run row30129Orientation.signs 17 0x21707210719521547063764275917120721072a5a285428560547063658240815041) = box30129_13_gram19_run0 :=
  box30129_13_gram19_run0_eq

def box30129_13_gram19 : Tree 12 := .close 17 0x21707210719521547063764275917120721072a5a285428560547063658240815041
private theorem box30129_13_gram19_checked : box30129_13_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram19_run (by decide +kernel)

private def box30129_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram18_right.bind (run row30129Orientation.signs 17 0x21707210719575a4725421547063764264b8b4a874a886b572a5a485a2854285a465))).map Grid.toRows)
private def box30129_13_gram20_run0 : Option (Grid 12) := box30129_13_gram20_run0Rows.map Grid.ofRows
private theorem box30129_13_gram20_run0_eq : (box30129_13_gram18_right.bind (run row30129Orientation.signs 17 0x21707210719575a4725421547063764264b8b4a874a886b572a5a485a2854285a465)) = box30129_13_gram20_run0 := by decide +kernel

private theorem box30129_13_gram20_run : box30129_13_gram18_right.bind (run row30129Orientation.signs 17 0x21707210719575a4725421547063764264b8b4a874a886b572a5a485a2854285a465) = box30129_13_gram20_run0 :=
  box30129_13_gram20_run0_eq

def box30129_13_gram20 : Tree 12 := .close 17 0x21707210719575a4725421547063764264b8b4a874a886b572a5a485a2854285a465
private theorem box30129_13_gram20_checked : box30129_13_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram20_run (by decide +kernel)

def box30129_13_gram18 : Tree 12 := .split 79 0xa6b8765460544062805240816451504160544062615280524081504161546054658240628052408150416054406280524081504186b564b560546582406286528052504160546582406286b564b560546582406286526451504186b564b56054658286524081504161b886b56582865281526152805240814051502186b564b56485215465828652815286b521946582865286b54285a682658286528052 5 8 (-99360185795851) box30129_13_gram19 box30129_13_gram20
private theorem box30129_13_gram18_checked : box30129_13_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram18_run box30129_13_gram18_left_eq box30129_13_gram18_right_eq box30129_13_gram19_checked box30129_13_gram20_checked

private def box30129_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram17_right.bind (run row30129Orientation.signs 32 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042408150416450605465824062805250424081504186b564b560546582406280525042504186b564b56054658240625042408186b564b56054658240628052504286b564b5605465824062645086b564b5648560546582408186b564b565828152805250424051502186b572542154a682658286b54285658242b886b572a56582))).map Grid.toRows)
private def box30129_13_gram21_run0 : Option (Grid 12) := box30129_13_gram21_run0Rows.map Grid.ofRows
private theorem box30129_13_gram21_run0_eq : (box30129_13_gram17_right.bind (run row30129Orientation.signs 32 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042408150416450605465824062805250424081504186b564b560546582406280525042504186b564b56054658240625042408186b564b56054658240628052504286b564b5605465824062645086b564b5648560546582408186b564b565828152805250424051502186b572542154a682658286b54285658242b886b572a56582)) = box30129_13_gram21_run0 := by decide +kernel

private def box30129_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram21_run0.bind (run row30129Orientation.signs 32 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042408150416450605465824062805250424081504186b564b560546582406280525042504186b564b56054658240625042408186b564b560546582406280525042))).map Grid.toRows)
private def box30129_13_gram21_run32 : Option (Grid 12) := box30129_13_gram21_run32Rows.map Grid.ofRows
private theorem box30129_13_gram21_run32_eq : (box30129_13_gram21_run0.bind (run row30129Orientation.signs 32 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042408150416450605465824062805250424081504186b564b560546582406280525042504186b564b56054658240625042408186b564b560546582406280525042)) = box30129_13_gram21_run32 := by decide +kernel

private def box30129_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram21_run32.bind (run row30129Orientation.signs 21 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042))).map Grid.toRows)
private def box30129_13_gram21_run64 : Option (Grid 12) := box30129_13_gram21_run64Rows.map Grid.ofRows
private theorem box30129_13_gram21_run64_eq : (box30129_13_gram21_run32.bind (run row30129Orientation.signs 21 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042)) = box30129_13_gram21_run64 := by decide +kernel

private theorem box30129_13_gram21_run : box30129_13_gram17_right.bind (run row30129Orientation.signs 85 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042408150416450605465824062805250424081504186b564b560546582406280525042504186b564b56054658240625042408186b564b56054658240628052504286b564b5605465824062645086b564b5648560546582408186b564b565828152805250424051502186b572542154a682658286b54285658242b886b572a56582) = box30129_13_gram21_run64 :=
  run_from_eq row30129Orientation.signs 32 53 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042408150416450605465824062805250424081504186b564b560546582406280525042504186b564b56054658240625042408186b564b56054658240628052504286b564b5605465824062645086b564b5648560546582408186b564b565828152805250424051502186b572542154a682658286b54285658242b886b572a56582 box30129_13_gram21_run0_eq (run_from_eq row30129Orientation.signs 32 21 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042408150416450605465824062805250424081504186b564b560546582406280525042504186b564b56054658240625042408186b564b560546582406280525042 box30129_13_gram21_run32_eq (box30129_13_gram21_run64_eq))

private def box30129_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram21_run64 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram21_left : Option (Grid 12) := box30129_13_gram21_leftRows.map Grid.ofRows
private theorem box30129_13_gram21_left_eq : splitChild? row30129Orientation.signs box30129_13_gram21_run64 0 0 5 8 (-99360185795851) false = box30129_13_gram21_left := by decide +kernel

private def box30129_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram21_run64 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram21_right : Option (Grid 12) := box30129_13_gram21_rightRows.map Grid.ofRows
private theorem box30129_13_gram21_right_eq : splitChild? row30129Orientation.signs box30129_13_gram21_run64 0 0 5 8 (-99360185795851) true = box30129_13_gram21_right := by decide +kernel

private def box30129_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram21_left.bind (run row30129Orientation.signs 32 0x10655064605460735092409265824062605276426542645190417041504171206120721074a886b564b561b5a485b194925421546054706365824062a452764250424081504164507120721061b8b5a886b564b572a5b485a2854285b1856054706365824062815261528052764250424081504164507210))).map Grid.toRows)
private def box30129_13_gram22_run0 : Option (Grid 12) := box30129_13_gram22_run0Rows.map Grid.ofRows
private theorem box30129_13_gram22_run0_eq : (box30129_13_gram21_left.bind (run row30129Orientation.signs 32 0x10655064605460735092409265824062605276426542645190417041504171206120721074a886b564b561b5a485b194925421546054706365824062a452764250424081504164507120721061b8b5a886b564b572a5b485a2854285b1856054706365824062815261528052764250424081504164507210)) = box30129_13_gram22_run0 := by decide +kernel

private def box30129_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram22_run0.bind (run row30129Orientation.signs 28 0x10655064605460735092409265824062605276426542645190417041504171206120721074a886b564b561b5a485b1949254215460547063))).map Grid.toRows)
private def box30129_13_gram22_run32 : Option (Grid 12) := box30129_13_gram22_run32Rows.map Grid.ofRows
private theorem box30129_13_gram22_run32_eq : (box30129_13_gram22_run0.bind (run row30129Orientation.signs 28 0x10655064605460735092409265824062605276426542645190417041504171206120721074a886b564b561b5a485b1949254215460547063)) = box30129_13_gram22_run32 := by decide +kernel

private theorem box30129_13_gram22_run : box30129_13_gram21_left.bind (run row30129Orientation.signs 60 0x10655064605460735092409265824062605276426542645190417041504171206120721074a886b564b561b5a485b194925421546054706365824062a452764250424081504164507120721061b8b5a886b564b572a5b485a2854285b1856054706365824062815261528052764250424081504164507210) = box30129_13_gram22_run32 :=
  run_from_eq row30129Orientation.signs 32 28 0x10655064605460735092409265824062605276426542645190417041504171206120721074a886b564b561b5a485b194925421546054706365824062a452764250424081504164507120721061b8b5a886b564b572a5b485a2854285b1856054706365824062815261528052764250424081504164507210 box30129_13_gram22_run0_eq (box30129_13_gram22_run32_eq)

def box30129_13_gram22 : Tree 12 := .close 60 0x10655064605460735092409265824062605276426542645190417041504171206120721074a886b564b561b5a485b194925421546054706365824062a452764250424081504164507120721061b8b5a886b564b572a5b485a2854285b1856054706365824062815261528052764250424081504164507210
private theorem box30129_13_gram22_checked : box30129_13_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram22_run (by decide +kernel)

private def box30129_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram21_right.bind (run row30129Orientation.signs 32 0x70424071425121707120721074a87195a48575a471a421547063a452764264516120721061ba64b572a5ba85a685b485a285428560547063658240628652615276425042408150417210))).map Grid.toRows)
private def box30129_13_gram23_run0 : Option (Grid 12) := box30129_13_gram23_run0Rows.map Grid.ofRows
private theorem box30129_13_gram23_run0_eq : (box30129_13_gram21_right.bind (run row30129Orientation.signs 32 0x70424071425121707120721074a87195a48575a471a421547063a452764264516120721061ba64b572a5ba85a685b485a285428560547063658240628652615276425042408150417210)) = box30129_13_gram23_run0 := by decide +kernel

private def box30129_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram23_run0.bind (run row30129Orientation.signs 5 0x70424071425121707120))).map Grid.toRows)
private def box30129_13_gram23_run32 : Option (Grid 12) := box30129_13_gram23_run32Rows.map Grid.ofRows
private theorem box30129_13_gram23_run32_eq : (box30129_13_gram23_run0.bind (run row30129Orientation.signs 5 0x70424071425121707120)) = box30129_13_gram23_run32 := by decide +kernel

private theorem box30129_13_gram23_run : box30129_13_gram21_right.bind (run row30129Orientation.signs 37 0x70424071425121707120721074a87195a48575a471a421547063a452764264516120721061ba64b572a5ba85a685b485a285428560547063658240628652615276425042408150417210) = box30129_13_gram23_run32 :=
  run_from_eq row30129Orientation.signs 32 5 0x70424071425121707120721074a87195a48575a471a421547063a452764264516120721061ba64b572a5ba85a685b485a285428560547063658240628652615276425042408150417210 box30129_13_gram23_run0_eq (box30129_13_gram23_run32_eq)

def box30129_13_gram23 : Tree 12 := .close 37 0x70424071425121707120721074a87195a48575a471a421547063a452764264516120721061ba64b572a5ba85a685b485a285428560547063658240628652615276425042408150417210
private theorem box30129_13_gram23_checked : box30129_13_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram23_run (by decide +kernel)

def box30129_13_gram21 : Tree 12 := .split 85 0x86b564b56054706365824062805276425042408150416450721086b564b5605470634062805276425042408150416450605465824062805250424081504186b564b560546582406280525042504186b564b56054658240625042408186b564b56054658240628052504286b564b5605465824062645086b564b5648560546582408186b564b565828152805250424051502186b572542154a682658286b54285658242b886b572a56582 5 8 (-99360185795851) box30129_13_gram22 box30129_13_gram23
private theorem box30129_13_gram21_checked : box30129_13_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram21_run box30129_13_gram21_left_eq box30129_13_gram21_right_eq box30129_13_gram22_checked box30129_13_gram23_checked

def box30129_13_gram17 : Tree 12 := .split 8 0x219464b842b8b2a8a285b26565828652 2 8 (-157242713269558) box30129_13_gram18 box30129_13_gram21
private theorem box30129_13_gram17_checked : box30129_13_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram17_run box30129_13_gram17_left_eq box30129_13_gram17_right_eq box30129_13_gram18_checked box30129_13_gram21_checked

def box30129_13_gram15 : Tree 12 := .split 21 0x549171957594b19491545491b48591545491915454919154549191545491915454919154549191545491 5 8 (-112154747085334) box30129_13_gram16 box30129_13_gram17
private theorem box30129_13_gram15_checked : box30129_13_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram15_run box30129_13_gram15_left_eq box30129_13_gram15_right_eq box30129_13_gram16_checked box30129_13_gram17_checked

def box30129_13_gram5 : Tree 12 := .split 2 0x42959154 2 8 (-174481804124896) box30129_13_gram6 box30129_13_gram15
theorem box30129_13_gram5_checked : box30129_13_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram5_run box30129_13_gram5_left_eq box30129_13_gram5_right_eq box30129_13_gram6_checked box30129_13_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
