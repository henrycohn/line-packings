module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram112_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_12_gram113_run0 : Option (Grid 12) := box19941_12_gram113_run0Rows.map Grid.ofRows
private theorem box19941_12_gram113_run0_eq : (box19941_12_gram112_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_12_gram113_run0 := by decide +kernel

private theorem box19941_12_gram113_run : box19941_12_gram112_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_12_gram113_run0 :=
  box19941_12_gram113_run0_eq

private def box19941_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram113_run0 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram113_left : Option (Grid 12) := box19941_12_gram113_leftRows.map Grid.ofRows
private theorem box19941_12_gram113_left_eq : splitChild? row19941Orientation.signs box19941_12_gram113_run0 0 0 4 11 (43329746641927) false = box19941_12_gram113_left := by decide +kernel

private def box19941_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram113_run0 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram113_right : Option (Grid 12) := box19941_12_gram113_rightRows.map Grid.ofRows
private theorem box19941_12_gram113_right_eq : splitChild? row19941Orientation.signs box19941_12_gram113_run0 0 0 4 11 (43329746641927) true = box19941_12_gram113_right := by decide +kernel

private def box19941_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram113_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_12_gram114_run0 : Option (Grid 12) := box19941_12_gram114_run0Rows.map Grid.ofRows
private theorem box19941_12_gram114_run0_eq : (box19941_12_gram113_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_12_gram114_run0 := by decide +kernel

private theorem box19941_12_gram114_run : box19941_12_gram113_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_12_gram114_run0 :=
  box19941_12_gram114_run0_eq

private def box19941_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram114_run0 0 0 3 11 (-126018489867709) false).map Grid.toRows)
private def box19941_12_gram114_left : Option (Grid 12) := box19941_12_gram114_leftRows.map Grid.ofRows
private theorem box19941_12_gram114_left_eq : splitChild? row19941Orientation.signs box19941_12_gram114_run0 0 0 3 11 (-126018489867709) false = box19941_12_gram114_left := by decide +kernel

private def box19941_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram114_run0 0 0 3 11 (-126018489867709) true).map Grid.toRows)
private def box19941_12_gram114_right : Option (Grid 12) := box19941_12_gram114_rightRows.map Grid.ofRows
private theorem box19941_12_gram114_right_eq : splitChild? row19941Orientation.signs box19941_12_gram114_run0 0 0 3 11 (-126018489867709) true = box19941_12_gram114_right := by decide +kernel

private def box19941_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram114_left.bind (run row19941Orientation.signs 23 0x64b0b6a7a67161526532b67184b06320605265324031652050b1437171838173b073708193b887b381b343b1b731))).map Grid.toRows)
private def box19941_12_gram115_run0 : Option (Grid 12) := box19941_12_gram115_run0Rows.map Grid.ofRows
private theorem box19941_12_gram115_run0_eq : (box19941_12_gram114_left.bind (run row19941Orientation.signs 23 0x64b0b6a7a67161526532b67184b06320605265324031652050b1437171838173b073708193b887b381b343b1b731)) = box19941_12_gram115_run0 := by decide +kernel

private theorem box19941_12_gram115_run : box19941_12_gram114_left.bind (run row19941Orientation.signs 23 0x64b0b6a7a67161526532b67184b06320605265324031652050b1437171838173b073708193b887b381b343b1b731) = box19941_12_gram115_run0 :=
  box19941_12_gram115_run0_eq

private def box19941_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram115_run0 0 0 1 11 (78228204475852) false).map Grid.toRows)
private def box19941_12_gram115_left : Option (Grid 12) := box19941_12_gram115_leftRows.map Grid.ofRows
private theorem box19941_12_gram115_left_eq : splitChild? row19941Orientation.signs box19941_12_gram115_run0 0 0 1 11 (78228204475852) false = box19941_12_gram115_left := by decide +kernel

private def box19941_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram115_run0 0 0 1 11 (78228204475852) true).map Grid.toRows)
private def box19941_12_gram115_right : Option (Grid 12) := box19941_12_gram115_rightRows.map Grid.ofRows
private theorem box19941_12_gram115_right_eq : splitChild? row19941Orientation.signs box19941_12_gram115_run0 0 0 1 11 (78228204475852) true = box19941_12_gram115_right := by decide +kernel

private def box19941_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram115_left.bind (run row19941Orientation.signs 32 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b4b6545062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b063206120b6a760b4b654a67184b064b06120b6a760b4b6546052653250b140b1b671a67164b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_12_gram116_run0 : Option (Grid 12) := box19941_12_gram116_run0Rows.map Grid.ofRows
private theorem box19941_12_gram116_run0_eq : (box19941_12_gram115_left.bind (run row19941Orientation.signs 32 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b4b6545062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b063206120b6a760b4b654a67184b064b06120b6a760b4b6546052653250b140b1b671a67164b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731)) = box19941_12_gram116_run0 := by decide +kernel

private def box19941_12_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram116_run0.bind (run row19941Orientation.signs 32 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b4b6545062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b06320))).map Grid.toRows)
private def box19941_12_gram116_run32 : Option (Grid 12) := box19941_12_gram116_run32Rows.map Grid.ofRows
private theorem box19941_12_gram116_run32_eq : (box19941_12_gram116_run0.bind (run row19941Orientation.signs 32 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b4b6545062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b06320)) = box19941_12_gram116_run32 := by decide +kernel

private def box19941_12_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram116_run32.bind (run row19941Orientation.signs 32 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0))).map Grid.toRows)
private def box19941_12_gram116_run64 : Option (Grid 12) := box19941_12_gram116_run64Rows.map Grid.ofRows
private theorem box19941_12_gram116_run64_eq : (box19941_12_gram116_run32.bind (run row19941Orientation.signs 32 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0)) = box19941_12_gram116_run64 := by decide +kernel

private def box19941_12_gram116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram116_run64.bind (run row19941Orientation.signs 17 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b051))).map Grid.toRows)
private def box19941_12_gram116_run96 : Option (Grid 12) := box19941_12_gram116_run96Rows.map Grid.ofRows
private theorem box19941_12_gram116_run96_eq : (box19941_12_gram116_run64.bind (run row19941Orientation.signs 17 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b051)) = box19941_12_gram116_run96 := by decide +kernel

private theorem box19941_12_gram116_run : box19941_12_gram115_left.bind (run row19941Orientation.signs 113 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b4b6545062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b063206120b6a760b4b654a67184b064b06120b6a760b4b6546052653250b140b1b671a67164b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731) = box19941_12_gram116_run96 :=
  run_from_eq row19941Orientation.signs 32 81 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b4b6545062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b063206120b6a760b4b654a67184b064b06120b6a760b4b6546052653250b140b1b671a67164b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731 box19941_12_gram116_run0_eq (run_from_eq row19941Orientation.signs 32 49 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b4b6545062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b06320 box19941_12_gram116_run32_eq (run_from_eq row19941Orientation.signs 32 17 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0 box19941_12_gram116_run64_eq (box19941_12_gram116_run96_eq)))

private def box19941_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram116_run96 0 0 4 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram116_left : Option (Grid 12) := box19941_12_gram116_leftRows.map Grid.ofRows
private theorem box19941_12_gram116_left_eq : splitChild? row19941Orientation.signs box19941_12_gram116_run96 0 0 4 11 (31696927363952) false = box19941_12_gram116_left := by decide +kernel

private def box19941_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram116_run96 0 0 4 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram116_right : Option (Grid 12) := box19941_12_gram116_rightRows.map Grid.ofRows
private theorem box19941_12_gram116_right_eq : splitChild? row19941Orientation.signs box19941_12_gram116_run96 0 0 4 11 (31696927363952) true = box19941_12_gram116_right := by decide +kernel

private def box19941_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram116_left.bind (run row19941Orientation.signs 16 0xb84184b08490813080949084906292319031403143baa3b460b4918443b184b0))).map Grid.toRows)
private def box19941_12_gram117_run0 : Option (Grid 12) := box19941_12_gram117_run0Rows.map Grid.ofRows
private theorem box19941_12_gram117_run0_eq : (box19941_12_gram116_left.bind (run row19941Orientation.signs 16 0xb84184b08490813080949084906292319031403143baa3b460b4918443b184b0)) = box19941_12_gram117_run0 := by decide +kernel

private theorem box19941_12_gram117_run : box19941_12_gram116_left.bind (run row19941Orientation.signs 16 0xb84184b08490813080949084906292319031403143baa3b460b4918443b184b0) = box19941_12_gram117_run0 :=
  box19941_12_gram117_run0_eq

def box19941_12_gram117 : Tree 12 := .close 16 0xb84184b08490813080949084906292319031403143baa3b460b4918443b184b0
private theorem box19941_12_gram117_checked : box19941_12_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram117_run (by decide +kernel)

private def box19941_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram116_right.bind (run row19941Orientation.signs 18 0x1083809490626052923184b0652060b491845062605240b1b051903184b064b0b6806520))).map Grid.toRows)
private def box19941_12_gram118_run0 : Option (Grid 12) := box19941_12_gram118_run0Rows.map Grid.ofRows
private theorem box19941_12_gram118_run0_eq : (box19941_12_gram116_right.bind (run row19941Orientation.signs 18 0x1083809490626052923184b0652060b491845062605240b1b051903184b064b0b6806520)) = box19941_12_gram118_run0 := by decide +kernel

private theorem box19941_12_gram118_run : box19941_12_gram116_right.bind (run row19941Orientation.signs 18 0x1083809490626052923184b0652060b491845062605240b1b051903184b064b0b6806520) = box19941_12_gram118_run0 :=
  box19941_12_gram118_run0_eq

def box19941_12_gram118 : Tree 12 := .close 18 0x1083809490626052923184b0652060b491845062605240b1b051903184b064b0b6806520
private theorem box19941_12_gram118_checked : box19941_12_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram118_run (by decide +kernel)

def box19941_12_gram116 : Tree 12 := .split 113 0xb6a760b4869491845062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b486945062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b4b6545062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b063206120b6a760b4b654a67184b064b06120b6a760b4b6546052653250b140b1b671a67164b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731 4 11 (31696927363952) box19941_12_gram117 box19941_12_gram118
private theorem box19941_12_gram116_checked : box19941_12_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram116_run box19941_12_gram116_left_eq box19941_12_gram116_right_eq box19941_12_gram117_checked box19941_12_gram118_checked

private def box19941_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram115_right.bind (run row19941Orientation.signs 32 0x906260526042653242b190819271403163b0b6a7429621b59285b26591849574b654b2a382a372a360a38073a263a653a2536532a5b185b175b150b19781957143719541a341753174319031a8b084b064b063b0b63063208510321074bab6a775b4a1b4a0b460b4918487b3a1b381b371b3a0b380b370b3b07374532153a243a043605254b1a3b153b143b142b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_12_gram119_run0 : Option (Grid 12) := box19941_12_gram119_run0Rows.map Grid.ofRows
private theorem box19941_12_gram119_run0_eq : (box19941_12_gram115_right.bind (run row19941Orientation.signs 32 0x906260526042653242b190819271403163b0b6a7429621b59285b26591849574b654b2a382a372a360a38073a263a653a2536532a5b185b175b150b19781957143719541a341753174319031a8b084b064b063b0b63063208510321074bab6a775b4a1b4a0b460b4918487b3a1b381b371b3a0b380b370b3b07374532153a243a043605254b1a3b153b143b142b150b140b1b671b251b731b031)) = box19941_12_gram119_run0 := by decide +kernel

private def box19941_12_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram119_run0.bind (run row19941Orientation.signs 32 0x906260526042653242b190819271403163b0b6a7429621b59285b26591849574b654b2a382a372a360a38073a263a653a2536532a5b185b175b150b19781957143719541a341753174319031a8b084b064b063b0b63063208510))).map Grid.toRows)
private def box19941_12_gram119_run32 : Option (Grid 12) := box19941_12_gram119_run32Rows.map Grid.ofRows
private theorem box19941_12_gram119_run32_eq : (box19941_12_gram119_run0.bind (run row19941Orientation.signs 32 0x906260526042653242b190819271403163b0b6a7429621b59285b26591849574b654b2a382a372a360a38073a263a653a2536532a5b185b175b150b19781957143719541a341753174319031a8b084b064b063b0b63063208510)) = box19941_12_gram119_run32 := by decide +kernel

private def box19941_12_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram119_run32.bind (run row19941Orientation.signs 13 0x906260526042653242b190819271403163b0b6a7429621b59285))).map Grid.toRows)
private def box19941_12_gram119_run64 : Option (Grid 12) := box19941_12_gram119_run64Rows.map Grid.ofRows
private theorem box19941_12_gram119_run64_eq : (box19941_12_gram119_run32.bind (run row19941Orientation.signs 13 0x906260526042653242b190819271403163b0b6a7429621b59285)) = box19941_12_gram119_run64 := by decide +kernel

private theorem box19941_12_gram119_run : box19941_12_gram115_right.bind (run row19941Orientation.signs 77 0x906260526042653242b190819271403163b0b6a7429621b59285b26591849574b654b2a382a372a360a38073a263a653a2536532a5b185b175b150b19781957143719541a341753174319031a8b084b064b063b0b63063208510321074bab6a775b4a1b4a0b460b4918487b3a1b381b371b3a0b380b370b3b07374532153a243a043605254b1a3b153b143b142b150b140b1b671b251b731b031) = box19941_12_gram119_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x906260526042653242b190819271403163b0b6a7429621b59285b26591849574b654b2a382a372a360a38073a263a653a2536532a5b185b175b150b19781957143719541a341753174319031a8b084b064b063b0b63063208510321074bab6a775b4a1b4a0b460b4918487b3a1b381b371b3a0b380b370b3b07374532153a243a043605254b1a3b153b143b142b150b140b1b671b251b731b031 box19941_12_gram119_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x906260526042653242b190819271403163b0b6a7429621b59285b26591849574b654b2a382a372a360a38073a263a653a2536532a5b185b175b150b19781957143719541a341753174319031a8b084b064b063b0b63063208510 box19941_12_gram119_run32_eq (box19941_12_gram119_run64_eq))

def box19941_12_gram119 : Tree 12 := .close 77 0x906260526042653242b190819271403163b0b6a7429621b59285b26591849574b654b2a382a372a360a38073a263a653a2536532a5b185b175b150b19781957143719541a341753174319031a8b084b064b063b0b63063208510321074bab6a775b4a1b4a0b460b4918487b3a1b381b371b3a0b380b370b3b07374532153a243a043605254b1a3b153b143b142b150b140b1b671b251b731b031
private theorem box19941_12_gram119_checked : box19941_12_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram119_run (by decide +kernel)

def box19941_12_gram115 : Tree 12 := .split 23 0x64b0b6a7a67161526532b67184b06320605265324031652050b1437171838173b073708193b887b381b343b1b731 1 11 (78228204475852) box19941_12_gram116 box19941_12_gram119
private theorem box19941_12_gram115_checked : box19941_12_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram115_run box19941_12_gram115_left_eq box19941_12_gram115_right_eq box19941_12_gram116_checked box19941_12_gram119_checked

private def box19941_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram114_right.bind (run row19941Orientation.signs 7 0x605250b18173b073708187b381b3))).map Grid.toRows)
private def box19941_12_gram120_run0 : Option (Grid 12) := box19941_12_gram120_run0Rows.map Grid.ofRows
private theorem box19941_12_gram120_run0_eq : (box19941_12_gram114_right.bind (run row19941Orientation.signs 7 0x605250b18173b073708187b381b3)) = box19941_12_gram120_run0 := by decide +kernel

private theorem box19941_12_gram120_run : box19941_12_gram114_right.bind (run row19941Orientation.signs 7 0x605250b18173b073708187b381b3) = box19941_12_gram120_run0 :=
  box19941_12_gram120_run0_eq

private def box19941_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram120_run0 0 0 1 11 (78228204475852) false).map Grid.toRows)
private def box19941_12_gram120_left : Option (Grid 12) := box19941_12_gram120_leftRows.map Grid.ofRows
private theorem box19941_12_gram120_left_eq : splitChild? row19941Orientation.signs box19941_12_gram120_run0 0 0 1 11 (78228204475852) false = box19941_12_gram120_left := by decide +kernel

private def box19941_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram120_run0 0 0 1 11 (78228204475852) true).map Grid.toRows)
private def box19941_12_gram120_right : Option (Grid 12) := box19941_12_gram120_rightRows.map Grid.ofRows
private theorem box19941_12_gram120_right_eq : splitChild? row19941Orientation.signs box19941_12_gram120_run0 0 0 1 11 (78228204475852) true = box19941_12_gram120_right := by decide +kernel

private def box19941_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram120_left.bind (run row19941Orientation.signs 32 0xb6a7b654a671612060b464b0b6a7a671612060b464b0b680b6a7869460526532b671a67184b064b063206120b6a760b46052653250b140b1b671a67164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b65254b170b140b1b671b251b051))).map Grid.toRows)
private def box19941_12_gram121_run0 : Option (Grid 12) := box19941_12_gram121_run0Rows.map Grid.ofRows
private theorem box19941_12_gram121_run0_eq : (box19941_12_gram120_left.bind (run row19941Orientation.signs 32 0xb6a7b654a671612060b464b0b6a7a671612060b464b0b680b6a7869460526532b671a67184b064b063206120b6a760b46052653250b140b1b671a67164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b65254b170b140b1b671b251b051)) = box19941_12_gram121_run0 := by decide +kernel

private def box19941_12_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram121_run0.bind (run row19941Orientation.signs 23 0xb6a7b654a671612060b464b0b6a7a671612060b464b0b680b6a7869460526532b671a67184b064b063206120b6a7))).map Grid.toRows)
private def box19941_12_gram121_run32 : Option (Grid 12) := box19941_12_gram121_run32Rows.map Grid.ofRows
private theorem box19941_12_gram121_run32_eq : (box19941_12_gram121_run0.bind (run row19941Orientation.signs 23 0xb6a7b654a671612060b464b0b6a7a671612060b464b0b680b6a7869460526532b671a67184b064b063206120b6a7)) = box19941_12_gram121_run32 := by decide +kernel

private theorem box19941_12_gram121_run : box19941_12_gram120_left.bind (run row19941Orientation.signs 55 0xb6a7b654a671612060b464b0b6a7a671612060b464b0b680b6a7869460526532b671a67184b064b063206120b6a760b46052653250b140b1b671a67164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b65254b170b140b1b671b251b051) = box19941_12_gram121_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb6a7b654a671612060b464b0b6a7a671612060b464b0b680b6a7869460526532b671a67184b064b063206120b6a760b46052653250b140b1b671a67164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b65254b170b140b1b671b251b051 box19941_12_gram121_run0_eq (box19941_12_gram121_run32_eq)

private def box19941_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram121_run32 0 0 4 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram121_left : Option (Grid 12) := box19941_12_gram121_leftRows.map Grid.ofRows
private theorem box19941_12_gram121_left_eq : splitChild? row19941Orientation.signs box19941_12_gram121_run32 0 0 4 11 (31696927363952) false = box19941_12_gram121_left := by decide +kernel

private def box19941_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram121_run32 0 0 4 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram121_right : Option (Grid 12) := box19941_12_gram121_rightRows.map Grid.ofRows
private theorem box19941_12_gram121_right_eq : splitChild? row19941Orientation.signs box19941_12_gram121_run32 0 0 4 11 (31696927363952) true = box19941_12_gram121_right := by decide +kernel

private def box19941_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram121_left.bind (run row19941Orientation.signs 26 0x9084906292b18490b980908480a39062a3419231903140319384a8b3a0b343b1a0b14351a051a34143baa5b4a1b4918454b184b0))).map Grid.toRows)
private def box19941_12_gram122_run0 : Option (Grid 12) := box19941_12_gram122_run0Rows.map Grid.ofRows
private theorem box19941_12_gram122_run0_eq : (box19941_12_gram121_left.bind (run row19941Orientation.signs 26 0x9084906292b18490b980908480a39062a3419231903140319384a8b3a0b343b1a0b14351a051a34143baa5b4a1b4918454b184b0)) = box19941_12_gram122_run0 := by decide +kernel

private theorem box19941_12_gram122_run : box19941_12_gram121_left.bind (run row19941Orientation.signs 26 0x9084906292b18490b980908480a39062a3419231903140319384a8b3a0b343b1a0b14351a051a34143baa5b4a1b4918454b184b0) = box19941_12_gram122_run0 :=
  box19941_12_gram122_run0_eq

def box19941_12_gram122 : Tree 12 := .close 26 0x9084906292b18490b980908480a39062a3419231903140319384a8b3a0b343b1a0b14351a051a34143baa5b4a1b4918454b184b0
private theorem box19941_12_gram122_checked : box19941_12_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram122_run (by decide +kernel)

private def box19941_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram121_right.bind (run row19941Orientation.signs 29 0x809490629231903193b860b49184b96484b064b0b630b6a7637560b4b654b0545062a6b164b0612075baa5b4a1b461b460b4b65454b140b164b0))).map Grid.toRows)
private def box19941_12_gram123_run0 : Option (Grid 12) := box19941_12_gram123_run0Rows.map Grid.ofRows
private theorem box19941_12_gram123_run0_eq : (box19941_12_gram121_right.bind (run row19941Orientation.signs 29 0x809490629231903193b860b49184b96484b064b0b630b6a7637560b4b654b0545062a6b164b0612075baa5b4a1b461b460b4b65454b140b164b0)) = box19941_12_gram123_run0 := by decide +kernel

private theorem box19941_12_gram123_run : box19941_12_gram121_right.bind (run row19941Orientation.signs 29 0x809490629231903193b860b49184b96484b064b0b630b6a7637560b4b654b0545062a6b164b0612075baa5b4a1b461b460b4b65454b140b164b0) = box19941_12_gram123_run0 :=
  box19941_12_gram123_run0_eq

def box19941_12_gram123 : Tree 12 := .close 29 0x809490629231903193b860b49184b96484b064b0b630b6a7637560b4b654b0545062a6b164b0612075baa5b4a1b461b460b4b65454b140b164b0
private theorem box19941_12_gram123_checked : box19941_12_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram123_run (by decide +kernel)

def box19941_12_gram121 : Tree 12 := .split 55 0xb6a7b654a671612060b464b0b6a7a671612060b464b0b680b6a7869460526532b671a67184b064b063206120b6a760b46052653250b140b1b671a67164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b65254b170b140b1b671b251b051 4 11 (31696927363952) box19941_12_gram122 box19941_12_gram123
private theorem box19941_12_gram121_checked : box19941_12_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram121_run box19941_12_gram121_left_eq box19941_12_gram121_right_eq box19941_12_gram122_checked box19941_12_gram123_checked

private def box19941_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram120_right.bind (run row19941Orientation.signs 32 0x80949062926590659564653264b063b0b630b6a760b4b6546532954164b0a6306320b6a7b654a0b3a632a0b164b0b680b6a786949184a073a653a25360526532a341403184b064b0632043bab6a780736052653250b1b671a671435163206120a2b5a5b4a1b487b3a1b370b3b0736052653254b170b150b1b251b051b7316320))).map Grid.toRows)
private def box19941_12_gram124_run0 : Option (Grid 12) := box19941_12_gram124_run0Rows.map Grid.ofRows
private theorem box19941_12_gram124_run0_eq : (box19941_12_gram120_right.bind (run row19941Orientation.signs 32 0x80949062926590659564653264b063b0b630b6a760b4b6546532954164b0a6306320b6a7b654a0b3a632a0b164b0b680b6a786949184a073a653a25360526532a341403184b064b0632043bab6a780736052653250b1b671a671435163206120a2b5a5b4a1b487b3a1b370b3b0736052653254b170b150b1b251b051b7316320)) = box19941_12_gram124_run0 := by decide +kernel

private def box19941_12_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram124_run0.bind (run row19941Orientation.signs 32 0x80949062926590659564653264b063b0b630b6a760b4b6546532954164b0a6306320b6a7b654a0b3a632a0b164b0b680b6a786949184a073a653a25360526532))).map Grid.toRows)
private def box19941_12_gram124_run32 : Option (Grid 12) := box19941_12_gram124_run32Rows.map Grid.ofRows
private theorem box19941_12_gram124_run32_eq : (box19941_12_gram124_run0.bind (run row19941Orientation.signs 32 0x80949062926590659564653264b063b0b630b6a760b4b6546532954164b0a6306320b6a7b654a0b3a632a0b164b0b680b6a786949184a073a653a25360526532)) = box19941_12_gram124_run32 := by decide +kernel

private theorem box19941_12_gram124_run : box19941_12_gram120_right.bind (run row19941Orientation.signs 64 0x80949062926590659564653264b063b0b630b6a760b4b6546532954164b0a6306320b6a7b654a0b3a632a0b164b0b680b6a786949184a073a653a25360526532a341403184b064b0632043bab6a780736052653250b1b671a671435163206120a2b5a5b4a1b487b3a1b370b3b0736052653254b170b150b1b251b051b7316320) = box19941_12_gram124_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x80949062926590659564653264b063b0b630b6a760b4b6546532954164b0a6306320b6a7b654a0b3a632a0b164b0b680b6a786949184a073a653a25360526532a341403184b064b0632043bab6a780736052653250b1b671a671435163206120a2b5a5b4a1b487b3a1b370b3b0736052653254b170b150b1b251b051b7316320 box19941_12_gram124_run0_eq (box19941_12_gram124_run32_eq)

def box19941_12_gram124 : Tree 12 := .close 64 0x80949062926590659564653264b063b0b630b6a760b4b6546532954164b0a6306320b6a7b654a0b3a632a0b164b0b680b6a786949184a073a653a25360526532a341403184b064b0632043bab6a780736052653250b1b671a671435163206120a2b5a5b4a1b487b3a1b370b3b0736052653254b170b150b1b251b051b7316320
private theorem box19941_12_gram124_checked : box19941_12_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram124_run (by decide +kernel)

def box19941_12_gram120 : Tree 12 := .split 7 0x605250b18173b073708187b381b3 1 11 (78228204475852) box19941_12_gram121 box19941_12_gram124
private theorem box19941_12_gram120_checked : box19941_12_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram114_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram120_run box19941_12_gram120_left_eq box19941_12_gram120_right_eq box19941_12_gram121_checked box19941_12_gram124_checked

def box19941_12_gram114 : Tree 12 := .split 1 0xa1b4 3 11 (-126018489867709) box19941_12_gram115 box19941_12_gram120
private theorem box19941_12_gram114_checked : box19941_12_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram114_run box19941_12_gram114_left_eq box19941_12_gram114_right_eq box19941_12_gram115_checked box19941_12_gram120_checked

private def box19941_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram113_right.bind (run row19941Orientation.signs 5 0x70b474baa5b4a1b454b1))).map Grid.toRows)
private def box19941_12_gram125_run0 : Option (Grid 12) := box19941_12_gram125_run0Rows.map Grid.ofRows
private theorem box19941_12_gram125_run0_eq : (box19941_12_gram113_right.bind (run row19941Orientation.signs 5 0x70b474baa5b4a1b454b1)) = box19941_12_gram125_run0 := by decide +kernel

private theorem box19941_12_gram125_run : box19941_12_gram113_right.bind (run row19941Orientation.signs 5 0x70b474baa5b4a1b454b1) = box19941_12_gram125_run0 :=
  box19941_12_gram125_run0_eq

private def box19941_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram125_run0 0 0 3 11 (-126018489867709) false).map Grid.toRows)
private def box19941_12_gram125_left : Option (Grid 12) := box19941_12_gram125_leftRows.map Grid.ofRows
private theorem box19941_12_gram125_left_eq : splitChild? row19941Orientation.signs box19941_12_gram125_run0 0 0 3 11 (-126018489867709) false = box19941_12_gram125_left := by decide +kernel

private def box19941_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram125_run0 0 0 3 11 (-126018489867709) true).map Grid.toRows)
private def box19941_12_gram125_right : Option (Grid 12) := box19941_12_gram125_rightRows.map Grid.ofRows
private theorem box19941_12_gram125_right_eq : splitChild? row19941Orientation.signs box19941_12_gram125_run0 0 0 3 11 (-126018489867709) true = box19941_12_gram125_right := by decide +kernel

private def box19941_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram125_left.bind (run row19941Orientation.signs 26 0x61b460b464b1b6716120b6a7a653653243b063206052653250b140b16320b073605250b1708174ba71baa3b787b381b3b073b731))).map Grid.toRows)
private def box19941_12_gram126_run0 : Option (Grid 12) := box19941_12_gram126_run0Rows.map Grid.ofRows
private theorem box19941_12_gram126_run0_eq : (box19941_12_gram125_left.bind (run row19941Orientation.signs 26 0x61b460b464b1b6716120b6a7a653653243b063206052653250b140b16320b073605250b1708174ba71baa3b787b381b3b073b731)) = box19941_12_gram126_run0 := by decide +kernel

private theorem box19941_12_gram126_run : box19941_12_gram125_left.bind (run row19941Orientation.signs 26 0x61b460b464b1b6716120b6a7a653653243b063206052653250b140b16320b073605250b1708174ba71baa3b787b381b3b073b731) = box19941_12_gram126_run0 :=
  box19941_12_gram126_run0_eq

private def box19941_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram126_run0 0 0 1 11 (78228204475852) false).map Grid.toRows)
private def box19941_12_gram126_left : Option (Grid 12) := box19941_12_gram126_leftRows.map Grid.ofRows
private theorem box19941_12_gram126_left_eq : splitChild? row19941Orientation.signs box19941_12_gram126_run0 0 0 1 11 (78228204475852) false = box19941_12_gram126_left := by decide +kernel

private def box19941_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram126_run0 0 0 1 11 (78228204475852) true).map Grid.toRows)
private def box19941_12_gram126_right : Option (Grid 12) := box19941_12_gram126_rightRows.map Grid.ofRows
private theorem box19941_12_gram126_right_eq : splitChild? row19941Orientation.signs box19941_12_gram126_run0 0 0 1 11 (78228204475852) true = box19941_12_gram126_right := by decide +kernel

private def box19941_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram126_left.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b460b49764b6546052653264b0b6806370b6a760b486949184a6748073605264b150b140b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b154b150b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_12_gram127_run0 : Option (Grid 12) := box19941_12_gram127_run0Rows.map Grid.ofRows
private theorem box19941_12_gram127_run0_eq : (box19941_12_gram126_left.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b460b49764b6546052653264b0b6806370b6a760b486949184a6748073605264b150b140b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b154b150b140b1b671b051b7316120)) = box19941_12_gram127_run0 := by decide +kernel

private def box19941_12_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram127_run0.bind (run row19941Orientation.signs 16 0x80949062927197617261613061b460b49764b6546052653264b0b6806370b6a7))).map Grid.toRows)
private def box19941_12_gram127_run32 : Option (Grid 12) := box19941_12_gram127_run32Rows.map Grid.ofRows
private theorem box19941_12_gram127_run32_eq : (box19941_12_gram127_run0.bind (run row19941Orientation.signs 16 0x80949062927197617261613061b460b49764b6546052653264b0b6806370b6a7)) = box19941_12_gram127_run32 := by decide +kernel

private theorem box19941_12_gram127_run : box19941_12_gram126_left.bind (run row19941Orientation.signs 48 0x80949062927197617261613061b460b49764b6546052653264b0b6806370b6a760b486949184a6748073605264b150b140b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b154b150b140b1b671b051b7316120) = box19941_12_gram127_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x80949062927197617261613061b460b49764b6546052653264b0b6806370b6a760b486949184a6748073605264b150b140b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b154b150b140b1b671b051b7316120 box19941_12_gram127_run0_eq (box19941_12_gram127_run32_eq)

def box19941_12_gram127 : Tree 12 := .close 48 0x80949062927197617261613061b460b49764b6546052653264b0b6806370b6a760b486949184a6748073605264b150b140b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b154b150b140b1b671b051b7316120
private theorem box19941_12_gram127_checked : box19941_12_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram126_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram127_run (by decide +kernel)

private def box19941_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram126_right.bind (run row19941Orientation.signs 28 0xb16561a4a154b6a3a563a6536532a5b1b34163b063703210a3b7b6a770b3b07321536052a6b154b153b143b150b1b671b341b731b0316120))).map Grid.toRows)
private def box19941_12_gram128_run0 : Option (Grid 12) := box19941_12_gram128_run0Rows.map Grid.ofRows
private theorem box19941_12_gram128_run0_eq : (box19941_12_gram126_right.bind (run row19941Orientation.signs 28 0xb16561a4a154b6a3a563a6536532a5b1b34163b063703210a3b7b6a770b3b07321536052a6b154b153b143b150b1b671b341b731b0316120)) = box19941_12_gram128_run0 := by decide +kernel

private theorem box19941_12_gram128_run : box19941_12_gram126_right.bind (run row19941Orientation.signs 28 0xb16561a4a154b6a3a563a6536532a5b1b34163b063703210a3b7b6a770b3b07321536052a6b154b153b143b150b1b671b341b731b0316120) = box19941_12_gram128_run0 :=
  box19941_12_gram128_run0_eq

def box19941_12_gram128 : Tree 12 := .close 28 0xb16561a4a154b6a3a563a6536532a5b1b34163b063703210a3b7b6a770b3b07321536052a6b154b153b143b150b1b671b341b731b0316120
private theorem box19941_12_gram128_checked : box19941_12_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram128_run (by decide +kernel)

def box19941_12_gram126 : Tree 12 := .split 26 0x61b460b464b1b6716120b6a7a653653243b063206052653250b140b16320b073605250b1708174ba71baa3b787b381b3b073b731 1 11 (78228204475852) box19941_12_gram127 box19941_12_gram128
private theorem box19941_12_gram126_checked : box19941_12_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram125_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram126_run box19941_12_gram126_left_eq box19941_12_gram126_right_eq box19941_12_gram127_checked box19941_12_gram128_checked

private def box19941_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram125_right.bind (run row19941Orientation.signs 14 0xb07370b4b073605250b140b170b4b07340b170b4b07340b170b4b073))).map Grid.toRows)
private def box19941_12_gram129_run0 : Option (Grid 12) := box19941_12_gram129_run0Rows.map Grid.ofRows
private theorem box19941_12_gram129_run0_eq : (box19941_12_gram125_right.bind (run row19941Orientation.signs 14 0xb07370b4b073605250b140b170b4b07340b170b4b07340b170b4b073)) = box19941_12_gram129_run0 := by decide +kernel

private theorem box19941_12_gram129_run : box19941_12_gram125_right.bind (run row19941Orientation.signs 14 0xb07370b4b073605250b140b170b4b07340b170b4b07340b170b4b073) = box19941_12_gram129_run0 :=
  box19941_12_gram129_run0_eq

private def box19941_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram129_run0 0 0 1 11 (78228204475852) false).map Grid.toRows)
private def box19941_12_gram129_left : Option (Grid 12) := box19941_12_gram129_leftRows.map Grid.ofRows
private theorem box19941_12_gram129_left_eq : splitChild? row19941Orientation.signs box19941_12_gram129_run0 0 0 1 11 (78228204475852) false = box19941_12_gram129_left := by decide +kernel

private def box19941_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram129_run0 0 0 1 11 (78228204475852) true).map Grid.toRows)
private def box19941_12_gram129_right : Option (Grid 12) := box19941_12_gram129_rightRows.map Grid.ofRows
private theorem box19941_12_gram129_right_eq : splitChild? row19941Orientation.signs box19941_12_gram129_run0 0 0 1 11 (78228204475852) true = box19941_12_gram129_right := by decide +kernel

private def box19941_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram129_left.bind (run row19941Orientation.signs 32 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532a6b164b0b6806370b6a761b460b486946052a6b150b140b1703184b064b0b680612071bab6a761b460b48694b073a6536052653250b140b1b671a34184b064b0b7306320612071bab6a760b4b073a65360526532a5b150b140b1b6714351b7306320612071baa1b4b073b6526052653254b1a3b170b150b1b251b051b7316320))).map Grid.toRows)
private def box19941_12_gram130_run0 : Option (Grid 12) := box19941_12_gram130_run0Rows.map Grid.ofRows
private theorem box19941_12_gram130_run0_eq : (box19941_12_gram129_left.bind (run row19941Orientation.signs 32 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532a6b164b0b6806370b6a761b460b486946052a6b150b140b1703184b064b0b680612071bab6a761b460b48694b073a6536052653250b140b1b671a34184b064b0b7306320612071bab6a760b4b073a65360526532a5b150b140b1b6714351b7306320612071baa1b4b073b6526052653254b1a3b170b150b1b251b051b7316320)) = box19941_12_gram130_run0 := by decide +kernel

private def box19941_12_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram130_run0.bind (run row19941Orientation.signs 32 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532a6b164b0b6806370b6a761b460b486946052a6b150b140b1703184b064b0b680612071bab6a761b460b48694b073a6536052653250b140b1b671a34184b064b0))).map Grid.toRows)
private def box19941_12_gram130_run32 : Option (Grid 12) := box19941_12_gram130_run32Rows.map Grid.ofRows
private theorem box19941_12_gram130_run32_eq : (box19941_12_gram130_run0.bind (run row19941Orientation.signs 32 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532a6b164b0b6806370b6a761b460b486946052a6b150b140b1703184b064b0b680612071bab6a761b460b48694b073a6536052653250b140b1b671a34184b064b0)) = box19941_12_gram130_run32 := by decide +kernel

private def box19941_12_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram130_run32.bind (run row19941Orientation.signs 27 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532))).map Grid.toRows)
private def box19941_12_gram130_run64 : Option (Grid 12) := box19941_12_gram130_run64Rows.map Grid.ofRows
private theorem box19941_12_gram130_run64_eq : (box19941_12_gram130_run32.bind (run row19941Orientation.signs 27 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532)) = box19941_12_gram130_run64 := by decide +kernel

private theorem box19941_12_gram130_run : box19941_12_gram129_left.bind (run row19941Orientation.signs 91 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532a6b164b0b6806370b6a761b460b486946052a6b150b140b1703184b064b0b680612071bab6a761b460b48694b073a6536052653250b140b1b671a34184b064b0b7306320612071bab6a760b4b073a65360526532a5b150b140b1b6714351b7306320612071baa1b4b073b6526052653254b1a3b170b150b1b251b051b7316320) = box19941_12_gram130_run64 :=
  run_from_eq row19941Orientation.signs 32 59 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532a6b164b0b6806370b6a761b460b486946052a6b150b140b1703184b064b0b680612071bab6a761b460b48694b073a6536052653250b140b1b671a34184b064b0b7306320612071bab6a760b4b073a65360526532a5b150b140b1b6714351b7306320612071baa1b4b073b6526052653254b1a3b170b150b1b251b051b7316320 box19941_12_gram130_run0_eq (run_from_eq row19941Orientation.signs 32 27 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532a6b164b0b6806370b6a761b460b486946052a6b150b140b1703184b064b0b680612071bab6a761b460b48694b073a6536052653250b140b1b671a34184b064b0 box19941_12_gram130_run32_eq (box19941_12_gram130_run64_eq))

def box19941_12_gram130 : Tree 12 := .close 91 0xb06360526532b6a1b06163b061b0b640b63061b460b4b654b05450626052653264b1b6a163b061b0b630b6a761b460b4b65460526532a6b164b0b6806370b6a761b460b486946052a6b150b140b1703184b064b0b680612071bab6a761b460b48694b073a6536052653250b140b1b671a34184b064b0b7306320612071bab6a760b4b073a65360526532a5b150b140b1b6714351b7306320612071baa1b4b073b6526052653254b1a3b170b150b1b251b051b7316320
private theorem box19941_12_gram130_checked : box19941_12_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram129_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram130_run (by decide +kernel)

private def box19941_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram129_right.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a15061b651603163b0613061ba60b4b654b054b06350626052653264b063b0b630b6a760b4b65460526532a6b164b0b6806180b6a761b48694a653a34184b064b06320b6a781738073a65360526532a5b1a3b150b140b1b671435163206120a1b487b381b370b3b0736052653254b170b150b1b051b7316320))).map Grid.toRows)
private def box19941_12_gram131_run0 : Option (Grid 12) := box19941_12_gram131_run0Rows.map Grid.ofRows
private theorem box19941_12_gram131_run0_eq : (box19941_12_gram129_right.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a15061b651603163b0613061ba60b4b654b054b06350626052653264b063b0b630b6a760b4b65460526532a6b164b0b6806180b6a761b48694a653a34184b064b06320b6a781738073a65360526532a5b1a3b150b140b1b671435163206120a1b487b381b370b3b0736052653254b170b150b1b051b7316320)) = box19941_12_gram131_run0 := by decide +kernel

private def box19941_12_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram131_run0.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a15061b651603163b0613061ba60b4b654b054b06350626052653264b063b0b630b6a760b4b65460526532a6b164b0b6806180b6a761b48694))).map Grid.toRows)
private def box19941_12_gram131_run32 : Option (Grid 12) := box19941_12_gram131_run32Rows.map Grid.ofRows
private theorem box19941_12_gram131_run32_eq : (box19941_12_gram131_run0.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a15061b651603163b0613061ba60b4b654b054b06350626052653264b063b0b630b6a760b4b65460526532a6b164b0b6806180b6a761b48694)) = box19941_12_gram131_run32 := by decide +kernel

private def box19941_12_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram131_run32.bind (run row19941Orientation.signs 1 0x6052))).map Grid.toRows)
private def box19941_12_gram131_run64 : Option (Grid 12) := box19941_12_gram131_run64Rows.map Grid.ofRows
private theorem box19941_12_gram131_run64_eq : (box19941_12_gram131_run32.bind (run row19941Orientation.signs 1 0x6052)) = box19941_12_gram131_run64 := by decide +kernel

private theorem box19941_12_gram131_run : box19941_12_gram129_right.bind (run row19941Orientation.signs 65 0x6052653265b150b1b6a15061b651603163b0613061ba60b4b654b054b06350626052653264b063b0b630b6a760b4b65460526532a6b164b0b6806180b6a761b48694a653a34184b064b06320b6a781738073a65360526532a5b1a3b150b140b1b671435163206120a1b487b381b370b3b0736052653254b170b150b1b051b7316320) = box19941_12_gram131_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x6052653265b150b1b6a15061b651603163b0613061ba60b4b654b054b06350626052653264b063b0b630b6a760b4b65460526532a6b164b0b6806180b6a761b48694a653a34184b064b06320b6a781738073a65360526532a5b1a3b150b140b1b671435163206120a1b487b381b370b3b0736052653254b170b150b1b051b7316320 box19941_12_gram131_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x6052653265b150b1b6a15061b651603163b0613061ba60b4b654b054b06350626052653264b063b0b630b6a760b4b65460526532a6b164b0b6806180b6a761b48694 box19941_12_gram131_run32_eq (box19941_12_gram131_run64_eq))

def box19941_12_gram131 : Tree 12 := .close 65 0x6052653265b150b1b6a15061b651603163b0613061ba60b4b654b054b06350626052653264b063b0b630b6a760b4b65460526532a6b164b0b6806180b6a761b48694a653a34184b064b06320b6a781738073a65360526532a5b1a3b150b140b1b671435163206120a1b487b381b370b3b0736052653254b170b150b1b051b7316320
private theorem box19941_12_gram131_checked : box19941_12_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram129_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram131_run (by decide +kernel)

def box19941_12_gram129 : Tree 12 := .split 14 0xb07370b4b073605250b140b170b4b07340b170b4b07340b170b4b073 1 11 (78228204475852) box19941_12_gram130 box19941_12_gram131
private theorem box19941_12_gram129_checked : box19941_12_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram129_run box19941_12_gram129_left_eq box19941_12_gram129_right_eq box19941_12_gram130_checked box19941_12_gram131_checked

def box19941_12_gram125 : Tree 12 := .split 5 0x70b474baa5b4a1b454b1 3 11 (-126018489867709) box19941_12_gram126 box19941_12_gram129
private theorem box19941_12_gram125_checked : box19941_12_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram125_run box19941_12_gram125_left_eq box19941_12_gram125_right_eq box19941_12_gram126_checked box19941_12_gram129_checked

def box19941_12_gram113 : Tree 12 := .split 2 0xb051b731 4 11 (43329746641927) box19941_12_gram114 box19941_12_gram125
theorem box19941_12_gram113_checked : box19941_12_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram113_run box19941_12_gram113_left_eq box19941_12_gram113_right_eq box19941_12_gram114_checked box19941_12_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
