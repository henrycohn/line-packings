module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_9_gram96_run : box21995_9_gram80_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram80_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram80_right

private def box21995_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram80_right 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box21995_9_gram96_left : Option (Grid 12) := box21995_9_gram96_leftRows.map Grid.ofRows
private theorem box21995_9_gram96_left_eq : splitChild? row21995Orientation.signs box21995_9_gram80_right 0 0 0 5 (175242808594945) false = box21995_9_gram96_left := by decide +kernel

private def box21995_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram80_right 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box21995_9_gram96_right : Option (Grid 12) := box21995_9_gram96_rightRows.map Grid.ofRows
private theorem box21995_9_gram96_right_eq : splitChild? row21995Orientation.signs box21995_9_gram80_right 0 0 0 5 (175242808594945) true = box21995_9_gram96_right := by decide +kernel

private def box21995_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram96_left.bind (run row21995Orientation.signs 8 0x21303210213032102130321021505310))).map Grid.toRows)
private def box21995_9_gram97_run0 : Option (Grid 12) := box21995_9_gram97_run0Rows.map Grid.ofRows
private theorem box21995_9_gram97_run0_eq : (box21995_9_gram96_left.bind (run row21995Orientation.signs 8 0x21303210213032102130321021505310)) = box21995_9_gram97_run0 := by decide +kernel

private theorem box21995_9_gram97_run : box21995_9_gram96_left.bind (run row21995Orientation.signs 8 0x21303210213032102130321021505310) = box21995_9_gram97_run0 :=
  box21995_9_gram97_run0_eq

private def box21995_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram97_run0 0 0 1 11 (109150172965075) false).map Grid.toRows)
private def box21995_9_gram97_left : Option (Grid 12) := box21995_9_gram97_leftRows.map Grid.ofRows
private theorem box21995_9_gram97_left_eq : splitChild? row21995Orientation.signs box21995_9_gram97_run0 0 0 1 11 (109150172965075) false = box21995_9_gram97_left := by decide +kernel

private def box21995_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram97_run0 0 0 1 11 (109150172965075) true).map Grid.toRows)
private def box21995_9_gram97_right : Option (Grid 12) := box21995_9_gram97_rightRows.map Grid.ofRows
private theorem box21995_9_gram97_right_eq : splitChild? row21995Orientation.signs box21995_9_gram97_run0 0 0 1 11 (109150172965075) true = box21995_9_gram97_right := by decide +kernel

private def box21995_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram97_left.bind (run row21995Orientation.signs 15 0x7385753285b173858153753285b173858153753285b1b6907385b251b051))).map Grid.toRows)
private def box21995_9_gram98_run0 : Option (Grid 12) := box21995_9_gram98_run0Rows.map Grid.ofRows
private theorem box21995_9_gram98_run0_eq : (box21995_9_gram97_left.bind (run row21995Orientation.signs 15 0x7385753285b173858153753285b173858153753285b1b6907385b251b051)) = box21995_9_gram98_run0 := by decide +kernel

private theorem box21995_9_gram98_run : box21995_9_gram97_left.bind (run row21995Orientation.signs 15 0x7385753285b173858153753285b173858153753285b1b6907385b251b051) = box21995_9_gram98_run0 :=
  box21995_9_gram98_run0_eq

private def box21995_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram98_run0 0 0 0 5 (169869569659462) false).map Grid.toRows)
private def box21995_9_gram98_left : Option (Grid 12) := box21995_9_gram98_leftRows.map Grid.ofRows
private theorem box21995_9_gram98_left_eq : splitChild? row21995Orientation.signs box21995_9_gram98_run0 0 0 0 5 (169869569659462) false = box21995_9_gram98_left := by decide +kernel

private def box21995_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram98_run0 0 0 0 5 (169869569659462) true).map Grid.toRows)
private def box21995_9_gram98_right : Option (Grid 12) := box21995_9_gram98_rightRows.map Grid.ofRows
private theorem box21995_9_gram98_right_eq : splitChild? row21995Orientation.signs box21995_9_gram98_run0 0 0 0 5 (169869569659462) true = box21995_9_gram98_right := by decide +kernel

private def box21995_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram98_left.bind (run row21995Orientation.signs 32 0xb1a7a197a16461b2b7327132b781b251b321a6b091b0b6902130321097b873b8a087738598b380b37053a8b2a0b260b2b732713282b1b351b251b051b32121505310))).map Grid.toRows)
private def box21995_9_gram99_run0 : Option (Grid 12) := box21995_9_gram99_run0Rows.map Grid.ofRows
private theorem box21995_9_gram99_run0_eq : (box21995_9_gram98_left.bind (run row21995Orientation.signs 32 0xb1a7a197a16461b2b7327132b781b251b321a6b091b0b6902130321097b873b8a087738598b380b37053a8b2a0b260b2b732713282b1b351b251b051b32121505310)) = box21995_9_gram99_run0 := by decide +kernel

private def box21995_9_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram99_run0.bind (run row21995Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box21995_9_gram99_run32 : Option (Grid 12) := box21995_9_gram99_run32Rows.map Grid.ofRows
private theorem box21995_9_gram99_run32_eq : (box21995_9_gram99_run0.bind (run row21995Orientation.signs 1 0xb1a7)) = box21995_9_gram99_run32 := by decide +kernel

private theorem box21995_9_gram99_run : box21995_9_gram98_left.bind (run row21995Orientation.signs 33 0xb1a7a197a16461b2b7327132b781b251b321a6b091b0b6902130321097b873b8a087738598b380b37053a8b2a0b260b2b732713282b1b351b251b051b32121505310) = box21995_9_gram99_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb1a7a197a16461b2b7327132b781b251b321a6b091b0b6902130321097b873b8a087738598b380b37053a8b2a0b260b2b732713282b1b351b251b051b32121505310 box21995_9_gram99_run0_eq (box21995_9_gram99_run32_eq)

def box21995_9_gram99 : Tree 12 := .close 33 0xb1a7a197a16461b2b7327132b781b251b321a6b091b0b6902130321097b873b8a087738598b380b37053a8b2a0b260b2b732713282b1b351b251b051b32121505310
private theorem box21995_9_gram99_checked : box21995_9_gram99.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram98_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram99_run (by decide +kernel)

private def box21995_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram98_right.bind (run row21995Orientation.signs 32 0xb264b283b382b46242b1b281b4718271b751b321b69021307120321074ba71baa164815361b260b2b7327491b781b251b321a6b091b0b690b46094602130321097b8a087738598b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram100_run0 : Option (Grid 12) := box21995_9_gram100_run0Rows.map Grid.ofRows
private theorem box21995_9_gram100_run0_eq : (box21995_9_gram98_right.bind (run row21995Orientation.signs 32 0xb264b283b382b46242b1b281b4718271b751b321b69021307120321074ba71baa164815361b260b2b7327491b781b251b321a6b091b0b690b46094602130321097b8a087738598b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310)) = box21995_9_gram100_run0 := by decide +kernel

private def box21995_9_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram100_run0.bind (run row21995Orientation.signs 18 0xb264b283b382b46242b1b281b4718271b751b321b69021307120321074ba71baa1648153))).map Grid.toRows)
private def box21995_9_gram100_run32 : Option (Grid 12) := box21995_9_gram100_run32Rows.map Grid.ofRows
private theorem box21995_9_gram100_run32_eq : (box21995_9_gram100_run0.bind (run row21995Orientation.signs 18 0xb264b283b382b46242b1b281b4718271b751b321b69021307120321074ba71baa1648153)) = box21995_9_gram100_run32 := by decide +kernel

private theorem box21995_9_gram100_run : box21995_9_gram98_right.bind (run row21995Orientation.signs 50 0xb264b283b382b46242b1b281b4718271b751b321b69021307120321074ba71baa164815361b260b2b7327491b781b251b321a6b091b0b690b46094602130321097b8a087738598b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310) = box21995_9_gram100_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb264b283b382b46242b1b281b4718271b751b321b69021307120321074ba71baa164815361b260b2b7327491b781b251b321a6b091b0b690b46094602130321097b8a087738598b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310 box21995_9_gram100_run0_eq (box21995_9_gram100_run32_eq)

def box21995_9_gram100 : Tree 12 := .close 50 0xb264b283b382b46242b1b281b4718271b751b321b69021307120321074ba71baa164815361b260b2b7327491b781b251b321a6b091b0b690b46094602130321097b8a087738598b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310
private theorem box21995_9_gram100_checked : box21995_9_gram100.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram100_run (by decide +kernel)

def box21995_9_gram98 : Tree 12 := .split 15 0x7385753285b173858153753285b173858153753285b1b6907385b251b051 0 5 (169869569659462) box21995_9_gram99 box21995_9_gram100
private theorem box21995_9_gram98_checked : box21995_9_gram98.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram97_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram98_run box21995_9_gram98_left_eq box21995_9_gram98_right_eq box21995_9_gram99_checked box21995_9_gram100_checked

private def box21995_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram97_right.bind (run row21995Orientation.signs 16 0xb46060b2b690738560b27532b690738560b27532b690738575327385b251b051))).map Grid.toRows)
private def box21995_9_gram101_run0 : Option (Grid 12) := box21995_9_gram101_run0Rows.map Grid.ofRows
private theorem box21995_9_gram101_run0_eq : (box21995_9_gram97_right.bind (run row21995Orientation.signs 16 0xb46060b2b690738560b27532b690738560b27532b690738575327385b251b051)) = box21995_9_gram101_run0 := by decide +kernel

private theorem box21995_9_gram101_run : box21995_9_gram97_right.bind (run row21995Orientation.signs 16 0xb46060b2b690738560b27532b690738560b27532b690738575327385b251b051) = box21995_9_gram101_run0 :=
  box21995_9_gram101_run0_eq

private def box21995_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram101_run0 0 0 0 5 (169869569659462) false).map Grid.toRows)
private def box21995_9_gram101_left : Option (Grid 12) := box21995_9_gram101_leftRows.map Grid.ofRows
private theorem box21995_9_gram101_left_eq : splitChild? row21995Orientation.signs box21995_9_gram101_run0 0 0 0 5 (169869569659462) false = box21995_9_gram101_left := by decide +kernel

private def box21995_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram101_run0 0 0 0 5 (169869569659462) true).map Grid.toRows)
private def box21995_9_gram101_right : Option (Grid 12) := box21995_9_gram101_rightRows.map Grid.ofRows
private theorem box21995_9_gram101_right_eq : splitChild? row21995Orientation.signs box21995_9_gram101_run0 0 0 0 5 (169869569659462) true = box21995_9_gram101_right := by decide +kernel

private def box21995_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram101_left.bind (run row21995Orientation.signs 32 0x91a7a164716461b276527642753242b1b491749197819471b2519741a6b091b0b690b4609460813021307120321074ba97b873b8a08798b380b37053a8b265b2a0b260b2b7327532713282b190b1b351b251b051b32121505310))).map Grid.toRows)
private def box21995_9_gram102_run0 : Option (Grid 12) := box21995_9_gram102_run0Rows.map Grid.ofRows
private theorem box21995_9_gram102_run0_eq : (box21995_9_gram101_left.bind (run row21995Orientation.signs 32 0x91a7a164716461b276527642753242b1b491749197819471b2519741a6b091b0b690b4609460813021307120321074ba97b873b8a08798b380b37053a8b265b2a0b260b2b7327532713282b190b1b351b251b051b32121505310)) = box21995_9_gram102_run0 := by decide +kernel

private def box21995_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram102_run0.bind (run row21995Orientation.signs 13 0x91a7a164716461b276527642753242b1b491749197819471b251))).map Grid.toRows)
private def box21995_9_gram102_run32 : Option (Grid 12) := box21995_9_gram102_run32Rows.map Grid.ofRows
private theorem box21995_9_gram102_run32_eq : (box21995_9_gram102_run0.bind (run row21995Orientation.signs 13 0x91a7a164716461b276527642753242b1b491749197819471b251)) = box21995_9_gram102_run32 := by decide +kernel

private theorem box21995_9_gram102_run : box21995_9_gram101_left.bind (run row21995Orientation.signs 45 0x91a7a164716461b276527642753242b1b491749197819471b2519741a6b091b0b690b4609460813021307120321074ba97b873b8a08798b380b37053a8b265b2a0b260b2b7327532713282b190b1b351b251b051b32121505310) = box21995_9_gram102_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x91a7a164716461b276527642753242b1b491749197819471b2519741a6b091b0b690b4609460813021307120321074ba97b873b8a08798b380b37053a8b265b2a0b260b2b7327532713282b190b1b351b251b051b32121505310 box21995_9_gram102_run0_eq (box21995_9_gram102_run32_eq)

def box21995_9_gram102 : Tree 12 := .close 45 0x91a7a164716461b276527642753242b1b491749197819471b2519741a6b091b0b690b4609460813021307120321074ba97b873b8a08798b380b37053a8b265b2a0b260b2b7327532713282b190b1b351b251b051b32121505310
private theorem box21995_9_gram102_checked : box21995_9_gram102.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram101_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram102_run (by decide +kernel)

private def box21995_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram101_right.bind (run row21995Orientation.signs 32 0x978198719741946074ba71baa194a16461b260b2b7329471b251b321a6b091b0b690b46094602130b7207120321074ba97b8a087738598b380b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram103_run0 : Option (Grid 12) := box21995_9_gram103_run0Rows.map Grid.ofRows
private theorem box21995_9_gram103_run0_eq : (box21995_9_gram101_right.bind (run row21995Orientation.signs 32 0x978198719741946074ba71baa194a16461b260b2b7329471b251b321a6b091b0b690b46094602130b7207120321074ba97b8a087738598b380b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310)) = box21995_9_gram103_run0 := by decide +kernel

private def box21995_9_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram103_run0.bind (run row21995Orientation.signs 12 0x978198719741946074ba71baa194a16461b260b2b7329471))).map Grid.toRows)
private def box21995_9_gram103_run32 : Option (Grid 12) := box21995_9_gram103_run32Rows.map Grid.ofRows
private theorem box21995_9_gram103_run32_eq : (box21995_9_gram103_run0.bind (run row21995Orientation.signs 12 0x978198719741946074ba71baa194a16461b260b2b7329471)) = box21995_9_gram103_run32 := by decide +kernel

private theorem box21995_9_gram103_run : box21995_9_gram101_right.bind (run row21995Orientation.signs 44 0x978198719741946074ba71baa194a16461b260b2b7329471b251b321a6b091b0b690b46094602130b7207120321074ba97b8a087738598b380b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310) = box21995_9_gram103_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x978198719741946074ba71baa194a16461b260b2b7329471b251b321a6b091b0b690b46094602130b7207120321074ba97b8a087738598b380b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310 box21995_9_gram103_run0_eq (box21995_9_gram103_run32_eq)

def box21995_9_gram103 : Tree 12 := .close 44 0x978198719741946074ba71baa194a16461b260b2b7329471b251b321a6b091b0b690b46094602130b7207120321074ba97b8a087738598b380b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310
private theorem box21995_9_gram103_checked : box21995_9_gram103.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram101_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram103_run (by decide +kernel)

def box21995_9_gram101 : Tree 12 := .split 16 0xb46060b2b690738560b27532b690738560b27532b690738575327385b251b051 0 5 (169869569659462) box21995_9_gram102 box21995_9_gram103
private theorem box21995_9_gram101_checked : box21995_9_gram101.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram97_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram101_run box21995_9_gram101_left_eq box21995_9_gram101_right_eq box21995_9_gram102_checked box21995_9_gram103_checked

def box21995_9_gram97 : Tree 12 := .split 8 0x21303210213032102130321021505310 1 11 (109150172965075) box21995_9_gram98 box21995_9_gram101
private theorem box21995_9_gram97_checked : box21995_9_gram97.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram96_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram97_run box21995_9_gram97_left_eq box21995_9_gram97_right_eq box21995_9_gram98_checked box21995_9_gram101_checked

private def box21995_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram96_right.bind (run row21995Orientation.signs 2 0x32505310))).map Grid.toRows)
private def box21995_9_gram104_run0 : Option (Grid 12) := box21995_9_gram104_run0Rows.map Grid.ofRows
private theorem box21995_9_gram104_run0_eq : (box21995_9_gram96_right.bind (run row21995Orientation.signs 2 0x32505310)) = box21995_9_gram104_run0 := by decide +kernel

private theorem box21995_9_gram104_run : box21995_9_gram96_right.bind (run row21995Orientation.signs 2 0x32505310) = box21995_9_gram104_run0 :=
  box21995_9_gram104_run0_eq

private def box21995_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram104_run0 0 0 1 11 (109150172965075) false).map Grid.toRows)
private def box21995_9_gram104_left : Option (Grid 12) := box21995_9_gram104_leftRows.map Grid.ofRows
private theorem box21995_9_gram104_left_eq : splitChild? row21995Orientation.signs box21995_9_gram104_run0 0 0 1 11 (109150172965075) false = box21995_9_gram104_left := by decide +kernel

private def box21995_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram104_run0 0 0 1 11 (109150172965075) true).map Grid.toRows)
private def box21995_9_gram104_right : Option (Grid 12) := box21995_9_gram104_rightRows.map Grid.ofRows
private theorem box21995_9_gram104_right_eq : splitChild? row21995Orientation.signs box21995_9_gram104_run0 0 0 1 11 (109150172965075) true = box21995_9_gram104_right := by decide +kernel

private def box21995_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram104_left.bind (run row21995Orientation.signs 8 0x73857532738575327385b69085b1b051))).map Grid.toRows)
private def box21995_9_gram105_run0 : Option (Grid 12) := box21995_9_gram105_run0Rows.map Grid.ofRows
private theorem box21995_9_gram105_run0_eq : (box21995_9_gram104_left.bind (run row21995Orientation.signs 8 0x73857532738575327385b69085b1b051)) = box21995_9_gram105_run0 := by decide +kernel

private theorem box21995_9_gram105_run : box21995_9_gram104_left.bind (run row21995Orientation.signs 8 0x73857532738575327385b69085b1b051) = box21995_9_gram105_run0 :=
  box21995_9_gram105_run0_eq

private def box21995_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram105_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram105_left : Option (Grid 12) := box21995_9_gram105_leftRows.map Grid.ofRows
private theorem box21995_9_gram105_left_eq : splitChild? row21995Orientation.signs box21995_9_gram105_run0 0 0 0 5 (180616047530427) false = box21995_9_gram105_left := by decide +kernel

private def box21995_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram105_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram105_right : Option (Grid 12) := box21995_9_gram105_rightRows.map Grid.ofRows
private theorem box21995_9_gram105_right_eq : splitChild? row21995Orientation.signs box21995_9_gram105_run0 0 0 0 5 (180616047530427) true = box21995_9_gram105_right := by decide +kernel

private def box21995_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram105_left.bind (run row21995Orientation.signs 32 0xb164b481b471b4518475753285b18491b781947154717451946074ba71ba97b87385a164815361b2b732753285b154b1b781a6b0b690b460a087738581537053a8b260b27532713285b191b0b690b720712084103210738598b380b3825381537053a0b260b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram106_run0 : Option (Grid 12) := box21995_9_gram106_run0Rows.map Grid.ofRows
private theorem box21995_9_gram106_run0_eq : (box21995_9_gram105_left.bind (run row21995Orientation.signs 32 0xb164b481b471b4518475753285b18491b781947154717451946074ba71ba97b87385a164815361b2b732753285b154b1b781a6b0b690b460a087738581537053a8b260b27532713285b191b0b690b720712084103210738598b380b3825381537053a0b260b27532b351b251b051325021505310)) = box21995_9_gram106_run0 := by decide +kernel

private def box21995_9_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram106_run0.bind (run row21995Orientation.signs 26 0xb164b481b471b4518475753285b18491b781947154717451946074ba71ba97b87385a164815361b2b732753285b154b1b781a6b0))).map Grid.toRows)
private def box21995_9_gram106_run32 : Option (Grid 12) := box21995_9_gram106_run32Rows.map Grid.ofRows
private theorem box21995_9_gram106_run32_eq : (box21995_9_gram106_run0.bind (run row21995Orientation.signs 26 0xb164b481b471b4518475753285b18491b781947154717451946074ba71ba97b87385a164815361b2b732753285b154b1b781a6b0)) = box21995_9_gram106_run32 := by decide +kernel

private theorem box21995_9_gram106_run : box21995_9_gram105_left.bind (run row21995Orientation.signs 58 0xb164b481b471b4518475753285b18491b781947154717451946074ba71ba97b87385a164815361b2b732753285b154b1b781a6b0b690b460a087738581537053a8b260b27532713285b191b0b690b720712084103210738598b380b3825381537053a0b260b27532b351b251b051325021505310) = box21995_9_gram106_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xb164b481b471b4518475753285b18491b781947154717451946074ba71ba97b87385a164815361b2b732753285b154b1b781a6b0b690b460a087738581537053a8b260b27532713285b191b0b690b720712084103210738598b380b3825381537053a0b260b27532b351b251b051325021505310 box21995_9_gram106_run0_eq (box21995_9_gram106_run32_eq)

def box21995_9_gram106 : Tree 12 := .close 58 0xb164b481b471b4518475753285b18491b781947154717451946074ba71ba97b87385a164815361b2b732753285b154b1b781a6b0b690b460a087738581537053a8b260b27532713285b191b0b690b720712084103210738598b380b3825381537053a0b260b27532b351b251b051325021505310
private theorem box21995_9_gram106_checked : box21995_9_gram106.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram105_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram106_run (by decide +kernel)

private def box21995_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram105_right.bind (run row21995Orientation.signs 24 0xb690b460738582b360b2705275327132b690b72071203210738580537053a0b260b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram107_run0 : Option (Grid 12) := box21995_9_gram107_run0Rows.map Grid.ofRows
private theorem box21995_9_gram107_run0_eq : (box21995_9_gram105_right.bind (run row21995Orientation.signs 24 0xb690b460738582b360b2705275327132b690b72071203210738580537053a0b260b27532b351b251b051325021505310)) = box21995_9_gram107_run0 := by decide +kernel

private theorem box21995_9_gram107_run : box21995_9_gram105_right.bind (run row21995Orientation.signs 24 0xb690b460738582b360b2705275327132b690b72071203210738580537053a0b260b27532b351b251b051325021505310) = box21995_9_gram107_run0 :=
  box21995_9_gram107_run0_eq

private def box21995_9_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram107_run0 0 0 1 11 (106289080761636) false).map Grid.toRows)
private def box21995_9_gram107_left : Option (Grid 12) := box21995_9_gram107_leftRows.map Grid.ofRows
private theorem box21995_9_gram107_left_eq : splitChild? row21995Orientation.signs box21995_9_gram107_run0 0 0 1 11 (106289080761636) false = box21995_9_gram107_left := by decide +kernel

private def box21995_9_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram107_run0 0 0 1 11 (106289080761636) true).map Grid.toRows)
private def box21995_9_gram107_right : Option (Grid 12) := box21995_9_gram107_rightRows.map Grid.ofRows
private theorem box21995_9_gram107_right_eq : splitChild? row21995Orientation.signs box21995_9_gram107_run0 0 0 1 11 (106289080761636) true = box21995_9_gram107_right := by decide +kernel

private def box21995_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram107_left.bind (run row21995Orientation.signs 32 0x43214296437592837532947154718271435174ba71ba97b87385a16498b385b361b2b7327532a6b091b0b690b4609460b310a087738580b3a8b2a0b260b2753285b154b1b781b351b251b051))).map Grid.toRows)
private def box21995_9_gram108_run0 : Option (Grid 12) := box21995_9_gram108_run0Rows.map Grid.ofRows
private theorem box21995_9_gram108_run0_eq : (box21995_9_gram107_left.bind (run row21995Orientation.signs 32 0x43214296437592837532947154718271435174ba71ba97b87385a16498b385b361b2b7327532a6b091b0b690b4609460b310a087738580b3a8b2a0b260b2753285b154b1b781b351b251b051)) = box21995_9_gram108_run0 := by decide +kernel

private def box21995_9_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram108_run0.bind (run row21995Orientation.signs 6 0x432142964375928375329471))).map Grid.toRows)
private def box21995_9_gram108_run32 : Option (Grid 12) := box21995_9_gram108_run32Rows.map Grid.ofRows
private theorem box21995_9_gram108_run32_eq : (box21995_9_gram108_run0.bind (run row21995Orientation.signs 6 0x432142964375928375329471)) = box21995_9_gram108_run32 := by decide +kernel

private theorem box21995_9_gram108_run : box21995_9_gram107_left.bind (run row21995Orientation.signs 38 0x43214296437592837532947154718271435174ba71ba97b87385a16498b385b361b2b7327532a6b091b0b690b4609460b310a087738580b3a8b2a0b260b2753285b154b1b781b351b251b051) = box21995_9_gram108_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x43214296437592837532947154718271435174ba71ba97b87385a16498b385b361b2b7327532a6b091b0b690b4609460b310a087738580b3a8b2a0b260b2753285b154b1b781b351b251b051 box21995_9_gram108_run0_eq (box21995_9_gram108_run32_eq)

def box21995_9_gram108 : Tree 12 := .close 38 0x43214296437592837532947154718271435174ba71ba97b87385a16498b385b361b2b7327532a6b091b0b690b4609460b310a087738580b3a8b2a0b260b2753285b154b1b781b351b251b051
private theorem box21995_9_gram108_checked : box21995_9_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram107_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram108_run (by decide +kernel)

private def box21995_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram107_right.bind (run row21995Orientation.signs 32 0xb16461b2b64242b1b481b4718471b451813074ba71baa18784757194a16485b380b361b2b7328491749154718451a6b091b0b690b460946081308410b31074ba97b8a087738598b380b3a8b260b2b732753285b174b154b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram109_run0 : Option (Grid 12) := box21995_9_gram109_run0Rows.map Grid.ofRows
private theorem box21995_9_gram109_run0_eq : (box21995_9_gram107_right.bind (run row21995Orientation.signs 32 0xb16461b2b64242b1b481b4718471b451813074ba71baa18784757194a16485b380b361b2b7328491749154718451a6b091b0b690b460946081308410b31074ba97b8a087738598b380b3a8b260b2b732753285b174b154b1b351b251b051)) = box21995_9_gram109_run0 := by decide +kernel

private def box21995_9_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram109_run0.bind (run row21995Orientation.signs 15 0xb16461b2b64242b1b481b4718471b451813074ba71baa18784757194a164))).map Grid.toRows)
private def box21995_9_gram109_run32 : Option (Grid 12) := box21995_9_gram109_run32Rows.map Grid.ofRows
private theorem box21995_9_gram109_run32_eq : (box21995_9_gram109_run0.bind (run row21995Orientation.signs 15 0xb16461b2b64242b1b481b4718471b451813074ba71baa18784757194a164)) = box21995_9_gram109_run32 := by decide +kernel

private theorem box21995_9_gram109_run : box21995_9_gram107_right.bind (run row21995Orientation.signs 47 0xb16461b2b64242b1b481b4718471b451813074ba71baa18784757194a16485b380b361b2b7328491749154718451a6b091b0b690b460946081308410b31074ba97b8a087738598b380b3a8b260b2b732753285b174b154b1b351b251b051) = box21995_9_gram109_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb16461b2b64242b1b481b4718471b451813074ba71baa18784757194a16485b380b361b2b7328491749154718451a6b091b0b690b460946081308410b31074ba97b8a087738598b380b3a8b260b2b732753285b174b154b1b351b251b051 box21995_9_gram109_run0_eq (box21995_9_gram109_run32_eq)

def box21995_9_gram109 : Tree 12 := .close 47 0xb16461b2b64242b1b481b4718471b451813074ba71baa18784757194a16485b380b361b2b7328491749154718451a6b091b0b690b460946081308410b31074ba97b8a087738598b380b3a8b260b2b732753285b174b154b1b351b251b051
private theorem box21995_9_gram109_checked : box21995_9_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram107_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram109_run (by decide +kernel)

def box21995_9_gram107 : Tree 12 := .split 24 0xb690b460738582b360b2705275327132b690b72071203210738580537053a0b260b27532b351b251b051325021505310 1 11 (106289080761636) box21995_9_gram108 box21995_9_gram109
private theorem box21995_9_gram107_checked : box21995_9_gram107.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram105_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram107_run box21995_9_gram107_left_eq box21995_9_gram107_right_eq box21995_9_gram108_checked box21995_9_gram109_checked

def box21995_9_gram105 : Tree 12 := .split 8 0x73857532738575327385b69085b1b051 0 5 (180616047530427) box21995_9_gram106 box21995_9_gram107
private theorem box21995_9_gram105_checked : box21995_9_gram105.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram104_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram105_run box21995_9_gram105_left_eq box21995_9_gram105_right_eq box21995_9_gram106_checked box21995_9_gram107_checked

private def box21995_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram104_right.bind (run row21995Orientation.signs 3 0xb6907385b051))).map Grid.toRows)
private def box21995_9_gram110_run0 : Option (Grid 12) := box21995_9_gram110_run0Rows.map Grid.ofRows
private theorem box21995_9_gram110_run0_eq : (box21995_9_gram104_right.bind (run row21995Orientation.signs 3 0xb6907385b051)) = box21995_9_gram110_run0 := by decide +kernel

private theorem box21995_9_gram110_run : box21995_9_gram104_right.bind (run row21995Orientation.signs 3 0xb6907385b051) = box21995_9_gram110_run0 :=
  box21995_9_gram110_run0_eq

private def box21995_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram110_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram110_left : Option (Grid 12) := box21995_9_gram110_leftRows.map Grid.ofRows
private theorem box21995_9_gram110_left_eq : splitChild? row21995Orientation.signs box21995_9_gram110_run0 0 0 0 5 (180616047530427) false = box21995_9_gram110_left := by decide +kernel

private def box21995_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram110_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram110_right : Option (Grid 12) := box21995_9_gram110_rightRows.map Grid.ofRows
private theorem box21995_9_gram110_right_eq : splitChild? row21995Orientation.signs box21995_9_gram110_run0 0 0 0 5 (180616047530427) true = box21995_9_gram110_right := by decide +kernel

private def box21995_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram110_left.bind (run row21995Orientation.signs 32 0xa174a16474b1b781b471b741a6b0b46074bab4a7a197a097719461b260b2b7327491a091b78194719741b690b460946074ba97b87385a16461b260b2b73275327132b781a6b091b0b690b460b72071203210a087738598b380b37053a8b2a0b260b27532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram111_run0 : Option (Grid 12) := box21995_9_gram111_run0Rows.map Grid.ofRows
private theorem box21995_9_gram111_run0_eq : (box21995_9_gram110_left.bind (run row21995Orientation.signs 32 0xa174a16474b1b781b471b741a6b0b46074bab4a7a197a097719461b260b2b7327491a091b78194719741b690b460946074ba97b87385a16461b260b2b73275327132b781a6b091b0b690b460b72071203210a087738598b380b37053a8b2a0b260b27532713282b1b351b251b051325021505310)) = box21995_9_gram111_run0 := by decide +kernel

private def box21995_9_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram111_run0.bind (run row21995Orientation.signs 26 0xa174a16474b1b781b471b741a6b0b46074bab4a7a197a097719461b260b2b7327491a091b78194719741b690b460946074ba97b8))).map Grid.toRows)
private def box21995_9_gram111_run32 : Option (Grid 12) := box21995_9_gram111_run32Rows.map Grid.ofRows
private theorem box21995_9_gram111_run32_eq : (box21995_9_gram111_run0.bind (run row21995Orientation.signs 26 0xa174a16474b1b781b471b741a6b0b46074bab4a7a197a097719461b260b2b7327491a091b78194719741b690b460946074ba97b8)) = box21995_9_gram111_run32 := by decide +kernel

private theorem box21995_9_gram111_run : box21995_9_gram110_left.bind (run row21995Orientation.signs 58 0xa174a16474b1b781b471b741a6b0b46074bab4a7a197a097719461b260b2b7327491a091b78194719741b690b460946074ba97b87385a16461b260b2b73275327132b781a6b091b0b690b460b72071203210a087738598b380b37053a8b2a0b260b27532713282b1b351b251b051325021505310) = box21995_9_gram111_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xa174a16474b1b781b471b741a6b0b46074bab4a7a197a097719461b260b2b7327491a091b78194719741b690b460946074ba97b87385a16461b260b2b73275327132b781a6b091b0b690b460b72071203210a087738598b380b37053a8b2a0b260b27532713282b1b351b251b051325021505310 box21995_9_gram111_run0_eq (box21995_9_gram111_run32_eq)

def box21995_9_gram111 : Tree 12 := .close 58 0xa174a16474b1b781b471b741a6b0b46074bab4a7a197a097719461b260b2b7327491a091b78194719741b690b460946074ba97b87385a16461b260b2b73275327132b781a6b091b0b690b460b72071203210a087738598b380b37053a8b2a0b260b27532713282b1b351b251b051325021505310
private theorem box21995_9_gram111_checked : box21995_9_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram110_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram111_run (by decide +kernel)

private def box21995_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram110_right.bind (run row21995Orientation.signs 32 0x71a4a174a16461b274b1b781a6b0b4a0b46074baa197a09771949471b7419741b690b460946074ba97b8719460b2b732b781b690b460946074ba97b8a087738560b2b7327532713291b0b690b460b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram112_run0 : Option (Grid 12) := box21995_9_gram112_run0Rows.map Grid.ofRows
private theorem box21995_9_gram112_run0_eq : (box21995_9_gram110_right.bind (run row21995Orientation.signs 32 0x71a4a174a16461b274b1b781a6b0b4a0b46074baa197a09771949471b7419741b690b460946074ba97b8719460b2b732b781b690b460946074ba97b8a087738560b2b7327532713291b0b690b460b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310)) = box21995_9_gram112_run0 := by decide +kernel

private def box21995_9_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram112_run0.bind (run row21995Orientation.signs 23 0x71a4a174a16461b274b1b781a6b0b4a0b46074baa197a09771949471b7419741b690b460946074ba97b8719460b2))).map Grid.toRows)
private def box21995_9_gram112_run32 : Option (Grid 12) := box21995_9_gram112_run32Rows.map Grid.ofRows
private theorem box21995_9_gram112_run32_eq : (box21995_9_gram112_run0.bind (run row21995Orientation.signs 23 0x71a4a174a16461b274b1b781a6b0b4a0b46074baa197a09771949471b7419741b690b460946074ba97b8719460b2)) = box21995_9_gram112_run32 := by decide +kernel

private theorem box21995_9_gram112_run : box21995_9_gram110_right.bind (run row21995Orientation.signs 55 0x71a4a174a16461b274b1b781a6b0b4a0b46074baa197a09771949471b7419741b690b460946074ba97b8719460b2b732b781b690b460946074ba97b8a087738560b2b7327532713291b0b690b460b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310) = box21995_9_gram112_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x71a4a174a16461b274b1b781a6b0b4a0b46074baa197a09771949471b7419741b690b460946074ba97b8719460b2b732b781b690b460946074ba97b8a087738560b2b7327532713291b0b690b460b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310 box21995_9_gram112_run0_eq (box21995_9_gram112_run32_eq)

def box21995_9_gram112 : Tree 12 := .close 55 0x71a4a174a16461b274b1b781a6b0b4a0b46074baa197a09771949471b7419741b690b460946074ba97b8719460b2b732b781b690b460946074ba97b8a087738560b2b7327532713291b0b690b460b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310
private theorem box21995_9_gram112_checked : box21995_9_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram110_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram112_run (by decide +kernel)

def box21995_9_gram110 : Tree 12 := .split 3 0xb6907385b051 0 5 (180616047530427) box21995_9_gram111 box21995_9_gram112
private theorem box21995_9_gram110_checked : box21995_9_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram104_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram110_run box21995_9_gram110_left_eq box21995_9_gram110_right_eq box21995_9_gram111_checked box21995_9_gram112_checked

def box21995_9_gram104 : Tree 12 := .split 2 0x32505310 1 11 (109150172965075) box21995_9_gram105 box21995_9_gram110
private theorem box21995_9_gram104_checked : box21995_9_gram104.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram96_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram104_run box21995_9_gram104_left_eq box21995_9_gram104_right_eq box21995_9_gram105_checked box21995_9_gram110_checked

def box21995_9_gram96 : Tree 12 := .split 0 0x0 0 5 (175242808594945) box21995_9_gram97 box21995_9_gram104
theorem box21995_9_gram96_checked : box21995_9_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram80_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram96_run box21995_9_gram96_left_eq box21995_9_gram96_right_eq box21995_9_gram97_checked box21995_9_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
