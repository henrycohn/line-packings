module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram12_left.bind (run row21995Orientation.signs 12 0x71203210b7627032b251b690213032107385b05121505310))).map Grid.toRows)
private def box21995_11_gram13_run0 : Option (Grid 12) := box21995_11_gram13_run0Rows.map Grid.ofRows
private theorem box21995_11_gram13_run0_eq : (box21995_11_gram12_left.bind (run row21995Orientation.signs 12 0x71203210b7627032b251b690213032107385b05121505310)) = box21995_11_gram13_run0 := by decide +kernel

private theorem box21995_11_gram13_run : box21995_11_gram12_left.bind (run row21995Orientation.signs 12 0x71203210b7627032b251b690213032107385b05121505310) = box21995_11_gram13_run0 :=
  box21995_11_gram13_run0_eq

private def box21995_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram13_run0 0 0 1 11 (59079677828302) false).map Grid.toRows)
private def box21995_11_gram13_left : Option (Grid 12) := box21995_11_gram13_leftRows.map Grid.ofRows
private theorem box21995_11_gram13_left_eq : splitChild? row21995Orientation.signs box21995_11_gram13_run0 0 0 1 11 (59079677828302) false = box21995_11_gram13_left := by decide +kernel

private def box21995_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram13_run0 0 0 1 11 (59079677828302) true).map Grid.toRows)
private def box21995_11_gram13_right : Option (Grid 12) := box21995_11_gram13_rightRows.map Grid.ofRows
private theorem box21995_11_gram13_right_eq : splitChild? row21995Orientation.signs box21995_11_gram13_run0 0 0 1 11 (59079677828302) true = box21995_11_gram13_right := by decide +kernel

private def box21995_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram13_left.bind (run row21995Orientation.signs 32 0x405154b1b4a0a0514051a1b5a532a5b154b18451b4a0a3b884a7a2b5a1b5a532a8b1a5b174b154b1a0b1a051b4a0a2b5a1b5a532a5b1a0b1a0514051a3b8a1b8a8b1a5b154b1b4a1a2b5a1b5a532a3b2a5b1a2b1b690b310b210a1b8a8b7b781b251b051))).map Grid.toRows)
private def box21995_11_gram14_run0 : Option (Grid 12) := box21995_11_gram14_run0Rows.map Grid.ofRows
private theorem box21995_11_gram14_run0_eq : (box21995_11_gram13_left.bind (run row21995Orientation.signs 32 0x405154b1b4a0a0514051a1b5a532a5b154b18451b4a0a3b884a7a2b5a1b5a532a8b1a5b174b154b1a0b1a051b4a0a2b5a1b5a532a5b1a0b1a0514051a3b8a1b8a8b1a5b154b1b4a1a2b5a1b5a532a3b2a5b1a2b1b690b310b210a1b8a8b7b781b251b051)) = box21995_11_gram14_run0 := by decide +kernel

private def box21995_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram14_run0.bind (run row21995Orientation.signs 18 0x405154b1b4a0a0514051a1b5a532a5b154b18451b4a0a3b884a7a2b5a1b5a532a8b1a5b1))).map Grid.toRows)
private def box21995_11_gram14_run32 : Option (Grid 12) := box21995_11_gram14_run32Rows.map Grid.ofRows
private theorem box21995_11_gram14_run32_eq : (box21995_11_gram14_run0.bind (run row21995Orientation.signs 18 0x405154b1b4a0a0514051a1b5a532a5b154b18451b4a0a3b884a7a2b5a1b5a532a8b1a5b1)) = box21995_11_gram14_run32 := by decide +kernel

private theorem box21995_11_gram14_run : box21995_11_gram13_left.bind (run row21995Orientation.signs 50 0x405154b1b4a0a0514051a1b5a532a5b154b18451b4a0a3b884a7a2b5a1b5a532a8b1a5b174b154b1a0b1a051b4a0a2b5a1b5a532a5b1a0b1a0514051a3b8a1b8a8b1a5b154b1b4a1a2b5a1b5a532a3b2a5b1a2b1b690b310b210a1b8a8b7b781b251b051) = box21995_11_gram14_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x405154b1b4a0a0514051a1b5a532a5b154b18451b4a0a3b884a7a2b5a1b5a532a8b1a5b174b154b1a0b1a051b4a0a2b5a1b5a532a5b1a0b1a0514051a3b8a1b8a8b1a5b154b1b4a1a2b5a1b5a532a3b2a5b1a2b1b690b310b210a1b8a8b7b781b251b051 box21995_11_gram14_run0_eq (box21995_11_gram14_run32_eq)

private def box21995_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram14_run32 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box21995_11_gram14_left : Option (Grid 12) := box21995_11_gram14_leftRows.map Grid.ofRows
private theorem box21995_11_gram14_left_eq : splitChild? row21995Orientation.signs box21995_11_gram14_run32 0 0 0 5 (175995856655868) false = box21995_11_gram14_left := by decide +kernel

private def box21995_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram14_run32 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box21995_11_gram14_right : Option (Grid 12) := box21995_11_gram14_rightRows.map Grid.ofRows
private theorem box21995_11_gram14_right_eq : splitChild? row21995Orientation.signs box21995_11_gram14_run32 0 0 0 5 (175995856655868) true = box21995_11_gram14_right := by decide +kernel

private def box21995_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram14_left.bind (run row21995Orientation.signs 28 0xb094b06440b1b481b490946084ba40b1b48194b0b490946084bab4814051b490946084ba84b154b140b1b4a0b690b4909460b051a0514051))).map Grid.toRows)
private def box21995_11_gram15_run0 : Option (Grid 12) := box21995_11_gram15_run0Rows.map Grid.ofRows
private theorem box21995_11_gram15_run0_eq : (box21995_11_gram14_left.bind (run row21995Orientation.signs 28 0xb094b06440b1b481b490946084ba40b1b48194b0b490946084bab4814051b490946084ba84b154b140b1b4a0b690b4909460b051a0514051)) = box21995_11_gram15_run0 := by decide +kernel

private theorem box21995_11_gram15_run : box21995_11_gram14_left.bind (run row21995Orientation.signs 28 0xb094b06440b1b481b490946084ba40b1b48194b0b490946084bab4814051b490946084ba84b154b140b1b4a0b690b4909460b051a0514051) = box21995_11_gram15_run0 :=
  box21995_11_gram15_run0_eq

def box21995_11_gram15 : Tree 12 := .close 28 0xb094b06440b1b481b490946084ba40b1b48194b0b490946084bab4814051b490946084ba84b154b140b1b4a0b690b4909460b051a0514051
private theorem box21995_11_gram15_checked : box21995_11_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram15_run (by decide +kernel)

private def box21995_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram14_right.bind (run row21995Orientation.signs 32 0x4362638143814361864142312130321084ba81ba63b943b8a1b842b5a1b481b461b463a2b35286b184b154b1b481b4909460b640a64086402130321084bab2a340b1b48194b0b4a0b49094602130321084baa3b8b352a8b184b140b1b25194b0b4a0b49094602130a1b5b2a3a53240b194b061b0b4a0b4603210a3b8a0b140b1b351b051b4a0b490946021505310))).map Grid.toRows)
private def box21995_11_gram16_run0 : Option (Grid 12) := box21995_11_gram16_run0Rows.map Grid.ofRows
private theorem box21995_11_gram16_run0_eq : (box21995_11_gram14_right.bind (run row21995Orientation.signs 32 0x4362638143814361864142312130321084ba81ba63b943b8a1b842b5a1b481b461b463a2b35286b184b154b1b481b4909460b640a64086402130321084bab2a340b1b48194b0b4a0b49094602130321084baa3b8b352a8b184b140b1b25194b0b4a0b49094602130a1b5b2a3a53240b194b061b0b4a0b4603210a3b8a0b140b1b351b051b4a0b490946021505310)) = box21995_11_gram16_run0 := by decide +kernel

private def box21995_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram16_run0.bind (run row21995Orientation.signs 32 0x4362638143814361864142312130321084ba81ba63b943b8a1b842b5a1b481b461b463a2b35286b184b154b1b481b4909460b640a64086402130321084bab2a340b1b48194b0b4a0b49094602130))).map Grid.toRows)
private def box21995_11_gram16_run32 : Option (Grid 12) := box21995_11_gram16_run32Rows.map Grid.ofRows
private theorem box21995_11_gram16_run32_eq : (box21995_11_gram16_run0.bind (run row21995Orientation.signs 32 0x4362638143814361864142312130321084ba81ba63b943b8a1b842b5a1b481b461b463a2b35286b184b154b1b481b4909460b640a64086402130321084bab2a340b1b48194b0b4a0b49094602130)) = box21995_11_gram16_run32 := by decide +kernel

private def box21995_11_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram16_run32.bind (run row21995Orientation.signs 7 0x4362638143814361864142312130))).map Grid.toRows)
private def box21995_11_gram16_run64 : Option (Grid 12) := box21995_11_gram16_run64Rows.map Grid.ofRows
private theorem box21995_11_gram16_run64_eq : (box21995_11_gram16_run32.bind (run row21995Orientation.signs 7 0x4362638143814361864142312130)) = box21995_11_gram16_run64 := by decide +kernel

private theorem box21995_11_gram16_run : box21995_11_gram14_right.bind (run row21995Orientation.signs 71 0x4362638143814361864142312130321084ba81ba63b943b8a1b842b5a1b481b461b463a2b35286b184b154b1b481b4909460b640a64086402130321084bab2a340b1b48194b0b4a0b49094602130321084baa3b8b352a8b184b140b1b25194b0b4a0b49094602130a1b5b2a3a53240b194b061b0b4a0b4603210a3b8a0b140b1b351b051b4a0b490946021505310) = box21995_11_gram16_run64 :=
  run_from_eq row21995Orientation.signs 32 39 0x4362638143814361864142312130321084ba81ba63b943b8a1b842b5a1b481b461b463a2b35286b184b154b1b481b4909460b640a64086402130321084bab2a340b1b48194b0b4a0b49094602130321084baa3b8b352a8b184b140b1b25194b0b4a0b49094602130a1b5b2a3a53240b194b061b0b4a0b4603210a3b8a0b140b1b351b051b4a0b490946021505310 box21995_11_gram16_run0_eq (run_from_eq row21995Orientation.signs 32 7 0x4362638143814361864142312130321084ba81ba63b943b8a1b842b5a1b481b461b463a2b35286b184b154b1b481b4909460b640a64086402130321084bab2a340b1b48194b0b4a0b49094602130 box21995_11_gram16_run32_eq (box21995_11_gram16_run64_eq))

def box21995_11_gram16 : Tree 12 := .close 71 0x4362638143814361864142312130321084ba81ba63b943b8a1b842b5a1b481b461b463a2b35286b184b154b1b481b4909460b640a64086402130321084bab2a340b1b48194b0b4a0b49094602130321084baa3b8b352a8b184b140b1b25194b0b4a0b49094602130a1b5b2a3a53240b194b061b0b4a0b4603210a3b8a0b140b1b351b051b4a0b490946021505310
private theorem box21995_11_gram16_checked : box21995_11_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram16_run (by decide +kernel)

def box21995_11_gram14 : Tree 12 := .split 50 0x405154b1b4a0a0514051a1b5a532a5b154b18451b4a0a3b884a7a2b5a1b5a532a8b1a5b174b154b1a0b1a051b4a0a2b5a1b5a532a5b1a0b1a0514051a3b8a1b8a8b1a5b154b1b4a1a2b5a1b5a532a3b2a5b1a2b1b690b310b210a1b8a8b7b781b251b051 0 5 (175995856655868) box21995_11_gram15 box21995_11_gram16
private theorem box21995_11_gram14_checked : box21995_11_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram14_run box21995_11_gram14_left_eq box21995_11_gram14_right_eq box21995_11_gram15_checked box21995_11_gram16_checked

private def box21995_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram13_right.bind (run row21995Orientation.signs 4 0xb69054b1b051b310))).map Grid.toRows)
private def box21995_11_gram17_run0 : Option (Grid 12) := box21995_11_gram17_run0Rows.map Grid.ofRows
private theorem box21995_11_gram17_run0_eq : (box21995_11_gram13_right.bind (run row21995Orientation.signs 4 0xb69054b1b051b310)) = box21995_11_gram17_run0 := by decide +kernel

private theorem box21995_11_gram17_run : box21995_11_gram13_right.bind (run row21995Orientation.signs 4 0xb69054b1b051b310) = box21995_11_gram17_run0 :=
  box21995_11_gram17_run0_eq

private def box21995_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram17_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box21995_11_gram17_left : Option (Grid 12) := box21995_11_gram17_leftRows.map Grid.ofRows
private theorem box21995_11_gram17_left_eq : splitChild? row21995Orientation.signs box21995_11_gram17_run0 0 0 0 5 (175995856655868) false = box21995_11_gram17_left := by decide +kernel

private def box21995_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram17_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box21995_11_gram17_right : Option (Grid 12) := box21995_11_gram17_rightRows.map Grid.ofRows
private theorem box21995_11_gram17_right_eq : splitChild? row21995Orientation.signs box21995_11_gram17_run0 0 0 0 5 (175995856655868) true = box21995_11_gram17_right := by decide +kernel

private def box21995_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram17_left.bind (run row21995Orientation.signs 32 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a021303210a1b5a0b2a53254b1b251b4a0b46021303210a0514051a5b154b1b4a0b460a0514051a1b5a3b2a0b2a532a5b154b1a2b1b251b4a0b460a0514051542121303210a1b5a3b2a0b2a532a5b154b1a2b1b251b46021303210a1b8a8b7a1b5a3b2a532b781b25140515421b690213032107153a3b2a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram18_run0 : Option (Grid 12) := box21995_11_gram18_run0Rows.map Grid.ofRows
private theorem box21995_11_gram18_run0_eq : (box21995_11_gram17_left.bind (run row21995Orientation.signs 32 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a021303210a1b5a0b2a53254b1b251b4a0b46021303210a0514051a5b154b1b4a0b460a0514051a1b5a3b2a0b2a532a5b154b1a2b1b251b4a0b460a0514051542121303210a1b5a3b2a0b2a532a5b154b1a2b1b251b46021303210a1b8a8b7a1b5a3b2a532b781b25140515421b690213032107153a3b2a2b1b351b251b05121505310)) = box21995_11_gram18_run0 := by decide +kernel

private def box21995_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram18_run0.bind (run row21995Orientation.signs 32 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a021303210a1b5a0b2a53254b1b251b4a0b46021303210a0514051a5b154b1b4a0b460a0514051a1b5a3b2a0b2a532a5b154b1a2b1b251b4a0b460a051405154212130))).map Grid.toRows)
private def box21995_11_gram18_run32 : Option (Grid 12) := box21995_11_gram18_run32Rows.map Grid.ofRows
private theorem box21995_11_gram18_run32_eq : (box21995_11_gram18_run0.bind (run row21995Orientation.signs 32 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a021303210a1b5a0b2a53254b1b251b4a0b46021303210a0514051a5b154b1b4a0b460a0514051a1b5a3b2a0b2a532a5b154b1a2b1b251b4a0b460a051405154212130)) = box21995_11_gram18_run32 := by decide +kernel

private def box21995_11_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram18_run32.bind (run row21995Orientation.signs 15 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a02130))).map Grid.toRows)
private def box21995_11_gram18_run64 : Option (Grid 12) := box21995_11_gram18_run64Rows.map Grid.ofRows
private theorem box21995_11_gram18_run64_eq : (box21995_11_gram18_run32.bind (run row21995Orientation.signs 15 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a02130)) = box21995_11_gram18_run64 := by decide +kernel

private theorem box21995_11_gram18_run : box21995_11_gram17_left.bind (run row21995Orientation.signs 79 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a021303210a1b5a0b2a53254b1b251b4a0b46021303210a0514051a5b154b1b4a0b460a0514051a1b5a3b2a0b2a532a5b154b1a2b1b251b4a0b460a0514051542121303210a1b5a3b2a0b2a532a5b154b1a2b1b251b46021303210a1b8a8b7a1b5a3b2a532b781b25140515421b690213032107153a3b2a2b1b351b251b05121505310) = box21995_11_gram18_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a021303210a1b5a0b2a53254b1b251b4a0b46021303210a0514051a5b154b1b4a0b460a0514051a1b5a3b2a0b2a532a5b154b1a2b1b251b4a0b460a0514051542121303210a1b5a3b2a0b2a532a5b154b1a2b1b251b46021303210a1b8a8b7a1b5a3b2a532b781b25140515421b690213032107153a3b2a2b1b351b251b05121505310 box21995_11_gram18_run0_eq (run_from_eq row21995Orientation.signs 32 15 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a021303210a1b5a0b2a53254b1b251b4a0b46021303210a0514051a5b154b1b4a0b460a0514051a1b5a3b2a0b2a532a5b154b1a2b1b251b4a0b460a051405154212130 box21995_11_gram18_run32_eq (box21995_11_gram18_run64_eq))

private def box21995_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram18_run64 0 0 1 11 (64676962398836) false).map Grid.toRows)
private def box21995_11_gram18_left : Option (Grid 12) := box21995_11_gram18_leftRows.map Grid.ofRows
private theorem box21995_11_gram18_left_eq : splitChild? row21995Orientation.signs box21995_11_gram18_run64 0 0 1 11 (64676962398836) false = box21995_11_gram18_left := by decide +kernel

private def box21995_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram18_run64 0 0 1 11 (64676962398836) true).map Grid.toRows)
private def box21995_11_gram18_right : Option (Grid 12) := box21995_11_gram18_rightRows.map Grid.ofRows
private theorem box21995_11_gram18_right_eq : splitChild? row21995Orientation.signs box21995_11_gram18_run64 0 0 1 11 (64676962398836) true = box21995_11_gram18_right := by decide +kernel

private def box21995_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram18_left.bind (run row21995Orientation.signs 23 0xb621b64061b4b481b46084ba40b1b481b46084ba84b18451405161b0b4a0b690b46084baa8b154b1a0b1b251b051))).map Grid.toRows)
private def box21995_11_gram19_run0 : Option (Grid 12) := box21995_11_gram19_run0Rows.map Grid.ofRows
private theorem box21995_11_gram19_run0_eq : (box21995_11_gram18_left.bind (run row21995Orientation.signs 23 0xb621b64061b4b481b46084ba40b1b481b46084ba84b18451405161b0b4a0b690b46084baa8b154b1a0b1b251b051)) = box21995_11_gram19_run0 := by decide +kernel

private theorem box21995_11_gram19_run : box21995_11_gram18_left.bind (run row21995Orientation.signs 23 0xb621b64061b4b481b46084ba40b1b481b46084ba84b18451405161b0b4a0b690b46084baa8b154b1a0b1b251b051) = box21995_11_gram19_run0 :=
  box21995_11_gram19_run0_eq

def box21995_11_gram19 : Tree 12 := .close 23 0xb621b64061b4b481b46084ba40b1b481b46084ba84b18451405161b0b4a0b690b46084baa8b154b1a0b1b251b051
private theorem box21995_11_gram19_checked : box21995_11_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram19_run (by decide +kernel)

private def box21995_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram18_right.bind (run row21995Orientation.signs 32 0xb64242b1b481b261b621b690b64084ba42b661b460b4908361b242b140b1b481b49094609840b64084ba80b484b140b1b48194b0b4a0b460946084baa0b1b4814051b46084baa16498b384b154b184514051a6b061b0b4a0b690b460b310b21084baa1b8a0b2a8b154b1a0b1b251b0514051b4a0b460))).map Grid.toRows)
private def box21995_11_gram20_run0 : Option (Grid 12) := box21995_11_gram20_run0Rows.map Grid.ofRows
private theorem box21995_11_gram20_run0_eq : (box21995_11_gram18_right.bind (run row21995Orientation.signs 32 0xb64242b1b481b261b621b690b64084ba42b661b460b4908361b242b140b1b481b49094609840b64084ba80b484b140b1b48194b0b4a0b460946084baa0b1b4814051b46084baa16498b384b154b184514051a6b061b0b4a0b690b460b310b21084baa1b8a0b2a8b154b1a0b1b251b0514051b4a0b460)) = box21995_11_gram20_run0 := by decide +kernel

private def box21995_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram20_run0.bind (run row21995Orientation.signs 27 0xb64242b1b481b261b621b690b64084ba42b661b460b4908361b242b140b1b481b49094609840b64084ba80b484b140b1b48194b0b4a0))).map Grid.toRows)
private def box21995_11_gram20_run32 : Option (Grid 12) := box21995_11_gram20_run32Rows.map Grid.ofRows
private theorem box21995_11_gram20_run32_eq : (box21995_11_gram20_run0.bind (run row21995Orientation.signs 27 0xb64242b1b481b261b621b690b64084ba42b661b460b4908361b242b140b1b481b49094609840b64084ba80b484b140b1b48194b0b4a0)) = box21995_11_gram20_run32 := by decide +kernel

private theorem box21995_11_gram20_run : box21995_11_gram18_right.bind (run row21995Orientation.signs 59 0xb64242b1b481b261b621b690b64084ba42b661b460b4908361b242b140b1b481b49094609840b64084ba80b484b140b1b48194b0b4a0b460946084baa0b1b4814051b46084baa16498b384b154b184514051a6b061b0b4a0b690b460b310b21084baa1b8a0b2a8b154b1a0b1b251b0514051b4a0b460) = box21995_11_gram20_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xb64242b1b481b261b621b690b64084ba42b661b460b4908361b242b140b1b481b49094609840b64084ba80b484b140b1b48194b0b4a0b460946084baa0b1b4814051b46084baa16498b384b154b184514051a6b061b0b4a0b690b460b310b21084baa1b8a0b2a8b154b1a0b1b251b0514051b4a0b460 box21995_11_gram20_run0_eq (box21995_11_gram20_run32_eq)

def box21995_11_gram20 : Tree 12 := .close 59 0xb64242b1b481b261b621b690b64084ba42b661b460b4908361b242b140b1b481b49094609840b64084ba80b484b140b1b48194b0b4a0b460946084baa0b1b4814051b46084baa16498b384b154b184514051a6b061b0b4a0b690b460b310b21084baa1b8a0b2a8b154b1a0b1b251b0514051b4a0b460
private theorem box21995_11_gram20_checked : box21995_11_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram20_run (by decide +kernel)

def box21995_11_gram18 : Tree 12 := .split 79 0x54b14051b4a0b46054b1a0514051b4a0b460a5b154b1a0514051b4a021303210a1b5a0b2a53254b1b251b4a0b46021303210a0514051a5b154b1b4a0b460a0514051a1b5a3b2a0b2a532a5b154b1a2b1b251b4a0b460a0514051542121303210a1b5a3b2a0b2a532a5b154b1a2b1b251b46021303210a1b8a8b7a1b5a3b2a532b781b25140515421b690213032107153a3b2a2b1b351b251b05121505310 1 11 (64676962398836) box21995_11_gram19 box21995_11_gram20
private theorem box21995_11_gram18_checked : box21995_11_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram18_run box21995_11_gram18_left_eq box21995_11_gram18_right_eq box21995_11_gram19_checked box21995_11_gram20_checked

private def box21995_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram17_right.bind (run row21995Orientation.signs 22 0xa1b8a8b7a1b5a532a2b1b7812130a1b8a8b78253a3b27132b7813210738571538053a0b2b351b25121505310))).map Grid.toRows)
private def box21995_11_gram21_run0 : Option (Grid 12) := box21995_11_gram21_run0Rows.map Grid.ofRows
private theorem box21995_11_gram21_run0_eq : (box21995_11_gram17_right.bind (run row21995Orientation.signs 22 0xa1b8a8b7a1b5a532a2b1b7812130a1b8a8b78253a3b27132b7813210738571538053a0b2b351b25121505310)) = box21995_11_gram21_run0 := by decide +kernel

private theorem box21995_11_gram21_run : box21995_11_gram17_right.bind (run row21995Orientation.signs 22 0xa1b8a8b7a1b5a532a2b1b7812130a1b8a8b78253a3b27132b7813210738571538053a0b2b351b25121505310) = box21995_11_gram21_run0 :=
  box21995_11_gram21_run0_eq

private def box21995_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram21_run0 0 0 1 11 (64676962398836) false).map Grid.toRows)
private def box21995_11_gram21_left : Option (Grid 12) := box21995_11_gram21_leftRows.map Grid.ofRows
private theorem box21995_11_gram21_left_eq : splitChild? row21995Orientation.signs box21995_11_gram21_run0 0 0 1 11 (64676962398836) false = box21995_11_gram21_left := by decide +kernel

private def box21995_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram21_run0 0 0 1 11 (64676962398836) true).map Grid.toRows)
private def box21995_11_gram21_right : Option (Grid 12) := box21995_11_gram21_rightRows.map Grid.ofRows
private theorem box21995_11_gram21_right_eq : splitChild? row21995Orientation.signs box21995_11_gram21_run0 0 0 1 11 (64676962398836) true = box21995_11_gram21_right := by decide +kernel

private def box21995_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram21_left.bind (run row21995Orientation.signs 32 0x41838143436284b1b4816381438142814351864186318231b4909460864084ba81ba63b9a1b8a1b481b461a4908363a284b154b1a2b142b140b1b481a6b094b0b4a0b4609840b640a64084baa3b840b18451b4a094a0b460946084a798b374b154b1a0b140b161b0b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051))).map Grid.toRows)
private def box21995_11_gram22_run0 : Option (Grid 12) := box21995_11_gram22_run0Rows.map Grid.ofRows
private theorem box21995_11_gram22_run0_eq : (box21995_11_gram21_left.bind (run row21995Orientation.signs 32 0x41838143436284b1b4816381438142814351864186318231b4909460864084ba81ba63b9a1b8a1b481b461a4908363a284b154b1a2b142b140b1b481a6b094b0b4a0b4609840b640a64084baa3b840b18451b4a094a0b460946084a798b374b154b1a0b140b161b0b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051)) = box21995_11_gram22_run0 := by decide +kernel

private def box21995_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram22_run0.bind (run row21995Orientation.signs 30 0x41838143436284b1b4816381438142814351864186318231b4909460864084ba81ba63b9a1b8a1b481b461a4908363a284b154b1a2b142b140b1b481))).map Grid.toRows)
private def box21995_11_gram22_run32 : Option (Grid 12) := box21995_11_gram22_run32Rows.map Grid.ofRows
private theorem box21995_11_gram22_run32_eq : (box21995_11_gram22_run0.bind (run row21995Orientation.signs 30 0x41838143436284b1b4816381438142814351864186318231b4909460864084ba81ba63b9a1b8a1b481b461a4908363a284b154b1a2b142b140b1b481)) = box21995_11_gram22_run32 := by decide +kernel

private theorem box21995_11_gram22_run : box21995_11_gram21_left.bind (run row21995Orientation.signs 62 0x41838143436284b1b4816381438142814351864186318231b4909460864084ba81ba63b9a1b8a1b481b461a4908363a284b154b1a2b142b140b1b481a6b094b0b4a0b4609840b640a64084baa3b840b18451b4a094a0b460946084a798b374b154b1a0b140b161b0b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051) = box21995_11_gram22_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0x41838143436284b1b4816381438142814351864186318231b4909460864084ba81ba63b9a1b8a1b481b461a4908363a284b154b1a2b142b140b1b481a6b094b0b4a0b4609840b640a64084baa3b840b18451b4a094a0b460946084a798b374b154b1a0b140b161b0b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051 box21995_11_gram22_run0_eq (box21995_11_gram22_run32_eq)

def box21995_11_gram22 : Tree 12 := .close 62 0x41838143436284b1b4816381438142814351864186318231b4909460864084ba81ba63b9a1b8a1b481b461a4908363a284b154b1a2b142b140b1b481a6b094b0b4a0b4609840b640a64084baa3b840b18451b4a094a0b460946084a798b374b154b1a0b140b161b0b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051
private theorem box21995_11_gram22_checked : box21995_11_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram22_run (by decide +kernel)

private def box21995_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram21_right.bind (run row21995Orientation.signs 32 0xb0646052653240b1b481b690b490946084ba63b96584908386b184b154b140b1b481b4609840b640864084ba86a761a484b140b1a6b094b0b4a0b460a0b140b18451b4a0b4609460a64084a7a16498b374b154b1a0b140b1a641a6b076b061b0b4a0b690b460b310a1b8a8b1a0b1b051))).map Grid.toRows)
private def box21995_11_gram23_run0 : Option (Grid 12) := box21995_11_gram23_run0Rows.map Grid.ofRows
private theorem box21995_11_gram23_run0_eq : (box21995_11_gram21_right.bind (run row21995Orientation.signs 32 0xb0646052653240b1b481b690b490946084ba63b96584908386b184b154b140b1b481b4609840b640864084ba86a761a484b140b1a6b094b0b4a0b460a0b140b18451b4a0b4609460a64084a7a16498b374b154b1a0b140b1a641a6b076b061b0b4a0b690b460b310a1b8a8b1a0b1b051)) = box21995_11_gram23_run0 := by decide +kernel

private def box21995_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram23_run0.bind (run row21995Orientation.signs 24 0xb0646052653240b1b481b690b490946084ba63b96584908386b184b154b140b1b481b4609840b640864084ba86a761a4))).map Grid.toRows)
private def box21995_11_gram23_run32 : Option (Grid 12) := box21995_11_gram23_run32Rows.map Grid.ofRows
private theorem box21995_11_gram23_run32_eq : (box21995_11_gram23_run0.bind (run row21995Orientation.signs 24 0xb0646052653240b1b481b690b490946084ba63b96584908386b184b154b140b1b481b4609840b640864084ba86a761a4)) = box21995_11_gram23_run32 := by decide +kernel

private theorem box21995_11_gram23_run : box21995_11_gram21_right.bind (run row21995Orientation.signs 56 0xb0646052653240b1b481b690b490946084ba63b96584908386b184b154b140b1b481b4609840b640864084ba86a761a484b140b1a6b094b0b4a0b460a0b140b18451b4a0b4609460a64084a7a16498b374b154b1a0b140b1a641a6b076b061b0b4a0b690b460b310a1b8a8b1a0b1b051) = box21995_11_gram23_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xb0646052653240b1b481b690b490946084ba63b96584908386b184b154b140b1b481b4609840b640864084ba86a761a484b140b1a6b094b0b4a0b460a0b140b18451b4a0b4609460a64084a7a16498b374b154b1a0b140b1a641a6b076b061b0b4a0b690b460b310a1b8a8b1a0b1b051 box21995_11_gram23_run0_eq (box21995_11_gram23_run32_eq)

def box21995_11_gram23 : Tree 12 := .close 56 0xb0646052653240b1b481b690b490946084ba63b96584908386b184b154b140b1b481b4609840b640864084ba86a761a484b140b1a6b094b0b4a0b460a0b140b18451b4a0b4609460a64084a7a16498b374b154b1a0b140b1a641a6b076b061b0b4a0b690b460b310a1b8a8b1a0b1b051
private theorem box21995_11_gram23_checked : box21995_11_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram23_run (by decide +kernel)

def box21995_11_gram21 : Tree 12 := .split 22 0xa1b8a8b7a1b5a532a2b1b7812130a1b8a8b78253a3b27132b7813210738571538053a0b2b351b25121505310 1 11 (64676962398836) box21995_11_gram22 box21995_11_gram23
private theorem box21995_11_gram21_checked : box21995_11_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram21_run box21995_11_gram21_left_eq box21995_11_gram21_right_eq box21995_11_gram22_checked box21995_11_gram23_checked

def box21995_11_gram17 : Tree 12 := .split 4 0xb69054b1b051b310 0 5 (175995856655868) box21995_11_gram18 box21995_11_gram21
private theorem box21995_11_gram17_checked : box21995_11_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram17_run box21995_11_gram17_left_eq box21995_11_gram17_right_eq box21995_11_gram18_checked box21995_11_gram21_checked

def box21995_11_gram13 : Tree 12 := .split 12 0x71203210b7627032b251b690213032107385b05121505310 1 11 (59079677828302) box21995_11_gram14 box21995_11_gram17
theorem box21995_11_gram13_checked : box21995_11_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram13_run box21995_11_gram13_left_eq box21995_11_gram13_right_eq box21995_11_gram14_checked box21995_11_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
