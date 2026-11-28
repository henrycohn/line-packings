module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_21_gram138_run : box19941_21_gram137_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram137_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram137_left

private def box19941_21_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram137_left 0 0 1 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram138_left : Option (Grid 12) := box19941_21_gram138_leftRows.map Grid.ofRows
private theorem box19941_21_gram138_left_eq : splitChild? row19941Orientation.signs box19941_21_gram137_left 0 0 1 11 (93538505663265) false = box19941_21_gram138_left := by decide +kernel

private def box19941_21_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram137_left 0 0 1 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram138_right : Option (Grid 12) := box19941_21_gram138_rightRows.map Grid.ofRows
private theorem box19941_21_gram138_right_eq : splitChild? row19941Orientation.signs box19941_21_gram137_left 0 0 1 11 (93538505663265) true = box19941_21_gram138_right := by decide +kernel

private def box19941_21_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram138_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731))).map Grid.toRows)
private def box19941_21_gram139_run0 : Option (Grid 12) := box19941_21_gram139_run0Rows.map Grid.ofRows
private theorem box19941_21_gram139_run0_eq : (box19941_21_gram138_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731)) = box19941_21_gram139_run0 := by decide +kernel

private theorem box19941_21_gram139_run : box19941_21_gram138_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731) = box19941_21_gram139_run0 :=
  box19941_21_gram139_run0_eq

private def box19941_21_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram139_run0 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram139_left : Option (Grid 12) := box19941_21_gram139_leftRows.map Grid.ofRows
private theorem box19941_21_gram139_left_eq : splitChild? row19941Orientation.signs box19941_21_gram139_run0 0 0 4 11 (47813236682661) false = box19941_21_gram139_left := by decide +kernel

private def box19941_21_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram139_run0 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram139_right : Option (Grid 12) := box19941_21_gram139_rightRows.map Grid.ofRows
private theorem box19941_21_gram139_right_eq : splitChild? row19941Orientation.signs box19941_21_gram139_run0 0 0 4 11 (47813236682661) true = box19941_21_gram139_right := by decide +kernel

private theorem box19941_21_gram140_run : box19941_21_gram139_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram139_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram139_left

private def box19941_21_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram139_left 0 0 3 11 (-133042462559800) false).map Grid.toRows)
private def box19941_21_gram140_left : Option (Grid 12) := box19941_21_gram140_leftRows.map Grid.ofRows
private theorem box19941_21_gram140_left_eq : splitChild? row19941Orientation.signs box19941_21_gram139_left 0 0 3 11 (-133042462559800) false = box19941_21_gram140_left := by decide +kernel

private def box19941_21_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram139_left 0 0 3 11 (-133042462559800) true).map Grid.toRows)
private def box19941_21_gram140_right : Option (Grid 12) := box19941_21_gram140_rightRows.map Grid.ofRows
private theorem box19941_21_gram140_right_eq : splitChild? row19941Orientation.signs box19941_21_gram139_left 0 0 3 11 (-133042462559800) true = box19941_21_gram140_right := by decide +kernel

private def box19941_21_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram140_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram141_run0 : Option (Grid 12) := box19941_21_gram141_run0Rows.map Grid.ofRows
private theorem box19941_21_gram141_run0_eq : (box19941_21_gram140_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram141_run0 := by decide +kernel

private theorem box19941_21_gram141_run : box19941_21_gram140_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram141_run0 :=
  box19941_21_gram141_run0_eq

def box19941_21_gram141 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram141_checked : box19941_21_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram140_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram141_run (by decide +kernel)

private def box19941_21_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram140_right.bind (run row19941Orientation.signs 15 0x65326320605250b165716120b073605250b170818173b073708187b381b3))).map Grid.toRows)
private def box19941_21_gram142_run0 : Option (Grid 12) := box19941_21_gram142_run0Rows.map Grid.ofRows
private theorem box19941_21_gram142_run0_eq : (box19941_21_gram140_right.bind (run row19941Orientation.signs 15 0x65326320605250b165716120b073605250b170818173b073708187b381b3)) = box19941_21_gram142_run0 := by decide +kernel

private theorem box19941_21_gram142_run : box19941_21_gram140_right.bind (run row19941Orientation.signs 15 0x65326320605250b165716120b073605250b170818173b073708187b381b3) = box19941_21_gram142_run0 :=
  box19941_21_gram142_run0_eq

private def box19941_21_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram142_run0 0 0 1 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram142_left : Option (Grid 12) := box19941_21_gram142_leftRows.map Grid.ofRows
private theorem box19941_21_gram142_left_eq : splitChild? row19941Orientation.signs box19941_21_gram142_run0 0 0 1 11 (82107188418114) false = box19941_21_gram142_left := by decide +kernel

private def box19941_21_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram142_run0 0 0 1 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram142_right : Option (Grid 12) := box19941_21_gram142_rightRows.map Grid.ofRows
private theorem box19941_21_gram142_right_eq : splitChild? row19941Orientation.signs box19941_21_gram142_run0 0 0 1 11 (82107188418114) true = box19941_21_gram142_right := by decide +kernel

private def box19941_21_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram142_left.bind (run row19941Orientation.signs 10 0x6320a2b5a5b4b652605250b1b671b251b051b731))).map Grid.toRows)
private def box19941_21_gram143_run0 : Option (Grid 12) := box19941_21_gram143_run0Rows.map Grid.ofRows
private theorem box19941_21_gram143_run0_eq : (box19941_21_gram142_left.bind (run row19941Orientation.signs 10 0x6320a2b5a5b4b652605250b1b671b251b051b731)) = box19941_21_gram143_run0 := by decide +kernel

private theorem box19941_21_gram143_run : box19941_21_gram142_left.bind (run row19941Orientation.signs 10 0x6320a2b5a5b4b652605250b1b671b251b051b731) = box19941_21_gram143_run0 :=
  box19941_21_gram143_run0_eq

private def box19941_21_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram143_run0 0 0 4 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram143_left : Option (Grid 12) := box19941_21_gram143_leftRows.map Grid.ofRows
private theorem box19941_21_gram143_left_eq : splitChild? row19941Orientation.signs box19941_21_gram143_run0 0 0 4 11 (36381919437510) false = box19941_21_gram143_left := by decide +kernel

private def box19941_21_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram143_run0 0 0 4 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram143_right : Option (Grid 12) := box19941_21_gram143_rightRows.map Grid.ofRows
private theorem box19941_21_gram143_right_eq : splitChild? row19941Orientation.signs box19941_21_gram143_run0 0 0 4 11 (36381919437510) true = box19941_21_gram143_right := by decide +kernel

private def box19941_21_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram143_left.bind (run row19941Orientation.signs 32 0x8094906292b184b0b980b940213091849084b05480a390625062b251903184b0928660b4869493849184a0b382a380a3b073a253a0436052b6715041403184b064b0321043bab6a770b4a8b3b7a374a380a3b0732153a043605270b1b671a671a3415341b041504140316120321043ba60b4a8b3b7a3215360524351a051a34153415041403143baa5b4a3b4a1b454b143b164b0))).map Grid.toRows)
private def box19941_21_gram144_run0 : Option (Grid 12) := box19941_21_gram144_run0Rows.map Grid.ofRows
private theorem box19941_21_gram144_run0_eq : (box19941_21_gram143_left.bind (run row19941Orientation.signs 32 0x8094906292b184b0b980b940213091849084b05480a390625062b251903184b0928660b4869493849184a0b382a380a3b073a253a0436052b6715041403184b064b0321043bab6a770b4a8b3b7a374a380a3b0732153a043605270b1b671a671a3415341b041504140316120321043ba60b4a8b3b7a3215360524351a051a34153415041403143baa5b4a3b4a1b454b143b164b0)) = box19941_21_gram144_run0 := by decide +kernel

private def box19941_21_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram144_run0.bind (run row19941Orientation.signs 32 0x8094906292b184b0b980b940213091849084b05480a390625062b251903184b0928660b4869493849184a0b382a380a3b073a253a0436052b6715041403184b064b0321043bab6a770b4a8b3b7a374a380a3b073))).map Grid.toRows)
private def box19941_21_gram144_run32 : Option (Grid 12) := box19941_21_gram144_run32Rows.map Grid.ofRows
private theorem box19941_21_gram144_run32_eq : (box19941_21_gram144_run0.bind (run row19941Orientation.signs 32 0x8094906292b184b0b980b940213091849084b05480a390625062b251903184b0928660b4869493849184a0b382a380a3b073a253a0436052b6715041403184b064b0321043bab6a770b4a8b3b7a374a380a3b073)) = box19941_21_gram144_run32 := by decide +kernel

private def box19941_21_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram144_run32.bind (run row19941Orientation.signs 10 0x8094906292b184b0b980b940213091849084b054))).map Grid.toRows)
private def box19941_21_gram144_run64 : Option (Grid 12) := box19941_21_gram144_run64Rows.map Grid.ofRows
private theorem box19941_21_gram144_run64_eq : (box19941_21_gram144_run32.bind (run row19941Orientation.signs 10 0x8094906292b184b0b980b940213091849084b054)) = box19941_21_gram144_run64 := by decide +kernel

private theorem box19941_21_gram144_run : box19941_21_gram143_left.bind (run row19941Orientation.signs 74 0x8094906292b184b0b980b940213091849084b05480a390625062b251903184b0928660b4869493849184a0b382a380a3b073a253a0436052b6715041403184b064b0321043bab6a770b4a8b3b7a374a380a3b0732153a043605270b1b671a671a3415341b041504140316120321043ba60b4a8b3b7a3215360524351a051a34153415041403143baa5b4a3b4a1b454b143b164b0) = box19941_21_gram144_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x8094906292b184b0b980b940213091849084b05480a390625062b251903184b0928660b4869493849184a0b382a380a3b073a253a0436052b6715041403184b064b0321043bab6a770b4a8b3b7a374a380a3b0732153a043605270b1b671a671a3415341b041504140316120321043ba60b4a8b3b7a3215360524351a051a34153415041403143baa5b4a3b4a1b454b143b164b0 box19941_21_gram144_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x8094906292b184b0b980b940213091849084b05480a390625062b251903184b0928660b4869493849184a0b382a380a3b073a253a0436052b6715041403184b064b0321043bab6a770b4a8b3b7a374a380a3b073 box19941_21_gram144_run32_eq (box19941_21_gram144_run64_eq))

def box19941_21_gram144 : Tree 12 := .close 74 0x8094906292b184b0b980b940213091849084b05480a390625062b251903184b0928660b4869493849184a0b382a380a3b073a253a0436052b6715041403184b064b0321043bab6a770b4a8b3b7a374a380a3b0732153a043605270b1b671a671a3415341b041504140316120321043ba60b4a8b3b7a3215360524351a051a34153415041403143baa5b4a3b4a1b454b143b164b0
private theorem box19941_21_gram144_checked : box19941_21_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram144_run (by decide +kernel)

private def box19941_21_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram143_right.bind (run row19941Orientation.signs 17 0xb6716120b6a760b4a632a253a341403164b0a6714351a051612043baa5b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram145_run0 : Option (Grid 12) := box19941_21_gram145_run0Rows.map Grid.ofRows
private theorem box19941_21_gram145_run0_eq : (box19941_21_gram143_right.bind (run row19941Orientation.signs 17 0xb6716120b6a760b4a632a253a341403164b0a6714351a051612043baa5b4a1b454b1)) = box19941_21_gram145_run0 := by decide +kernel

private theorem box19941_21_gram145_run : box19941_21_gram143_right.bind (run row19941Orientation.signs 17 0xb6716120b6a760b4a632a253a341403164b0a6714351a051612043baa5b4a1b454b1) = box19941_21_gram145_run0 :=
  box19941_21_gram145_run0_eq

private def box19941_21_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram145_run0 0 0 3 11 (-124721801356684) false).map Grid.toRows)
private def box19941_21_gram145_left : Option (Grid 12) := box19941_21_gram145_leftRows.map Grid.ofRows
private theorem box19941_21_gram145_left_eq : splitChild? row19941Orientation.signs box19941_21_gram145_run0 0 0 3 11 (-124721801356684) false = box19941_21_gram145_left := by decide +kernel

private def box19941_21_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram145_run0 0 0 3 11 (-124721801356684) true).map Grid.toRows)
private def box19941_21_gram145_right : Option (Grid 12) := box19941_21_gram145_rightRows.map Grid.ofRows
private theorem box19941_21_gram145_right_eq : splitChild? row19941Orientation.signs box19941_21_gram145_run0 0 0 3 11 (-124721801356684) true = box19941_21_gram145_right := by decide +kernel

private def box19941_21_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram145_left.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a0516180726061b4a0b460b486949184b67184b064b06120b6a7a8b380a371838173605250b19781a3414031a630a0b460b4a8b387b381b370b3b07343b170b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram146_run0 : Option (Grid 12) := box19941_21_gram146_run0Rows.map Grid.ofRows
private theorem box19941_21_gram146_run0_eq : (box19941_21_gram145_left.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a0516180726061b4a0b460b486949184b67184b064b06120b6a7a8b380a371838173605250b19781a3414031a630a0b460b4a8b387b381b370b3b07343b170b1b671b731b031)) = box19941_21_gram146_run0 := by decide +kernel

private def box19941_21_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram146_run0.bind (run row19941Orientation.signs 9 0x809480a39062927197617261a05161807260))).map Grid.toRows)
private def box19941_21_gram146_run32 : Option (Grid 12) := box19941_21_gram146_run32Rows.map Grid.ofRows
private theorem box19941_21_gram146_run32_eq : (box19941_21_gram146_run0.bind (run row19941Orientation.signs 9 0x809480a39062927197617261a05161807260)) = box19941_21_gram146_run32 := by decide +kernel

private theorem box19941_21_gram146_run : box19941_21_gram145_left.bind (run row19941Orientation.signs 41 0x809480a39062927197617261a0516180726061b4a0b460b486949184b67184b064b06120b6a7a8b380a371838173605250b19781a3414031a630a0b460b4a8b387b381b370b3b07343b170b1b671b731b031) = box19941_21_gram146_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x809480a39062927197617261a0516180726061b4a0b460b486949184b67184b064b06120b6a7a8b380a371838173605250b19781a3414031a630a0b460b4a8b387b381b370b3b07343b170b1b671b731b031 box19941_21_gram146_run0_eq (box19941_21_gram146_run32_eq)

def box19941_21_gram146 : Tree 12 := .close 41 0x809480a39062927197617261a0516180726061b4a0b460b486949184b67184b064b06120b6a7a8b380a371838173605250b19781a3414031a630a0b460b4a8b387b381b370b3b07343b170b1b671b731b031
private theorem box19941_21_gram146_checked : box19941_21_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram146_run (by decide +kernel)

private def box19941_21_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram145_right.bind (run row19941Orientation.signs 32 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b064b063b0b6806370b6a760b48694a0b370b380a3b051a05184b064b0b680a630a0b48694b054506264b0b680b6a760b4869464b0b680a630b6a760b4869484b064b0b680a6306320b6a7869480a3605250b1a05184b064b0a63063203210a0b460b480a3b0732153605250b1b67153414031612043baa0b460b4a8b370b3b073))).map Grid.toRows)
private def box19941_21_gram147_run0 : Option (Grid 12) := box19941_21_gram147_run0Rows.map Grid.ofRows
private theorem box19941_21_gram147_run0_eq : (box19941_21_gram145_right.bind (run row19941Orientation.signs 32 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b064b063b0b6806370b6a760b48694a0b370b380a3b051a05184b064b0b680a630a0b48694b054506264b0b680b6a760b4869464b0b680a630b6a760b4869484b064b0b680a6306320b6a7869480a3605250b1a05184b064b0a63063203210a0b460b480a3b0732153605250b1b67153414031612043baa0b460b4a8b370b3b073)) = box19941_21_gram147_run0 := by decide +kernel

private def box19941_21_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram147_run0.bind (run row19941Orientation.signs 32 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b064b063b0b6806370b6a760b48694a0b370b380a3b051a05184b064b0b680a630a0b48694b054506264b0b680b6a760b4869464b0b680a630b6a760b4869484b0))).map Grid.toRows)
private def box19941_21_gram147_run32 : Option (Grid 12) := box19941_21_gram147_run32Rows.map Grid.ofRows
private theorem box19941_21_gram147_run32_eq : (box19941_21_gram147_run0.bind (run row19941Orientation.signs 32 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b064b063b0b6806370b6a760b48694a0b370b380a3b051a05184b064b0b680a630a0b48694b054506264b0b680b6a760b4869464b0b680a630b6a760b4869484b0)) = box19941_21_gram147_run32 := by decide +kernel

private def box19941_21_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram147_run32.bind (run row19941Orientation.signs 20 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b0))).map Grid.toRows)
private def box19941_21_gram147_run64 : Option (Grid 12) := box19941_21_gram147_run64Rows.map Grid.ofRows
private theorem box19941_21_gram147_run64_eq : (box19941_21_gram147_run32.bind (run row19941Orientation.signs 20 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b0)) = box19941_21_gram147_run64 := by decide +kernel

private theorem box19941_21_gram147_run : box19941_21_gram145_right.bind (run row19941Orientation.signs 84 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b064b063b0b6806370b6a760b48694a0b370b380a3b051a05184b064b0b680a630a0b48694b054506264b0b680b6a760b4869464b0b680a630b6a760b4869484b064b0b680a6306320b6a7869480a3605250b1a05184b064b0a63063203210a0b460b480a3b0732153605250b1b67153414031612043baa0b460b4a8b370b3b073) = box19941_21_gram147_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b064b063b0b6806370b6a760b48694a0b370b380a3b051a05184b064b0b680a630a0b48694b054506264b0b680b6a760b4869464b0b680a630b6a760b4869484b064b0b680a6306320b6a7869480a3605250b1a05184b064b0a63063203210a0b460b480a3b0732153605250b1b67153414031612043baa0b460b4a8b370b3b073 box19941_21_gram147_run0_eq (run_from_eq row19941Orientation.signs 32 20 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b064b063b0b6806370b6a760b48694a0b370b380a3b051a05184b064b0b680a630a0b48694b054506264b0b680b6a760b4869464b0b680a630b6a760b4869484b0 box19941_21_gram147_run32_eq (box19941_21_gram147_run64_eq))

def box19941_21_gram147 : Tree 12 := .close 84 0x9084906284b092a08490a9409084b05490625062904184b0928660b48694918482a380a3a26384b064b063b0b6806370b6a760b48694a0b370b380a3b051a05184b064b0b680a630a0b48694b054506264b0b680b6a760b4869464b0b680a630b6a760b4869484b064b0b680a6306320b6a7869480a3605250b1a05184b064b0a63063203210a0b460b480a3b0732153605250b1b67153414031612043baa0b460b4a8b370b3b073
private theorem box19941_21_gram147_checked : box19941_21_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram147_run (by decide +kernel)

def box19941_21_gram145 : Tree 12 := .split 17 0xb6716120b6a760b4a632a253a341403164b0a6714351a051612043baa5b4a1b454b1 3 11 (-124721801356684) box19941_21_gram146 box19941_21_gram147
private theorem box19941_21_gram145_checked : box19941_21_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram143_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram145_run box19941_21_gram145_left_eq box19941_21_gram145_right_eq box19941_21_gram146_checked box19941_21_gram147_checked

def box19941_21_gram143 : Tree 12 := .split 10 0x6320a2b5a5b4b652605250b1b671b251b051b731 4 11 (36381919437510) box19941_21_gram144 box19941_21_gram145
private theorem box19941_21_gram143_checked : box19941_21_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram143_run box19941_21_gram143_left_eq box19941_21_gram143_right_eq box19941_21_gram144_checked box19941_21_gram145_checked

private def box19941_21_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram142_right.bind (run row19941Orientation.signs 32 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062653263b1b051a051618060b48694506264b0b6a760b4b67164b06180a630b6a760b4869484b064b0a6306320b6a760b480a37183a253605250b19781b671403164b0a630612043bab6a79184a8b3a1b3a0b387a3b073a6536532a5b1a0b1a051a341403184b06320a5b4a1b4a1b381b370b3a043605254b143b150b1b731b031))).map Grid.toRows)
private def box19941_21_gram148_run0 : Option (Grid 12) := box19941_21_gram148_run0Rows.map Grid.ofRows
private theorem box19941_21_gram148_run0_eq : (box19941_21_gram142_right.bind (run row19941Orientation.signs 32 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062653263b1b051a051618060b48694506264b0b6a760b4b67164b06180a630b6a760b4869484b064b0a6306320b6a760b480a37183a253605250b19781b671403164b0a630612043bab6a79184a8b3a1b3a0b387a3b073a6536532a5b1a0b1a051a341403184b06320a5b4a1b4a1b381b370b3a043605254b143b150b1b731b031)) = box19941_21_gram148_run0 := by decide +kernel

private def box19941_21_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram148_run0.bind (run row19941Orientation.signs 32 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062653263b1b051a051618060b48694506264b0b6a760b4b67164b06180a630b6a760b4869484b064b0a6306320b6a760b480a37183a253605250b19781b6714031))).map Grid.toRows)
private def box19941_21_gram148_run32 : Option (Grid 12) := box19941_21_gram148_run32Rows.map Grid.ofRows
private theorem box19941_21_gram148_run32_eq : (box19941_21_gram148_run0.bind (run row19941Orientation.signs 32 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062653263b1b051a051618060b48694506264b0b6a760b4b67164b06180a630b6a760b4869484b064b0a6306320b6a760b480a37183a253605250b19781b6714031)) = box19941_21_gram148_run32 := by decide +kernel

private def box19941_21_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram148_run32.bind (run row19941Orientation.signs 28 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062))).map Grid.toRows)
private def box19941_21_gram148_run64 : Option (Grid 12) := box19941_21_gram148_run64Rows.map Grid.ofRows
private theorem box19941_21_gram148_run64_eq : (box19941_21_gram148_run32.bind (run row19941Orientation.signs 28 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062)) = box19941_21_gram148_run64 := by decide +kernel

private theorem box19941_21_gram148_run : box19941_21_gram142_right.bind (run row19941Orientation.signs 92 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062653263b1b051a051618060b48694506264b0b6a760b4b67164b06180a630b6a760b4869484b064b0a6306320b6a760b480a37183a253605250b19781b671403164b0a630612043bab6a79184a8b3a1b3a0b387a3b073a6536532a5b1a0b1a051a341403184b06320a5b4a1b4a1b381b370b3a043605254b143b150b1b731b031) = box19941_21_gram148_run64 :=
  run_from_eq row19941Orientation.signs 32 60 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062653263b1b051a051618060b48694506264b0b6a760b4b67164b06180a630b6a760b4869484b064b0a6306320b6a760b480a37183a253605250b19781b671403164b0a630612043bab6a79184a8b3a1b3a0b387a3b073a6536532a5b1a0b1a051a341403184b06320a5b4a1b4a1b381b370b3a043605254b143b150b1b731b031 box19941_21_gram148_run0_eq (run_from_eq row19941Orientation.signs 32 28 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062653263b1b051a051618060b48694506264b0b6a760b4b67164b06180a630b6a760b4869484b064b0a6306320b6a760b480a37183a253605250b19781b6714031 box19941_21_gram148_run32_eq (box19941_21_gram148_run64_eq))

def box19941_21_gram148 : Tree 12 := .close 92 0x809480a3a063906292719761726184b063b060b49184b65472a380a3a263a06361526532b05184b064b063b061b460b4b654a0b380a35062653263b1b051a051618060b48694506264b0b6a760b4b67164b06180a630b6a760b4869484b064b0a6306320b6a760b480a37183a253605250b19781b671403164b0a630612043bab6a79184a8b3a1b3a0b387a3b073a6536532a5b1a0b1a051a341403184b06320a5b4a1b4a1b381b370b3a043605254b143b150b1b731b031
private theorem box19941_21_gram148_checked : box19941_21_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram142_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram148_run (by decide +kernel)

def box19941_21_gram142 : Tree 12 := .split 15 0x65326320605250b165716120b073605250b170818173b073708187b381b3 1 11 (82107188418114) box19941_21_gram143 box19941_21_gram148
private theorem box19941_21_gram142_checked : box19941_21_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram140_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram142_run box19941_21_gram142_left_eq box19941_21_gram142_right_eq box19941_21_gram143_checked box19941_21_gram148_checked

def box19941_21_gram140 : Tree 12 := .split 0 0x0 3 11 (-133042462559800) box19941_21_gram141 box19941_21_gram142
private theorem box19941_21_gram140_checked : box19941_21_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram139_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram140_run box19941_21_gram140_left_eq box19941_21_gram140_right_eq box19941_21_gram141_checked box19941_21_gram142_checked

private def box19941_21_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram139_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4b341435174baa1b454b1))).map Grid.toRows)
private def box19941_21_gram149_run0 : Option (Grid 12) := box19941_21_gram149_run0Rows.map Grid.ofRows
private theorem box19941_21_gram149_run0_eq : (box19941_21_gram139_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4b341435174baa1b454b1)) = box19941_21_gram149_run0 := by decide +kernel

private theorem box19941_21_gram149_run : box19941_21_gram139_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4b341435174baa1b454b1) = box19941_21_gram149_run0 :=
  box19941_21_gram149_run0_eq

private def box19941_21_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram149_run0 0 0 3 11 (-128730531746324) false).map Grid.toRows)
private def box19941_21_gram149_left : Option (Grid 12) := box19941_21_gram149_leftRows.map Grid.ofRows
private theorem box19941_21_gram149_left_eq : splitChild? row19941Orientation.signs box19941_21_gram149_run0 0 0 3 11 (-128730531746324) false = box19941_21_gram149_left := by decide +kernel

private def box19941_21_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram149_run0 0 0 3 11 (-128730531746324) true).map Grid.toRows)
private def box19941_21_gram149_right : Option (Grid 12) := box19941_21_gram149_rightRows.map Grid.ofRows
private theorem box19941_21_gram149_right_eq : splitChild? row19941Orientation.signs box19941_21_gram149_run0 0 0 3 11 (-128730531746324) true = box19941_21_gram149_right := by decide +kernel

private def box19941_21_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram149_left.bind (run row19941Orientation.signs 32 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b150b1b9819781b671b34190317031403164b043b0b9806120b6a79076b26560b4a674917487b381b371838173b0738073605243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b07361526052653243b150b1b341403174ba63b887b381b370b3b07364b143b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram150_run0 : Option (Grid 12) := box19941_21_gram150_run0Rows.map Grid.ofRows
private theorem box19941_21_gram150_run0_eq : (box19941_21_gram149_left.bind (run row19941Orientation.signs 32 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b150b1b9819781b671b34190317031403164b043b0b9806120b6a79076b26560b4a674917487b381b371838173b0738073605243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b07361526052653243b150b1b341403174ba63b887b381b370b3b07364b143b1b671b731b031)) = box19941_21_gram150_run0 := by decide +kernel

private def box19941_21_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram150_run0.bind (run row19941Orientation.signs 32 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b150b1b9819781b671b34190317031403164b043b0b9806120b6a79076b26560b4a674917487b381b371838173b0738073605243b150b19781b671b34190317031))).map Grid.toRows)
private def box19941_21_gram150_run32 : Option (Grid 12) := box19941_21_gram150_run32Rows.map Grid.ofRows
private theorem box19941_21_gram150_run32_eq : (box19941_21_gram150_run0.bind (run row19941Orientation.signs 32 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b150b1b9819781b671b34190317031403164b043b0b9806120b6a79076b26560b4a674917487b381b371838173b0738073605243b150b19781b671b34190317031)) = box19941_21_gram150_run32 := by decide +kernel

private def box19941_21_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram150_run32.bind (run row19941Orientation.signs 23 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b1))).map Grid.toRows)
private def box19941_21_gram150_run64 : Option (Grid 12) := box19941_21_gram150_run64Rows.map Grid.ofRows
private theorem box19941_21_gram150_run64_eq : (box19941_21_gram150_run32.bind (run row19941Orientation.signs 23 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b1)) = box19941_21_gram150_run64 := by decide +kernel

private theorem box19941_21_gram150_run : box19941_21_gram149_left.bind (run row19941Orientation.signs 87 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b150b1b9819781b671b34190317031403164b043b0b9806120b6a79076b26560b4a674917487b381b371838173b0738073605243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b07361526052653243b150b1b341403174ba63b887b381b370b3b07364b143b1b671b731b031) = box19941_21_gram150_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b150b1b9819781b671b34190317031403164b043b0b9806120b6a79076b26560b4a674917487b381b371838173b0738073605243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b07361526052653243b150b1b341403174ba63b887b381b370b3b07364b143b1b671b731b031 box19941_21_gram150_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b150b1b9819781b671b34190317031403164b043b0b9806120b6a79076b26560b4a674917487b381b371838173b0738073605243b150b19781b671b34190317031 box19941_21_gram150_run32_eq (box19941_21_gram150_run64_eq))

def box19941_21_gram150 : Tree 12 := .close 87 0x849084104098809481b381738073906292b1403184b043b0b980b26560b4917487b38073b2539062605243b192b150b1b9819781b671b34190317031403164b043b0b9806120b6a79076b26560b4a674917487b381b371838173b0738073605243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b07361526052653243b150b1b341403174ba63b887b381b370b3b07364b143b1b671b731b031
private theorem box19941_21_gram150_checked : box19941_21_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram150_run (by decide +kernel)

private def box19941_21_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram149_right.bind (run row19941Orientation.signs 10 0x65326320605250b170818173b073708187b381b3))).map Grid.toRows)
private def box19941_21_gram151_run0 : Option (Grid 12) := box19941_21_gram151_run0Rows.map Grid.ofRows
private theorem box19941_21_gram151_run0_eq : (box19941_21_gram149_right.bind (run row19941Orientation.signs 10 0x65326320605250b170818173b073708187b381b3)) = box19941_21_gram151_run0 := by decide +kernel

private theorem box19941_21_gram151_run : box19941_21_gram149_right.bind (run row19941Orientation.signs 10 0x65326320605250b170818173b073708187b381b3) = box19941_21_gram151_run0 :=
  box19941_21_gram151_run0_eq

private def box19941_21_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram151_run0 0 0 1 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram151_left : Option (Grid 12) := box19941_21_gram151_leftRows.map Grid.ofRows
private theorem box19941_21_gram151_left_eq : splitChild? row19941Orientation.signs box19941_21_gram151_run0 0 0 1 11 (82107188418114) false = box19941_21_gram151_left := by decide +kernel

private def box19941_21_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram151_run0 0 0 1 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram151_right : Option (Grid 12) := box19941_21_gram151_rightRows.map Grid.ofRows
private theorem box19941_21_gram151_right_eq : splitChild? row19941Orientation.signs box19941_21_gram151_run0 0 0 1 11 (82107188418114) true = box19941_21_gram151_right := by decide +kernel

private def box19941_21_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram151_left.bind (run row19941Orientation.signs 10 0x605250b16320b073b652605250b1b251b051b731))).map Grid.toRows)
private def box19941_21_gram152_run0 : Option (Grid 12) := box19941_21_gram152_run0Rows.map Grid.ofRows
private theorem box19941_21_gram152_run0_eq : (box19941_21_gram151_left.bind (run row19941Orientation.signs 10 0x605250b16320b073b652605250b1b251b051b731)) = box19941_21_gram152_run0 := by decide +kernel

private theorem box19941_21_gram152_run : box19941_21_gram151_left.bind (run row19941Orientation.signs 10 0x605250b16320b073b652605250b1b251b051b731) = box19941_21_gram152_run0 :=
  box19941_21_gram152_run0_eq

private def box19941_21_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram152_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram152_left : Option (Grid 12) := box19941_21_gram152_leftRows.map Grid.ofRows
private theorem box19941_21_gram152_left_eq : splitChild? row19941Orientation.signs box19941_21_gram152_run0 0 0 4 11 (59244553927812) false = box19941_21_gram152_left := by decide +kernel

private def box19941_21_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram152_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram152_right : Option (Grid 12) := box19941_21_gram152_rightRows.map Grid.ofRows
private theorem box19941_21_gram152_right_eq : splitChild? row19941Orientation.signs box19941_21_gram152_run0 0 0 4 11 (59244553927812) true = box19941_21_gram152_right := by decide +kernel

private def box19941_21_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram152_left.bind (run row19941Orientation.signs 18 0x61b4b6a7b671a630612060b4b671a34164b04351a051612071baa5b4a1b454b140b1b671))).map Grid.toRows)
private def box19941_21_gram153_run0 : Option (Grid 12) := box19941_21_gram153_run0Rows.map Grid.ofRows
private theorem box19941_21_gram153_run0_eq : (box19941_21_gram152_left.bind (run row19941Orientation.signs 18 0x61b4b6a7b671a630612060b4b671a34164b04351a051612071baa5b4a1b454b140b1b671)) = box19941_21_gram153_run0 := by decide +kernel

private theorem box19941_21_gram153_run : box19941_21_gram152_left.bind (run row19941Orientation.signs 18 0x61b4b6a7b671a630612060b4b671a34164b04351a051612071baa5b4a1b454b140b1b671) = box19941_21_gram153_run0 :=
  box19941_21_gram153_run0_eq

private def box19941_21_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram153_run0 0 0 3 11 (-122565835949946) false).map Grid.toRows)
private def box19941_21_gram153_left : Option (Grid 12) := box19941_21_gram153_leftRows.map Grid.ofRows
private theorem box19941_21_gram153_left_eq : splitChild? row19941Orientation.signs box19941_21_gram153_run0 0 0 3 11 (-122565835949946) false = box19941_21_gram153_left := by decide +kernel

private def box19941_21_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram153_run0 0 0 3 11 (-122565835949946) true).map Grid.toRows)
private def box19941_21_gram153_right : Option (Grid 12) := box19941_21_gram153_rightRows.map Grid.ofRows
private theorem box19941_21_gram153_right_eq : splitChild? row19941Orientation.signs box19941_21_gram153_run0 0 0 3 11 (-122565835949946) true = box19941_21_gram153_right := by decide +kernel

private def box19941_21_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram153_left.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918464b19781b67184b06180869481738073605250b140b1703184b064b071ba87b381b380b3b073b671b731))).map Grid.toRows)
private def box19941_21_gram154_run0 : Option (Grid 12) := box19941_21_gram154_run0Rows.map Grid.ofRows
private theorem box19941_21_gram154_run0_eq : (box19941_21_gram153_left.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918464b19781b67184b06180869481738073605250b140b1703184b064b071ba87b381b380b3b073b671b731)) = box19941_21_gram154_run0 := by decide +kernel

private theorem box19941_21_gram154_run : box19941_21_gram153_left.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918464b19781b67184b06180869481738073605250b140b1703184b064b071ba87b381b380b3b073b671b731) = box19941_21_gram154_run0 :=
  box19941_21_gram154_run0_eq

def box19941_21_gram154 : Tree 12 := .close 32 0x809490629271976172616180726061b460b48694918464b19781b67184b06180869481738073605250b140b1703184b064b071ba87b381b380b3b073b671b731
private theorem box19941_21_gram154_checked : box19941_21_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram154_run (by decide +kernel)

private def box19941_21_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram153_right.bind (run row19941Orientation.signs 32 0x80949062927197617261613063b0b63061b460b4918497816351b05184b064b0b68061808694918480735062b05184b064b0b68060b480b370b35062b051b68060b48694506264b0b68060b4869464b0b680869464b0b680b6a786946052653284b064b0b680a6306320b6a7a0b460b4869481738073605264b150b140b184b0a6306120a0b460b487b381b380b370b3b073))).map Grid.toRows)
private def box19941_21_gram155_run0 : Option (Grid 12) := box19941_21_gram155_run0Rows.map Grid.ofRows
private theorem box19941_21_gram155_run0_eq : (box19941_21_gram153_right.bind (run row19941Orientation.signs 32 0x80949062927197617261613063b0b63061b460b4918497816351b05184b064b0b68061808694918480735062b05184b064b0b68060b480b370b35062b051b68060b48694506264b0b68060b4869464b0b680869464b0b680b6a786946052653284b064b0b680a6306320b6a7a0b460b4869481738073605264b150b140b184b0a6306120a0b460b487b381b380b370b3b073)) = box19941_21_gram155_run0 := by decide +kernel

private def box19941_21_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram155_run0.bind (run row19941Orientation.signs 32 0x80949062927197617261613063b0b63061b460b4918497816351b05184b064b0b68061808694918480735062b05184b064b0b68060b480b370b35062b051b68060b48694506264b0b68060b4869464b0b680))).map Grid.toRows)
private def box19941_21_gram155_run32 : Option (Grid 12) := box19941_21_gram155_run32Rows.map Grid.ofRows
private theorem box19941_21_gram155_run32_eq : (box19941_21_gram155_run0.bind (run row19941Orientation.signs 32 0x80949062927197617261613063b0b63061b460b4918497816351b05184b064b0b68061808694918480735062b05184b064b0b68060b480b370b35062b051b68060b48694506264b0b68060b4869464b0b680)) = box19941_21_gram155_run32 := by decide +kernel

private def box19941_21_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram155_run32.bind (run row19941Orientation.signs 9 0x80949062927197617261613063b0b63061b4))).map Grid.toRows)
private def box19941_21_gram155_run64 : Option (Grid 12) := box19941_21_gram155_run64Rows.map Grid.ofRows
private theorem box19941_21_gram155_run64_eq : (box19941_21_gram155_run32.bind (run row19941Orientation.signs 9 0x80949062927197617261613063b0b63061b4)) = box19941_21_gram155_run64 := by decide +kernel

private theorem box19941_21_gram155_run : box19941_21_gram153_right.bind (run row19941Orientation.signs 73 0x80949062927197617261613063b0b63061b460b4918497816351b05184b064b0b68061808694918480735062b05184b064b0b68060b480b370b35062b051b68060b48694506264b0b68060b4869464b0b680869464b0b680b6a786946052653284b064b0b680a6306320b6a7a0b460b4869481738073605264b150b140b184b0a6306120a0b460b487b381b380b370b3b073) = box19941_21_gram155_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x80949062927197617261613063b0b63061b460b4918497816351b05184b064b0b68061808694918480735062b05184b064b0b68060b480b370b35062b051b68060b48694506264b0b68060b4869464b0b680869464b0b680b6a786946052653284b064b0b680a6306320b6a7a0b460b4869481738073605264b150b140b184b0a6306120a0b460b487b381b380b370b3b073 box19941_21_gram155_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x80949062927197617261613063b0b63061b460b4918497816351b05184b064b0b68061808694918480735062b05184b064b0b68060b480b370b35062b051b68060b48694506264b0b68060b4869464b0b680 box19941_21_gram155_run32_eq (box19941_21_gram155_run64_eq))

def box19941_21_gram155 : Tree 12 := .close 73 0x80949062927197617261613063b0b63061b460b4918497816351b05184b064b0b68061808694918480735062b05184b064b0b68060b480b370b35062b051b68060b48694506264b0b68060b4869464b0b680869464b0b680b6a786946052653284b064b0b680a6306320b6a7a0b460b4869481738073605264b150b140b184b0a6306120a0b460b487b381b380b370b3b073
private theorem box19941_21_gram155_checked : box19941_21_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram153_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram155_run (by decide +kernel)

def box19941_21_gram153 : Tree 12 := .split 18 0x61b4b6a7b671a630612060b4b671a34164b04351a051612071baa5b4a1b454b140b1b671 3 11 (-122565835949946) box19941_21_gram154 box19941_21_gram155
private theorem box19941_21_gram153_checked : box19941_21_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram153_run box19941_21_gram153_left_eq box19941_21_gram153_right_eq box19941_21_gram154_checked box19941_21_gram155_checked

private def box19941_21_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram152_right.bind (run row19941Orientation.signs 32 0xb980b94090b890a6a076a0b4b9a490a4a974a674a964b0548073b063506264b1b6a16370613074ba61b4a0b460b4b65487b3653264b1b7a1b6a1b7419041637074bab6a761b460b49184b65461526532a6b164b1b671b74184b06370612074bab6a761b460b464b1b671a671a051b741703174ba71baa1b461b474b164b154b140b1b6716120))).map Grid.toRows)
private def box19941_21_gram156_run0 : Option (Grid 12) := box19941_21_gram156_run0Rows.map Grid.ofRows
private theorem box19941_21_gram156_run0_eq : (box19941_21_gram152_right.bind (run row19941Orientation.signs 32 0xb980b94090b890a6a076a0b4b9a490a4a974a674a964b0548073b063506264b1b6a16370613074ba61b4a0b460b4b65487b3653264b1b7a1b6a1b7419041637074bab6a761b460b49184b65461526532a6b164b1b671b74184b06370612074bab6a761b460b464b1b671a671a051b741703174ba71baa1b461b474b164b154b140b1b6716120)) = box19941_21_gram156_run0 := by decide +kernel

private def box19941_21_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram156_run0.bind (run row19941Orientation.signs 32 0xb980b94090b890a6a076a0b4b9a490a4a974a674a964b0548073b063506264b1b6a16370613074ba61b4a0b460b4b65487b3653264b1b7a1b6a1b7419041637074bab6a761b4))).map Grid.toRows)
private def box19941_21_gram156_run32 : Option (Grid 12) := box19941_21_gram156_run32Rows.map Grid.ofRows
private theorem box19941_21_gram156_run32_eq : (box19941_21_gram156_run0.bind (run row19941Orientation.signs 32 0xb980b94090b890a6a076a0b4b9a490a4a974a674a964b0548073b063506264b1b6a16370613074ba61b4a0b460b4b65487b3653264b1b7a1b6a1b7419041637074bab6a761b4)) = box19941_21_gram156_run32 := by decide +kernel

private def box19941_21_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram156_run32.bind (run row19941Orientation.signs 3 0xb980b94090b8))).map Grid.toRows)
private def box19941_21_gram156_run64 : Option (Grid 12) := box19941_21_gram156_run64Rows.map Grid.ofRows
private theorem box19941_21_gram156_run64_eq : (box19941_21_gram156_run32.bind (run row19941Orientation.signs 3 0xb980b94090b8)) = box19941_21_gram156_run64 := by decide +kernel

private theorem box19941_21_gram156_run : box19941_21_gram152_right.bind (run row19941Orientation.signs 67 0xb980b94090b890a6a076a0b4b9a490a4a974a674a964b0548073b063506264b1b6a16370613074ba61b4a0b460b4b65487b3653264b1b7a1b6a1b7419041637074bab6a761b460b49184b65461526532a6b164b1b671b74184b06370612074bab6a761b460b464b1b671a671a051b741703174ba71baa1b461b474b164b154b140b1b6716120) = box19941_21_gram156_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0xb980b94090b890a6a076a0b4b9a490a4a974a674a964b0548073b063506264b1b6a16370613074ba61b4a0b460b4b65487b3653264b1b7a1b6a1b7419041637074bab6a761b460b49184b65461526532a6b164b1b671b74184b06370612074bab6a761b460b464b1b671a671a051b741703174ba71baa1b461b474b164b154b140b1b6716120 box19941_21_gram156_run0_eq (run_from_eq row19941Orientation.signs 32 3 0xb980b94090b890a6a076a0b4b9a490a4a974a674a964b0548073b063506264b1b6a16370613074ba61b4a0b460b4b65487b3653264b1b7a1b6a1b7419041637074bab6a761b4 box19941_21_gram156_run32_eq (box19941_21_gram156_run64_eq))

def box19941_21_gram156 : Tree 12 := .close 67 0xb980b94090b890a6a076a0b4b9a490a4a974a674a964b0548073b063506264b1b6a16370613074ba61b4a0b460b4b65487b3653264b1b7a1b6a1b7419041637074bab6a761b460b49184b65461526532a6b164b1b671b74184b06370612074bab6a761b460b464b1b671a671a051b741703174ba71baa1b461b474b164b154b140b1b6716120
private theorem box19941_21_gram156_checked : box19941_21_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram156_run (by decide +kernel)

def box19941_21_gram152 : Tree 12 := .split 10 0x605250b16320b073b652605250b1b251b051b731 4 11 (59244553927812) box19941_21_gram153 box19941_21_gram156
private theorem box19941_21_gram152_checked : box19941_21_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram151_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram152_run box19941_21_gram152_left_eq box19941_21_gram152_right_eq box19941_21_gram153_checked box19941_21_gram156_checked

private def box19941_21_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram151_right.bind (run row19941Orientation.signs 32 0xb094b084906292b18490b980906292b190b19041b980b26560b49174906292b19781b671b98061209076b26560b491849781b671904184b064b06180b6a79184b97471838073a65360526532a5b150b140b1a34184b0632074ba86a7a1b4a8b387b381b370b3b0736052a3b143b150b140b1b251b731b031))).map Grid.toRows)
private def box19941_21_gram157_run0 : Option (Grid 12) := box19941_21_gram157_run0Rows.map Grid.ofRows
private theorem box19941_21_gram157_run0_eq : (box19941_21_gram151_right.bind (run row19941Orientation.signs 32 0xb094b084906292b18490b980906292b190b19041b980b26560b49174906292b19781b671b98061209076b26560b491849781b671904184b064b06180b6a79184b97471838073a65360526532a5b150b140b1a34184b0632074ba86a7a1b4a8b387b381b370b3b0736052a3b143b150b140b1b251b731b031)) = box19941_21_gram157_run0 := by decide +kernel

private def box19941_21_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram157_run0.bind (run row19941Orientation.signs 28 0xb094b084906292b18490b980906292b190b19041b980b26560b49174906292b19781b671b98061209076b26560b491849781b671904184b0))).map Grid.toRows)
private def box19941_21_gram157_run32 : Option (Grid 12) := box19941_21_gram157_run32Rows.map Grid.ofRows
private theorem box19941_21_gram157_run32_eq : (box19941_21_gram157_run0.bind (run row19941Orientation.signs 28 0xb094b084906292b18490b980906292b190b19041b980b26560b49174906292b19781b671b98061209076b26560b491849781b671904184b0)) = box19941_21_gram157_run32 := by decide +kernel

private theorem box19941_21_gram157_run : box19941_21_gram151_right.bind (run row19941Orientation.signs 60 0xb094b084906292b18490b980906292b190b19041b980b26560b49174906292b19781b671b98061209076b26560b491849781b671904184b064b06180b6a79184b97471838073a65360526532a5b150b140b1a34184b0632074ba86a7a1b4a8b387b381b370b3b0736052a3b143b150b140b1b251b731b031) = box19941_21_gram157_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xb094b084906292b18490b980906292b190b19041b980b26560b49174906292b19781b671b98061209076b26560b491849781b671904184b064b06180b6a79184b97471838073a65360526532a5b150b140b1a34184b0632074ba86a7a1b4a8b387b381b370b3b0736052a3b143b150b140b1b251b731b031 box19941_21_gram157_run0_eq (box19941_21_gram157_run32_eq)

def box19941_21_gram157 : Tree 12 := .close 60 0xb094b084906292b18490b980906292b190b19041b980b26560b49174906292b19781b671b98061209076b26560b491849781b671904184b064b06180b6a79184b97471838073a65360526532a5b150b140b1a34184b0632074ba86a7a1b4a8b387b381b370b3b0736052a3b143b150b140b1b251b731b031
private theorem box19941_21_gram157_checked : box19941_21_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram157_run (by decide +kernel)

def box19941_21_gram151 : Tree 12 := .split 10 0x65326320605250b170818173b073708187b381b3 1 11 (82107188418114) box19941_21_gram152 box19941_21_gram157
private theorem box19941_21_gram151_checked : box19941_21_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram149_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram151_run box19941_21_gram151_left_eq box19941_21_gram151_right_eq box19941_21_gram152_checked box19941_21_gram157_checked

def box19941_21_gram149 : Tree 12 := .split 8 0x70b4b07370b4b341435174baa1b454b1 3 11 (-128730531746324) box19941_21_gram150 box19941_21_gram151
private theorem box19941_21_gram149_checked : box19941_21_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram149_run box19941_21_gram149_left_eq box19941_21_gram149_right_eq box19941_21_gram150_checked box19941_21_gram151_checked

def box19941_21_gram139 : Tree 12 := .split 4 0xb652b251b051b731 4 11 (47813236682661) box19941_21_gram140 box19941_21_gram149
private theorem box19941_21_gram139_checked : box19941_21_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram138_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram139_run box19941_21_gram139_left_eq box19941_21_gram139_right_eq box19941_21_gram140_checked box19941_21_gram149_checked

private def box19941_21_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram138_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram158_run0 : Option (Grid 12) := box19941_21_gram158_run0Rows.map Grid.ofRows
private theorem box19941_21_gram158_run0_eq : (box19941_21_gram138_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram158_run0 := by decide +kernel

private theorem box19941_21_gram158_run : box19941_21_gram138_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram158_run0 :=
  box19941_21_gram158_run0_eq

def box19941_21_gram158 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram158_checked : box19941_21_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram158_run (by decide +kernel)

def box19941_21_gram138 : Tree 12 := .split 0 0x0 1 11 (93538505663265) box19941_21_gram139 box19941_21_gram158
theorem box19941_21_gram138_checked : box19941_21_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram137_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram138_run box19941_21_gram138_left_eq box19941_21_gram138_right_eq box19941_21_gram139_checked box19941_21_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
