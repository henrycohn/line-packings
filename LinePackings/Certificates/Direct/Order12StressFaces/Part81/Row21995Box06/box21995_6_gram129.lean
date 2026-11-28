module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram103_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_6_gram129_run0 : Option (Grid 12) := box21995_6_gram129_run0Rows.map Grid.ofRows
private theorem box21995_6_gram129_run0_eq : (box21995_6_gram103_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_6_gram129_run0 := by decide +kernel

private theorem box21995_6_gram129_run : box21995_6_gram103_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_6_gram129_run0 :=
  box21995_6_gram129_run0_eq

private def box21995_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram129_run0 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box21995_6_gram129_left : Option (Grid 12) := box21995_6_gram129_leftRows.map Grid.ofRows
private theorem box21995_6_gram129_left_eq : splitChild? row21995Orientation.signs box21995_6_gram129_run0 0 0 0 5 (184853645763409) false = box21995_6_gram129_left := by decide +kernel

private def box21995_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram129_run0 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box21995_6_gram129_right : Option (Grid 12) := box21995_6_gram129_rightRows.map Grid.ofRows
private theorem box21995_6_gram129_right_eq : splitChild? row21995Orientation.signs box21995_6_gram129_run0 0 0 0 5 (184853645763409) true = box21995_6_gram129_right := by decide +kernel

private def box21995_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram129_left.bind (run row21995Orientation.signs 32 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b460946021307120321074ba97b873857194215360b2b73275329781b690b460946021307120321074ba73857194b253215360b2b73275327491b690b460946021307120321074ba97b87385b253705360b2b7327532b690b460213032107385b25360b2753291b0b690b390213032107385b253703290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram130_run0 : Option (Grid 12) := box21995_6_gram130_run0Rows.map Grid.ofRows
private theorem box21995_6_gram130_run0_eq : (box21995_6_gram129_left.bind (run row21995Orientation.signs 32 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b460946021307120321074ba97b873857194215360b2b73275329781b690b460946021307120321074ba73857194b253215360b2b73275327491b690b460946021307120321074ba97b87385b253705360b2b7327532b690b460213032107385b25360b2753291b0b690b390213032107385b253703290b1b351b251b051325021505310)) = box21995_6_gram130_run0 := by decide +kernel

private def box21995_6_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram130_run0.bind (run row21995Orientation.signs 32 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b460946021307120321074ba97b873857194215360b2b73275329781b690b460946021307120321074ba73857194b253215360b2b73275327491b690b460946021307120))).map Grid.toRows)
private def box21995_6_gram130_run32 : Option (Grid 12) := box21995_6_gram130_run32Rows.map Grid.ofRows
private theorem box21995_6_gram130_run32_eq : (box21995_6_gram130_run0.bind (run row21995Orientation.signs 32 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b460946021307120321074ba97b873857194215360b2b73275329781b690b460946021307120321074ba73857194b253215360b2b73275327491b690b460946021307120)) = box21995_6_gram130_run32 := by decide +kernel

private def box21995_6_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram130_run32.bind (run row21995Orientation.signs 32 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b4609460))).map Grid.toRows)
private def box21995_6_gram130_run64 : Option (Grid 12) := box21995_6_gram130_run64Rows.map Grid.ofRows
private theorem box21995_6_gram130_run64_eq : (box21995_6_gram130_run32.bind (run row21995Orientation.signs 32 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b4609460)) = box21995_6_gram130_run64 := by decide +kernel

private def box21995_6_gram130_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram130_run64.bind (run row21995Orientation.signs 12 0x906490838053607240727642704280327691749197819871))).map Grid.toRows)
private def box21995_6_gram130_run96 : Option (Grid 12) := box21995_6_gram130_run96Rows.map Grid.ofRows
private theorem box21995_6_gram130_run96_eq : (box21995_6_gram130_run64.bind (run row21995Orientation.signs 12 0x906490838053607240727642704280327691749197819871)) = box21995_6_gram130_run96 := by decide +kernel

private theorem box21995_6_gram130_run : box21995_6_gram129_left.bind (run row21995Orientation.signs 108 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b460946021307120321074ba97b873857194215360b2b73275329781b690b460946021307120321074ba73857194b253215360b2b73275327491b690b460946021307120321074ba97b87385b253705360b2b7327532b690b460213032107385b25360b2753291b0b690b390213032107385b253703290b1b351b251b051325021505310) = box21995_6_gram130_run96 :=
  run_from_eq row21995Orientation.signs 32 76 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b460946021307120321074ba97b873857194215360b2b73275329781b690b460946021307120321074ba73857194b253215360b2b73275327491b690b460946021307120321074ba97b87385b253705360b2b7327532b690b460213032107385b25360b2753291b0b690b390213032107385b253703290b1b351b251b051325021505310 box21995_6_gram130_run0_eq (run_from_eq row21995Orientation.signs 32 44 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b460946021307120321074ba97b873857194215360b2b73275329781b690b460946021307120321074ba73857194b253215360b2b73275327491b690b460946021307120 box21995_6_gram130_run32_eq (run_from_eq row21995Orientation.signs 32 12 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b4609460 box21995_6_gram130_run64_eq (box21995_6_gram130_run96_eq)))

def box21995_6_gram130 : Tree 12 := .close 108 0x90649083805360724072764270428032769174919781987194718271974142b0b4a071906190974074baa0974296719461949283b2538253978194718271b7517051974174ba719497819471b751719475329781b460946021307120321074ba97b873857194215360b2b73275329781b690b460946021307120321074ba73857194b253215360b2b73275327491b690b460946021307120321074ba97b87385b253705360b2b7327532b690b460213032107385b25360b2753291b0b690b390213032107385b253703290b1b351b251b051325021505310
private theorem box21995_6_gram130_checked : box21995_6_gram130.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram129_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram130_run (by decide +kernel)

private def box21995_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram129_right.bind (run row21995Orientation.signs 8 0x32102153703232107385215321505310))).map Grid.toRows)
private def box21995_6_gram131_run0 : Option (Grid 12) := box21995_6_gram131_run0Rows.map Grid.ofRows
private theorem box21995_6_gram131_run0_eq : (box21995_6_gram129_right.bind (run row21995Orientation.signs 8 0x32102153703232107385215321505310)) = box21995_6_gram131_run0 := by decide +kernel

private theorem box21995_6_gram131_run : box21995_6_gram129_right.bind (run row21995Orientation.signs 8 0x32102153703232107385215321505310) = box21995_6_gram131_run0 :=
  box21995_6_gram131_run0_eq

private def box21995_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram131_run0 0 0 1 11 (148152113736709) false).map Grid.toRows)
private def box21995_6_gram131_left : Option (Grid 12) := box21995_6_gram131_leftRows.map Grid.ofRows
private theorem box21995_6_gram131_left_eq : splitChild? row21995Orientation.signs box21995_6_gram131_run0 0 0 1 11 (148152113736709) false = box21995_6_gram131_left := by decide +kernel

private def box21995_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram131_run0 0 0 1 11 (148152113736709) true).map Grid.toRows)
private def box21995_6_gram131_right : Option (Grid 12) := box21995_6_gram131_rightRows.map Grid.ofRows
private theorem box21995_6_gram131_right_eq : splitChild? row21995Orientation.signs box21995_6_gram131_run0 0 0 1 11 (148152113736709) true = box21995_6_gram131_right := by decide +kernel

private def box21995_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram131_left.bind (run row21995Orientation.signs 17 0xb69060b2b69060b2b69060b2b69060b2b69060b2b69060b2b690b720b253b351b051))).map Grid.toRows)
private def box21995_6_gram132_run0 : Option (Grid 12) := box21995_6_gram132_run0Rows.map Grid.ofRows
private theorem box21995_6_gram132_run0_eq : (box21995_6_gram131_left.bind (run row21995Orientation.signs 17 0xb69060b2b69060b2b69060b2b69060b2b69060b2b69060b2b690b720b253b351b051)) = box21995_6_gram132_run0 := by decide +kernel

private theorem box21995_6_gram132_run : box21995_6_gram131_left.bind (run row21995Orientation.signs 17 0xb69060b2b69060b2b69060b2b69060b2b69060b2b69060b2b690b720b253b351b051) = box21995_6_gram132_run0 :=
  box21995_6_gram132_run0_eq

private def box21995_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram132_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box21995_6_gram132_left : Option (Grid 12) := box21995_6_gram132_leftRows.map Grid.ofRows
private theorem box21995_6_gram132_left_eq : splitChild? row21995Orientation.signs box21995_6_gram132_run0 0 0 0 5 (195613790125226) false = box21995_6_gram132_left := by decide +kernel

private def box21995_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram132_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box21995_6_gram132_right : Option (Grid 12) := box21995_6_gram132_rightRows.map Grid.ofRows
private theorem box21995_6_gram132_right_eq : splitChild? row21995Orientation.signs box21995_6_gram132_run0 0 0 0 5 (195613790125226) true = box21995_6_gram132_right := by decide +kernel

private def box21995_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram132_left.bind (run row21995Orientation.signs 32 0xa09797a4a09470947491a0914091978194719741946074baa1b997b87194a0b260b2b732749191b0b6907120321074ba97b87385b753b2537053b351b051b46021505310))).map Grid.toRows)
private def box21995_6_gram133_run0 : Option (Grid 12) := box21995_6_gram133_run0Rows.map Grid.ofRows
private theorem box21995_6_gram133_run0_eq : (box21995_6_gram132_left.bind (run row21995Orientation.signs 32 0xa09797a4a09470947491a0914091978194719741946074baa1b997b87194a0b260b2b732749191b0b6907120321074ba97b87385b753b2537053b351b051b46021505310)) = box21995_6_gram133_run0 := by decide +kernel

private def box21995_6_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram133_run0.bind (run row21995Orientation.signs 2 0xa09797a4))).map Grid.toRows)
private def box21995_6_gram133_run32 : Option (Grid 12) := box21995_6_gram133_run32Rows.map Grid.ofRows
private theorem box21995_6_gram133_run32_eq : (box21995_6_gram133_run0.bind (run row21995Orientation.signs 2 0xa09797a4)) = box21995_6_gram133_run32 := by decide +kernel

private theorem box21995_6_gram133_run : box21995_6_gram132_left.bind (run row21995Orientation.signs 34 0xa09797a4a09470947491a0914091978194719741946074baa1b997b87194a0b260b2b732749191b0b6907120321074ba97b87385b753b2537053b351b051b46021505310) = box21995_6_gram133_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xa09797a4a09470947491a0914091978194719741946074baa1b997b87194a0b260b2b732749191b0b6907120321074ba97b87385b753b2537053b351b051b46021505310 box21995_6_gram133_run0_eq (box21995_6_gram133_run32_eq)

def box21995_6_gram133 : Tree 12 := .close 34 0xa09797a4a09470947491a0914091978194719741946074baa1b997b87194a0b260b2b732749191b0b6907120321074ba97b87385b753b2537053b351b051b46021505310
private theorem box21995_6_gram133_checked : box21995_6_gram133.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram132_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram133_run (by decide +kernel)

private def box21995_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram132_right.bind (run row21995Orientation.signs 32 0xa194a17491747491978197419460712074baa1b9719470947153215360b2b732409191b0b690b4909460321074ba97b8738598b39083b753b2532153805360b2b351b051b460325021505310))).map Grid.toRows)
private def box21995_6_gram134_run0 : Option (Grid 12) := box21995_6_gram134_run0Rows.map Grid.ofRows
private theorem box21995_6_gram134_run0_eq : (box21995_6_gram132_right.bind (run row21995Orientation.signs 32 0xa194a17491747491978197419460712074baa1b9719470947153215360b2b732409191b0b690b4909460321074ba97b8738598b39083b753b2532153805360b2b351b051b460325021505310)) = box21995_6_gram134_run0 := by decide +kernel

private def box21995_6_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram134_run0.bind (run row21995Orientation.signs 6 0xa194a1749174749197819741))).map Grid.toRows)
private def box21995_6_gram134_run32 : Option (Grid 12) := box21995_6_gram134_run32Rows.map Grid.ofRows
private theorem box21995_6_gram134_run32_eq : (box21995_6_gram134_run0.bind (run row21995Orientation.signs 6 0xa194a1749174749197819741)) = box21995_6_gram134_run32 := by decide +kernel

private theorem box21995_6_gram134_run : box21995_6_gram132_right.bind (run row21995Orientation.signs 38 0xa194a17491747491978197419460712074baa1b9719470947153215360b2b732409191b0b690b4909460321074ba97b8738598b39083b753b2532153805360b2b351b051b460325021505310) = box21995_6_gram134_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa194a17491747491978197419460712074baa1b9719470947153215360b2b732409191b0b690b4909460321074ba97b8738598b39083b753b2532153805360b2b351b051b460325021505310 box21995_6_gram134_run0_eq (box21995_6_gram134_run32_eq)

def box21995_6_gram134 : Tree 12 := .close 38 0xa194a17491747491978197419460712074baa1b9719470947153215360b2b732409191b0b690b4909460321074ba97b8738598b39083b753b2532153805360b2b351b051b460325021505310
private theorem box21995_6_gram134_checked : box21995_6_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram132_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram134_run (by decide +kernel)

def box21995_6_gram132 : Tree 12 := .split 17 0xb69060b2b69060b2b69060b2b69060b2b69060b2b69060b2b690b720b253b351b051 0 5 (195613790125226) box21995_6_gram133 box21995_6_gram134
private theorem box21995_6_gram132_checked : box21995_6_gram132.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram131_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram132_run box21995_6_gram132_left_eq box21995_6_gram132_right_eq box21995_6_gram133_checked box21995_6_gram134_checked

private def box21995_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram131_right.bind (run row21995Orientation.signs 20 0x91a4a164a6906190946060b2a0914091b6909460a0b260b2b690a1b991b59583b25398b1b351b051))).map Grid.toRows)
private def box21995_6_gram135_run0 : Option (Grid 12) := box21995_6_gram135_run0Rows.map Grid.ofRows
private theorem box21995_6_gram135_run0_eq : (box21995_6_gram131_right.bind (run row21995Orientation.signs 20 0x91a4a164a6906190946060b2a0914091b6909460a0b260b2b690a1b991b59583b25398b1b351b051)) = box21995_6_gram135_run0 := by decide +kernel

private theorem box21995_6_gram135_run : box21995_6_gram131_right.bind (run row21995Orientation.signs 20 0x91a4a164a6906190946060b2a0914091b6909460a0b260b2b690a1b991b59583b25398b1b351b051) = box21995_6_gram135_run0 :=
  box21995_6_gram135_run0_eq

def box21995_6_gram135 : Tree 12 := .close 20 0x91a4a164a6906190946060b2a0914091b6909460a0b260b2b690a1b991b59583b25398b1b351b051
private theorem box21995_6_gram135_checked : box21995_6_gram135.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram131_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram135_run (by decide +kernel)

def box21995_6_gram131 : Tree 12 := .split 8 0x32102153703232107385215321505310 1 11 (148152113736709) box21995_6_gram132 box21995_6_gram135
private theorem box21995_6_gram131_checked : box21995_6_gram131.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram129_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram131_run box21995_6_gram131_left_eq box21995_6_gram131_right_eq box21995_6_gram132_checked box21995_6_gram135_checked

def box21995_6_gram129 : Tree 12 := .split 1 0x98b1 0 5 (184853645763409) box21995_6_gram130 box21995_6_gram131
theorem box21995_6_gram129_checked : box21995_6_gram129.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram103_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram129_run box21995_6_gram129_left_eq box21995_6_gram129_right_eq box21995_6_gram130_checked box21995_6_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
