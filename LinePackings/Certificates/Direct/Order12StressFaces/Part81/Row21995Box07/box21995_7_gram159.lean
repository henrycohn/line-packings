module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram125_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_7_gram159_run0 : Option (Grid 12) := box21995_7_gram159_run0Rows.map Grid.ofRows
private theorem box21995_7_gram159_run0_eq : (box21995_7_gram125_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_7_gram159_run0 := by decide +kernel

private theorem box21995_7_gram159_run : box21995_7_gram125_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_7_gram159_run0 :=
  box21995_7_gram159_run0_eq

private def box21995_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram159_run0 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box21995_7_gram159_left : Option (Grid 12) := box21995_7_gram159_leftRows.map Grid.ofRows
private theorem box21995_7_gram159_left_eq : splitChild? row21995Orientation.signs box21995_7_gram159_run0 0 0 0 5 (185233882200497) false = box21995_7_gram159_left := by decide +kernel

private def box21995_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram159_run0 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box21995_7_gram159_right : Option (Grid 12) := box21995_7_gram159_rightRows.map Grid.ofRows
private theorem box21995_7_gram159_right_eq : splitChild? row21995Orientation.signs box21995_7_gram159_run0 0 0 0 5 (185233882200497) true = box21995_7_gram159_right := by decide +kernel

private def box21995_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram159_left.bind (run row21995Orientation.signs 29 0x60b2b69071203210738521303210b253705360b27532b690213032107385b253753221303210213032107385a0b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram160_run0 : Option (Grid 12) := box21995_7_gram160_run0Rows.map Grid.ofRows
private theorem box21995_7_gram160_run0_eq : (box21995_7_gram159_left.bind (run row21995Orientation.signs 29 0x60b2b69071203210738521303210b253705360b27532b690213032107385b253753221303210213032107385a0b27032b351b251b05121505310)) = box21995_7_gram160_run0 := by decide +kernel

private theorem box21995_7_gram160_run : box21995_7_gram159_left.bind (run row21995Orientation.signs 29 0x60b2b69071203210738521303210b253705360b27532b690213032107385b253753221303210213032107385a0b27032b351b251b05121505310) = box21995_7_gram160_run0 :=
  box21995_7_gram160_run0_eq

private def box21995_7_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram160_run0 0 0 1 11 (148744380106102) false).map Grid.toRows)
private def box21995_7_gram160_left : Option (Grid 12) := box21995_7_gram160_leftRows.map Grid.ofRows
private theorem box21995_7_gram160_left_eq : splitChild? row21995Orientation.signs box21995_7_gram160_run0 0 0 1 11 (148744380106102) false = box21995_7_gram160_left := by decide +kernel

private def box21995_7_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram160_run0 0 0 1 11 (148744380106102) true).map Grid.toRows)
private def box21995_7_gram160_right : Option (Grid 12) := box21995_7_gram160_rightRows.map Grid.ofRows
private theorem box21995_7_gram160_right_eq : splitChild? row21995Orientation.signs box21995_7_gram160_run0 0 0 1 11 (148744380106102) true = box21995_7_gram160_right := by decide +kernel

private def box21995_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram160_left.bind (run row21995Orientation.signs 32 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741b690b460946074ba7385719460b2b7327532a0919781b690b460946074baa1b973857194b25360b2b73275329781b690b4609460b31074ba73857194b25360b2b73275327491b09191b0b690b390b4609460b31074ba97b87385b25360b2b7327532b09191b0b690b390b460b720b3107385b25360b2753290b1b351b051b690))).map Grid.toRows)
private def box21995_7_gram161_run0 : Option (Grid 12) := box21995_7_gram161_run0Rows.map Grid.ofRows
private theorem box21995_7_gram161_run0_eq : (box21995_7_gram160_left.bind (run row21995Orientation.signs 32 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741b690b460946074ba7385719460b2b7327532a0919781b690b460946074baa1b973857194b25360b2b73275329781b690b4609460b31074ba73857194b25360b2b73275327491b09191b0b690b390b4609460b31074ba97b87385b25360b2b7327532b09191b0b690b390b460b720b3107385b25360b2753290b1b351b051b690)) = box21995_7_gram161_run0 := by decide +kernel

private def box21995_7_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram161_run0.bind (run row21995Orientation.signs 32 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741b690b460946074ba7385719460b2b7327532a0919781b690b460946074baa1b973857194b25360b2b73275329781b690b4609460b31074ba73857194b25360b2))).map Grid.toRows)
private def box21995_7_gram161_run32 : Option (Grid 12) := box21995_7_gram161_run32Rows.map Grid.ofRows
private theorem box21995_7_gram161_run32_eq : (box21995_7_gram161_run0.bind (run row21995Orientation.signs 32 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741b690b460946074ba7385719460b2b7327532a0919781b690b460946074baa1b973857194b25360b2b73275329781b690b4609460b31074ba73857194b25360b2)) = box21995_7_gram161_run32 := by decide +kernel

private def box21995_7_gram161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram161_run32.bind (run row21995Orientation.signs 32 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741))).map Grid.toRows)
private def box21995_7_gram161_run64 : Option (Grid 12) := box21995_7_gram161_run64Rows.map Grid.ofRows
private theorem box21995_7_gram161_run64_eq : (box21995_7_gram161_run32.bind (run row21995Orientation.signs 32 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741)) = box21995_7_gram161_run64 := by decide +kernel

private def box21995_7_gram161_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram161_run64.bind (run row21995Orientation.signs 32 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0))).map Grid.toRows)
private def box21995_7_gram161_run96 : Option (Grid 12) := box21995_7_gram161_run96Rows.map Grid.ofRows
private theorem box21995_7_gram161_run96_eq : (box21995_7_gram161_run64.bind (run row21995Orientation.signs 32 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0)) = box21995_7_gram161_run96 := by decide +kernel

private def box21995_7_gram161_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram161_run96.bind (run row21995Orientation.signs 30 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190))).map Grid.toRows)
private def box21995_7_gram161_run128 : Option (Grid 12) := box21995_7_gram161_run128Rows.map Grid.ofRows
private theorem box21995_7_gram161_run128_eq : (box21995_7_gram161_run96.bind (run row21995Orientation.signs 30 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190)) = box21995_7_gram161_run128 := by decide +kernel

private theorem box21995_7_gram161_run : box21995_7_gram160_left.bind (run row21995Orientation.signs 158 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741b690b460946074ba7385719460b2b7327532a0919781b690b460946074baa1b973857194b25360b2b73275329781b690b4609460b31074ba73857194b25360b2b73275327491b09191b0b690b390b4609460b31074ba97b87385b25360b2b7327532b09191b0b690b390b460b720b3107385b25360b2753290b1b351b051b690) = box21995_7_gram161_run128 :=
  run_from_eq row21995Orientation.signs 32 126 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741b690b460946074ba7385719460b2b7327532a0919781b690b460946074baa1b973857194b25360b2b73275329781b690b4609460b31074ba73857194b25360b2b73275327491b09191b0b690b390b4609460b31074ba97b87385b25360b2b7327532b09191b0b690b390b460b720b3107385b25360b2753290b1b351b051b690 box21995_7_gram161_run0_eq (run_from_eq row21995Orientation.signs 32 94 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741b690b460946074ba7385719460b2b7327532a0919781b690b460946074baa1b973857194b25360b2b73275329781b690b4609460b31074ba73857194b25360b2 box21995_7_gram161_run32_eq (run_from_eq row21995Orientation.signs 32 62 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741 box21995_7_gram161_run64_eq (run_from_eq row21995Orientation.signs 32 30 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0 box21995_7_gram161_run96_eq (box21995_7_gram161_run128_eq))))

def box21995_7_gram161 : Tree 12 := .close 158 0x721071ba70baa0972196b7a461a4a194a174a164a064928361726072764242b17691749170914091978194718271b7519741a6b0b4a0b69071906190b460946074baa097429661a47194a0949283b25360b2978194718271b7519741b341a6b0b4a0b69074baa0977194a094a064b25397819471b7519741b341a6b0b4a0b460946074baa09743757194a06460b2753254b197819471b7519741a6b0b690b460946074bab4a7a0977385719460b2b7327532b7917491978194719741b690b460946074ba7385719460b2b7327532a0919781b690b460946074baa1b973857194b25360b2b73275329781b690b4609460b31074ba73857194b25360b2b73275327491b09191b0b690b390b4609460b31074ba97b87385b25360b2b7327532b09191b0b690b390b460b720b3107385b25360b2753290b1b351b051b690
private theorem box21995_7_gram161_checked : box21995_7_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram160_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram161_run (by decide +kernel)

private def box21995_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram160_right.bind (run row21995Orientation.signs 8 0x3081813081b9809398b190b1b05191b0))).map Grid.toRows)
private def box21995_7_gram162_run0 : Option (Grid 12) := box21995_7_gram162_run0Rows.map Grid.ofRows
private theorem box21995_7_gram162_run0_eq : (box21995_7_gram160_right.bind (run row21995Orientation.signs 8 0x3081813081b9809398b190b1b05191b0)) = box21995_7_gram162_run0 := by decide +kernel

private theorem box21995_7_gram162_run : box21995_7_gram160_right.bind (run row21995Orientation.signs 8 0x3081813081b9809398b190b1b05191b0) = box21995_7_gram162_run0 :=
  box21995_7_gram162_run0_eq

def box21995_7_gram162 : Tree 12 := .close 8 0x3081813081b9809398b190b1b05191b0
private theorem box21995_7_gram162_checked : box21995_7_gram162.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram160_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram162_run (by decide +kernel)

def box21995_7_gram160 : Tree 12 := .split 29 0x60b2b69071203210738521303210b253705360b27532b690213032107385b253753221303210213032107385a0b27032b351b251b05121505310 1 11 (148744380106102) box21995_7_gram161 box21995_7_gram162
private theorem box21995_7_gram160_checked : box21995_7_gram160.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram159_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram160_run box21995_7_gram160_left_eq box21995_7_gram160_right_eq box21995_7_gram161_checked box21995_7_gram162_checked

private def box21995_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram159_right.bind (run row21995Orientation.signs 8 0xb253b69032102153b351b05121505310))).map Grid.toRows)
private def box21995_7_gram163_run0 : Option (Grid 12) := box21995_7_gram163_run0Rows.map Grid.ofRows
private theorem box21995_7_gram163_run0_eq : (box21995_7_gram159_right.bind (run row21995Orientation.signs 8 0xb253b69032102153b351b05121505310)) = box21995_7_gram163_run0 := by decide +kernel

private theorem box21995_7_gram163_run : box21995_7_gram159_right.bind (run row21995Orientation.signs 8 0xb253b69032102153b351b05121505310) = box21995_7_gram163_run0 :=
  box21995_7_gram163_run0_eq

private def box21995_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram163_run0 0 0 1 11 (148744380106102) false).map Grid.toRows)
private def box21995_7_gram163_left : Option (Grid 12) := box21995_7_gram163_leftRows.map Grid.ofRows
private theorem box21995_7_gram163_left_eq : splitChild? row21995Orientation.signs box21995_7_gram163_run0 0 0 1 11 (148744380106102) false = box21995_7_gram163_left := by decide +kernel

private def box21995_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram163_run0 0 0 1 11 (148744380106102) true).map Grid.toRows)
private def box21995_7_gram163_right : Option (Grid 12) := box21995_7_gram163_rightRows.map Grid.ofRows
private theorem box21995_7_gram163_right_eq : splitChild? row21995Orientation.signs box21995_7_gram163_run0 0 0 1 11 (148744380106102) true = box21995_7_gram163_right := by decide +kernel

private def box21995_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram163_left.bind (run row21995Orientation.signs 3 0x60b2b690b051))).map Grid.toRows)
private def box21995_7_gram164_run0 : Option (Grid 12) := box21995_7_gram164_run0Rows.map Grid.ofRows
private theorem box21995_7_gram164_run0_eq : (box21995_7_gram163_left.bind (run row21995Orientation.signs 3 0x60b2b690b051)) = box21995_7_gram164_run0 := by decide +kernel

private theorem box21995_7_gram164_run : box21995_7_gram163_left.bind (run row21995Orientation.signs 3 0x60b2b690b051) = box21995_7_gram164_run0 :=
  box21995_7_gram164_run0_eq

private def box21995_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram164_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box21995_7_gram164_left : Option (Grid 12) := box21995_7_gram164_leftRows.map Grid.ofRows
private theorem box21995_7_gram164_left_eq : splitChild? row21995Orientation.signs box21995_7_gram164_run0 0 0 0 5 (195988626297236) false = box21995_7_gram164_left := by decide +kernel

private def box21995_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram164_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box21995_7_gram164_right : Option (Grid 12) := box21995_7_gram164_rightRows.map Grid.ofRows
private theorem box21995_7_gram164_right_eq : splitChild? row21995Orientation.signs box21995_7_gram164_run0 0 0 0 5 (195988626297236) true = box21995_7_gram164_right := by decide +kernel

private def box21995_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram164_left.bind (run row21995Orientation.signs 32 0xa194a1747491978194719741946074ba719460b24091b690b460946074baa1b997b860b2b73291b0b690b460b72071203210738598b3b25370537032b351b05121505310))).map Grid.toRows)
private def box21995_7_gram165_run0 : Option (Grid 12) := box21995_7_gram165_run0Rows.map Grid.ofRows
private theorem box21995_7_gram165_run0_eq : (box21995_7_gram164_left.bind (run row21995Orientation.signs 32 0xa194a1747491978194719741946074ba719460b24091b690b460946074baa1b997b860b2b73291b0b690b460b72071203210738598b3b25370537032b351b05121505310)) = box21995_7_gram165_run0 := by decide +kernel

private def box21995_7_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram165_run0.bind (run row21995Orientation.signs 2 0xa194a174))).map Grid.toRows)
private def box21995_7_gram165_run32 : Option (Grid 12) := box21995_7_gram165_run32Rows.map Grid.ofRows
private theorem box21995_7_gram165_run32_eq : (box21995_7_gram165_run0.bind (run row21995Orientation.signs 2 0xa194a174)) = box21995_7_gram165_run32 := by decide +kernel

private theorem box21995_7_gram165_run : box21995_7_gram164_left.bind (run row21995Orientation.signs 34 0xa194a1747491978194719741946074ba719460b24091b690b460946074baa1b997b860b2b73291b0b690b460b72071203210738598b3b25370537032b351b05121505310) = box21995_7_gram165_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xa194a1747491978194719741946074ba719460b24091b690b460946074baa1b997b860b2b73291b0b690b460b72071203210738598b3b25370537032b351b05121505310 box21995_7_gram165_run0_eq (box21995_7_gram165_run32_eq)

def box21995_7_gram165 : Tree 12 := .close 34 0xa194a1747491978194719741946074ba719460b24091b690b460946074baa1b997b860b2b73291b0b690b460b72071203210738598b3b25370537032b351b05121505310
private theorem box21995_7_gram165_checked : box21995_7_gram165.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram164_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram165_run (by decide +kernel)

private def box21995_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram164_right.bind (run row21995Orientation.signs 32 0x978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b720738598b39083b253805360b27032b351b051b690325021505310))).map Grid.toRows)
private def box21995_7_gram166_run0 : Option (Grid 12) := box21995_7_gram166_run0Rows.map Grid.ofRows
private theorem box21995_7_gram166_run0_eq : (box21995_7_gram164_right.bind (run row21995Orientation.signs 32 0x978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b720738598b39083b253805360b27032b351b051b690325021505310)) = box21995_7_gram166_run0 := by decide +kernel

private def box21995_7_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram166_run0.bind (run row21995Orientation.signs 7 0x978197419460712074ba71947094))).map Grid.toRows)
private def box21995_7_gram166_run32 : Option (Grid 12) := box21995_7_gram166_run32Rows.map Grid.ofRows
private theorem box21995_7_gram166_run32_eq : (box21995_7_gram166_run0.bind (run row21995Orientation.signs 7 0x978197419460712074ba71947094)) = box21995_7_gram166_run32 := by decide +kernel

private theorem box21995_7_gram166_run : box21995_7_gram164_right.bind (run row21995Orientation.signs 39 0x978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b720738598b39083b253805360b27032b351b051b690325021505310) = box21995_7_gram166_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b720738598b39083b253805360b27032b351b051b690325021505310 box21995_7_gram166_run0_eq (box21995_7_gram166_run32_eq)

def box21995_7_gram166 : Tree 12 := .close 39 0x978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b720738598b39083b253805360b27032b351b051b690325021505310
private theorem box21995_7_gram166_checked : box21995_7_gram166.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram164_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram166_run (by decide +kernel)

def box21995_7_gram164 : Tree 12 := .split 3 0x60b2b690b051 0 5 (195988626297236) box21995_7_gram165 box21995_7_gram166
private theorem box21995_7_gram164_checked : box21995_7_gram164.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram163_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram164_run box21995_7_gram164_left_eq box21995_7_gram164_right_eq box21995_7_gram165_checked box21995_7_gram166_checked

private def box21995_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram163_right.bind (run row21995Orientation.signs 32 0x971071a997b891a4a194a94194a0a1909460b72070a9a094a06460b2a091409194a0b690a6909460a1b997b8a09791b595b3b25360b2b7327032a091b690b720a1b997b8b39891b59583b753b253a0b260b298b190b1b351b051))).map Grid.toRows)
private def box21995_7_gram167_run0 : Option (Grid 12) := box21995_7_gram167_run0Rows.map Grid.ofRows
private theorem box21995_7_gram167_run0_eq : (box21995_7_gram163_right.bind (run row21995Orientation.signs 32 0x971071a997b891a4a194a94194a0a1909460b72070a9a094a06460b2a091409194a0b690a6909460a1b997b8a09791b595b3b25360b2b7327032a091b690b720a1b997b8b39891b59583b753b253a0b260b298b190b1b351b051)) = box21995_7_gram167_run0 := by decide +kernel

private def box21995_7_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram167_run0.bind (run row21995Orientation.signs 13 0x971071a997b891a4a194a94194a0a1909460b72070a9a094a064))).map Grid.toRows)
private def box21995_7_gram167_run32 : Option (Grid 12) := box21995_7_gram167_run32Rows.map Grid.ofRows
private theorem box21995_7_gram167_run32_eq : (box21995_7_gram167_run0.bind (run row21995Orientation.signs 13 0x971071a997b891a4a194a94194a0a1909460b72070a9a094a064)) = box21995_7_gram167_run32 := by decide +kernel

private theorem box21995_7_gram167_run : box21995_7_gram163_right.bind (run row21995Orientation.signs 45 0x971071a997b891a4a194a94194a0a1909460b72070a9a094a06460b2a091409194a0b690a6909460a1b997b8a09791b595b3b25360b2b7327032a091b690b720a1b997b8b39891b59583b753b253a0b260b298b190b1b351b051) = box21995_7_gram167_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x971071a997b891a4a194a94194a0a1909460b72070a9a094a06460b2a091409194a0b690a6909460a1b997b8a09791b595b3b25360b2b7327032a091b690b720a1b997b8b39891b59583b753b253a0b260b298b190b1b351b051 box21995_7_gram167_run0_eq (box21995_7_gram167_run32_eq)

def box21995_7_gram167 : Tree 12 := .close 45 0x971071a997b891a4a194a94194a0a1909460b72070a9a094a06460b2a091409194a0b690a6909460a1b997b8a09791b595b3b25360b2b7327032a091b690b720a1b997b8b39891b59583b753b253a0b260b298b190b1b351b051
private theorem box21995_7_gram167_checked : box21995_7_gram167.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram163_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram167_run (by decide +kernel)

def box21995_7_gram163 : Tree 12 := .split 8 0xb253b69032102153b351b05121505310 1 11 (148744380106102) box21995_7_gram164 box21995_7_gram167
private theorem box21995_7_gram163_checked : box21995_7_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram159_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram163_run box21995_7_gram163_left_eq box21995_7_gram163_right_eq box21995_7_gram164_checked box21995_7_gram167_checked

def box21995_7_gram159 : Tree 12 := .split 1 0x98b1 0 5 (185233882200497) box21995_7_gram160 box21995_7_gram163
theorem box21995_7_gram159_checked : box21995_7_gram159.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram125_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram159_run box21995_7_gram159_left_eq box21995_7_gram159_right_eq box21995_7_gram160_checked box21995_7_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
