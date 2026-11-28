module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds

/-! # Gram checks for row 12184 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_6_gram25_run : box12184_6_gram24_left.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram24_left :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram24_left

private def box12184_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram24_left 0 0 0 7 (160910657686000) false).map Grid.toRows)
private def box12184_6_gram25_left : Option (Grid 12) := box12184_6_gram25_leftRows.map Grid.ofRows
private theorem box12184_6_gram25_left_eq : splitChild? row12184Orientation.signs box12184_6_gram24_left 0 0 0 7 (160910657686000) false = box12184_6_gram25_left := by decide +kernel

private def box12184_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram24_left 0 0 0 7 (160910657686000) true).map Grid.toRows)
private def box12184_6_gram25_right : Option (Grid 12) := box12184_6_gram25_rightRows.map Grid.ofRows
private theorem box12184_6_gram25_right_eq : splitChild? row12184Orientation.signs box12184_6_gram24_left 0 0 0 7 (160910657686000) true = box12184_6_gram25_right := by decide +kernel

private theorem box12184_6_gram26_run : box12184_6_gram25_left.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram25_left :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram25_left

private def box12184_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram25_left 0 0 0 5 (136507749586643) false).map Grid.toRows)
private def box12184_6_gram26_left : Option (Grid 12) := box12184_6_gram26_leftRows.map Grid.ofRows
private theorem box12184_6_gram26_left_eq : splitChild? row12184Orientation.signs box12184_6_gram25_left 0 0 0 5 (136507749586643) false = box12184_6_gram26_left := by decide +kernel

private def box12184_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram25_left 0 0 0 5 (136507749586643) true).map Grid.toRows)
private def box12184_6_gram26_right : Option (Grid 12) := box12184_6_gram26_rightRows.map Grid.ofRows
private theorem box12184_6_gram26_right_eq : splitChild? row12184Orientation.signs box12184_6_gram25_left 0 0 0 5 (136507749586643) true = box12184_6_gram26_right := by decide +kernel

private def box12184_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram26_left.bind (run row12184Orientation.signs 4 0x7053537070535310))).map Grid.toRows)
private def box12184_6_gram27_run0 : Option (Grid 12) := box12184_6_gram27_run0Rows.map Grid.ofRows
private theorem box12184_6_gram27_run0_eq : (box12184_6_gram26_left.bind (run row12184Orientation.signs 4 0x7053537070535310)) = box12184_6_gram27_run0 := by decide +kernel

private theorem box12184_6_gram27_run : box12184_6_gram26_left.bind (run row12184Orientation.signs 4 0x7053537070535310) = box12184_6_gram27_run0 :=
  box12184_6_gram27_run0_eq

def box12184_6_gram27 : Tree 12 := .close 4 0x7053537070535310
private theorem box12184_6_gram27_checked : box12184_6_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram27_run (by decide +kernel)

private def box12184_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram26_right.bind (run row12184Orientation.signs 3 0x5310a0525120))).map Grid.toRows)
private def box12184_6_gram28_run0 : Option (Grid 12) := box12184_6_gram28_run0Rows.map Grid.ofRows
private theorem box12184_6_gram28_run0_eq : (box12184_6_gram26_right.bind (run row12184Orientation.signs 3 0x5310a0525120)) = box12184_6_gram28_run0 := by decide +kernel

private theorem box12184_6_gram28_run : box12184_6_gram26_right.bind (run row12184Orientation.signs 3 0x5310a0525120) = box12184_6_gram28_run0 :=
  box12184_6_gram28_run0_eq

private def box12184_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram28_run0 0 0 0 7 (138179019285479) false).map Grid.toRows)
private def box12184_6_gram28_left : Option (Grid 12) := box12184_6_gram28_leftRows.map Grid.ofRows
private theorem box12184_6_gram28_left_eq : splitChild? row12184Orientation.signs box12184_6_gram28_run0 0 0 0 7 (138179019285479) false = box12184_6_gram28_left := by decide +kernel

private def box12184_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram28_run0 0 0 0 7 (138179019285479) true).map Grid.toRows)
private def box12184_6_gram28_right : Option (Grid 12) := box12184_6_gram28_rightRows.map Grid.ofRows
private theorem box12184_6_gram28_right_eq : splitChild? row12184Orientation.signs box12184_6_gram28_run0 0 0 0 7 (138179019285479) true = box12184_6_gram28_right := by decide +kernel

private def box12184_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram28_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_6_gram29_run0 : Option (Grid 12) := box12184_6_gram29_run0Rows.map Grid.ofRows
private theorem box12184_6_gram29_run0_eq : (box12184_6_gram28_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_6_gram29_run0 := by decide +kernel

private theorem box12184_6_gram29_run : box12184_6_gram28_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_6_gram29_run0 :=
  box12184_6_gram29_run0_eq

def box12184_6_gram29 : Tree 12 := .close 2 0x70535370
private theorem box12184_6_gram29_checked : box12184_6_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram29_run (by decide +kernel)

private def box12184_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram28_right.bind (run row12184Orientation.signs 15 0x735053b7b37550737053b3a232a05370a2505310b275a075517072507130))).map Grid.toRows)
private def box12184_6_gram30_run0 : Option (Grid 12) := box12184_6_gram30_run0Rows.map Grid.ofRows
private theorem box12184_6_gram30_run0_eq : (box12184_6_gram28_right.bind (run row12184Orientation.signs 15 0x735053b7b37550737053b3a232a05370a2505310b275a075517072507130)) = box12184_6_gram30_run0 := by decide +kernel

private theorem box12184_6_gram30_run : box12184_6_gram28_right.bind (run row12184Orientation.signs 15 0x735053b7b37550737053b3a232a05370a2505310b275a075517072507130) = box12184_6_gram30_run0 :=
  box12184_6_gram30_run0_eq

def box12184_6_gram30 : Tree 12 := .close 15 0x735053b7b37550737053b3a232a05370a2505310b275a075517072507130
private theorem box12184_6_gram30_checked : box12184_6_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram30_run (by decide +kernel)

def box12184_6_gram28 : Tree 12 := .split 3 0x5310a0525120 0 7 (138179019285479) box12184_6_gram29 box12184_6_gram30
private theorem box12184_6_gram28_checked : box12184_6_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram28_run box12184_6_gram28_left_eq box12184_6_gram28_right_eq box12184_6_gram29_checked box12184_6_gram30_checked

def box12184_6_gram26 : Tree 12 := .split 0 0x0 0 5 (136507749586643) box12184_6_gram27 box12184_6_gram28
private theorem box12184_6_gram26_checked : box12184_6_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram26_run box12184_6_gram26_left_eq box12184_6_gram26_right_eq box12184_6_gram27_checked box12184_6_gram28_checked

private theorem box12184_6_gram31_run : box12184_6_gram25_right.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram25_right :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram25_right

private def box12184_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram25_right 0 0 0 5 (136507749586643) false).map Grid.toRows)
private def box12184_6_gram31_left : Option (Grid 12) := box12184_6_gram31_leftRows.map Grid.ofRows
private theorem box12184_6_gram31_left_eq : splitChild? row12184Orientation.signs box12184_6_gram25_right 0 0 0 5 (136507749586643) false = box12184_6_gram31_left := by decide +kernel

private def box12184_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram25_right 0 0 0 5 (136507749586643) true).map Grid.toRows)
private def box12184_6_gram31_right : Option (Grid 12) := box12184_6_gram31_rightRows.map Grid.ofRows
private theorem box12184_6_gram31_right_eq : splitChild? row12184Orientation.signs box12184_6_gram25_right 0 0 0 5 (136507749586643) true = box12184_6_gram31_right := by decide +kernel

private def box12184_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram31_left.bind (run row12184Orientation.signs 32 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120512086b9a3b7b6a7a675b3756375b175617580a3b173b073a253a0536053b0a2a6326532603232a07130213053205120a3b7b2a5b0a5b3756375a253a053653232a021505130213063205320a253a05332a051a05320a253a05332a05320a3b7b375a253a05332a0532053b7b3a5a2533250531040a132a051a0a250a130a075))).map Grid.toRows)
private def box12184_6_gram32_run0 : Option (Grid 12) := box12184_6_gram32_run0Rows.map Grid.ofRows
private theorem box12184_6_gram32_run0_eq : (box12184_6_gram31_left.bind (run row12184Orientation.signs 32 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120512086b9a3b7b6a7a675b3756375b175617580a3b173b073a253a0536053b0a2a6326532603232a07130213053205120a3b7b2a5b0a5b3756375a253a053653232a021505130213063205320a253a05332a051a05320a253a05332a05320a3b7b375a253a05332a0532053b7b3a5a2533250531040a132a051a0a250a130a075)) = box12184_6_gram32_run0 := by decide +kernel

private def box12184_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram32_run0.bind (run row12184Orientation.signs 32 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120512086b9a3b7b6a7a675b3756375b175617580a3b173b073a253a0536053b0a2a6326532603232a07130213053205120a3b7b2a5b0a5b3756375a253a0536532))).map Grid.toRows)
private def box12184_6_gram32_run32 : Option (Grid 12) := box12184_6_gram32_run32Rows.map Grid.ofRows
private theorem box12184_6_gram32_run32_eq : (box12184_6_gram32_run0.bind (run row12184Orientation.signs 32 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120512086b9a3b7b6a7a675b3756375b175617580a3b173b073a253a0536053b0a2a6326532603232a07130213053205120a3b7b2a5b0a5b3756375a253a0536532)) = box12184_6_gram32_run32 := by decide +kernel

private def box12184_6_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram32_run32.bind (run row12184Orientation.signs 32 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120))).map Grid.toRows)
private def box12184_6_gram32_run64 : Option (Grid 12) := box12184_6_gram32_run64Rows.map Grid.ofRows
private theorem box12184_6_gram32_run64_eq : (box12184_6_gram32_run32.bind (run row12184Orientation.signs 32 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120)) = box12184_6_gram32_run64 := by decide +kernel

private def box12184_6_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram32_run64.bind (run row12184Orientation.signs 32 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a0))).map Grid.toRows)
private def box12184_6_gram32_run96 : Option (Grid 12) := box12184_6_gram32_run96Rows.map Grid.ofRows
private theorem box12184_6_gram32_run96_eq : (box12184_6_gram32_run64.bind (run row12184Orientation.signs 32 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a0)) = box12184_6_gram32_run96 := by decide +kernel

private def box12184_6_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram32_run96.bind (run row12184Orientation.signs 10 0xb196b16591a461a4a1426532a132613264b132a0))).map Grid.toRows)
private def box12184_6_gram32_run128 : Option (Grid 12) := box12184_6_gram32_run128Rows.map Grid.ofRows
private theorem box12184_6_gram32_run128_eq : (box12184_6_gram32_run96.bind (run row12184Orientation.signs 10 0xb196b16591a461a4a1426532a132613264b132a0)) = box12184_6_gram32_run128 := by decide +kernel

private theorem box12184_6_gram32_run : box12184_6_gram31_left.bind (run row12184Orientation.signs 138 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120512086b9a3b7b6a7a675b3756375b175617580a3b173b073a253a0536053b0a2a6326532603232a07130213053205120a3b7b2a5b0a5b3756375a253a053653232a021505130213063205320a253a05332a051a05320a253a05332a05320a3b7b375a253a05332a0532053b7b3a5a2533250531040a132a051a0a250a130a075) = box12184_6_gram32_run128 :=
  run_from_eq row12184Orientation.signs 32 106 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120512086b9a3b7b6a7a675b3756375b175617580a3b173b073a253a0536053b0a2a6326532603232a07130213053205120a3b7b2a5b0a5b3756375a253a053653232a021505130213063205320a253a05332a051a05320a253a05332a05320a3b7b375a253a05332a0532053b7b3a5a2533250531040a132a051a0a250a130a075 box12184_6_gram32_run0_eq (run_from_eq row12184Orientation.signs 32 74 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120512086b9a3b7b6a7a675b3756375b175617580a3b173b073a253a0536053b0a2a6326532603232a07130213053205120a3b7b2a5b0a5b3756375a253a0536532 box12184_6_gram32_run32_eq (run_from_eq row12184Orientation.signs 32 42 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120 box12184_6_gram32_run64_eq (run_from_eq row12184Orientation.signs 32 10 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a0 box12184_6_gram32_run96_eq (box12184_6_gram32_run128_eq))))

def box12184_6_gram32 : Tree 12 := .close 138 0xb196b16591a461a4a1426532a132613264b132a0b980a9802130532051206498a3b7b6a742b6849686b5b2a5a675b3756375b175b06561b485a380a3b073a253a053605390626532613264b1a8b084b042a032a071302130532086b992b8a3b7b6a7b986b2a5b675a675b3756375b1756175b06561b482a380a3b073b263a253a05370536053653264b140b186b032a053206120512086b9a3b7b6a7a675b3756375b175617580a3b173b073a253a0536053b0a2a6326532603232a07130213053205120a3b7b2a5b0a5b3756375a253a053653232a021505130213063205320a253a05332a051a05320a253a05332a05320a3b7b375a253a05332a0532053b7b3a5a2533250531040a132a051a0a250a130a075
private theorem box12184_6_gram32_checked : box12184_6_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram32_run (by decide +kernel)

private def box12184_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram31_right.bind (run row12184Orientation.signs 32 0xa6b5653286b9637565322130637565326375653232a06375a25365326375653263756532a3b753b7b3756375b3a2653232a0a2535310b2a532a051a06370a250a130b0a5a0756075a0526052))).map Grid.toRows)
private def box12184_6_gram33_run0 : Option (Grid 12) := box12184_6_gram33_run0Rows.map Grid.ofRows
private theorem box12184_6_gram33_run0_eq : (box12184_6_gram31_right.bind (run row12184Orientation.signs 32 0xa6b5653286b9637565322130637565326375653232a06375a25365326375653263756532a3b753b7b3756375b3a2653232a0a2535310b2a532a051a06370a250a130b0a5a0756075a0526052)) = box12184_6_gram33_run0 := by decide +kernel

private def box12184_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram33_run0.bind (run row12184Orientation.signs 6 0xa6b5653286b9637565322130))).map Grid.toRows)
private def box12184_6_gram33_run32 : Option (Grid 12) := box12184_6_gram33_run32Rows.map Grid.ofRows
private theorem box12184_6_gram33_run32_eq : (box12184_6_gram33_run0.bind (run row12184Orientation.signs 6 0xa6b5653286b9637565322130)) = box12184_6_gram33_run32 := by decide +kernel

private theorem box12184_6_gram33_run : box12184_6_gram31_right.bind (run row12184Orientation.signs 38 0xa6b5653286b9637565322130637565326375653232a06375a25365326375653263756532a3b753b7b3756375b3a2653232a0a2535310b2a532a051a06370a250a130b0a5a0756075a0526052) = box12184_6_gram33_run32 :=
  run_from_eq row12184Orientation.signs 32 6 0xa6b5653286b9637565322130637565326375653232a06375a25365326375653263756532a3b753b7b3756375b3a2653232a0a2535310b2a532a051a06370a250a130b0a5a0756075a0526052 box12184_6_gram33_run0_eq (box12184_6_gram33_run32_eq)

private def box12184_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram33_run32 0 0 0 7 (183642296086521) false).map Grid.toRows)
private def box12184_6_gram33_left : Option (Grid 12) := box12184_6_gram33_leftRows.map Grid.ofRows
private theorem box12184_6_gram33_left_eq : splitChild? row12184Orientation.signs box12184_6_gram33_run32 0 0 0 7 (183642296086521) false = box12184_6_gram33_left := by decide +kernel

private def box12184_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram33_run32 0 0 0 7 (183642296086521) true).map Grid.toRows)
private def box12184_6_gram33_right : Option (Grid 12) := box12184_6_gram33_rightRows.map Grid.ofRows
private theorem box12184_6_gram33_right_eq : splitChild? row12184Orientation.signs box12184_6_gram33_run32 0 0 0 7 (183642296086521) true = box12184_6_gram33_right := by decide +kernel

private def box12184_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram33_left.bind (run row12184Orientation.signs 13 0x607386b9b98686b0b6a7a6756375b07365325132637051707130))).map Grid.toRows)
private def box12184_6_gram34_run0 : Option (Grid 12) := box12184_6_gram34_run0Rows.map Grid.ofRows
private theorem box12184_6_gram34_run0_eq : (box12184_6_gram33_left.bind (run row12184Orientation.signs 13 0x607386b9b98686b0b6a7a6756375b07365325132637051707130)) = box12184_6_gram34_run0 := by decide +kernel

private theorem box12184_6_gram34_run : box12184_6_gram33_left.bind (run row12184Orientation.signs 13 0x607386b9b98686b0b6a7a6756375b07365325132637051707130) = box12184_6_gram34_run0 :=
  box12184_6_gram34_run0_eq

private def box12184_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram34_run0 0 0 0 5 (148152113736709) false).map Grid.toRows)
private def box12184_6_gram34_left : Option (Grid 12) := box12184_6_gram34_leftRows.map Grid.ofRows
private theorem box12184_6_gram34_left_eq : splitChild? row12184Orientation.signs box12184_6_gram34_run0 0 0 0 5 (148152113736709) false = box12184_6_gram34_left := by decide +kernel

private def box12184_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram34_run0 0 0 0 5 (148152113736709) true).map Grid.toRows)
private def box12184_6_gram34_right : Option (Grid 12) := box12184_6_gram34_rightRows.map Grid.ofRows
private theorem box12184_6_gram34_right_eq : splitChild? row12184Orientation.signs box12184_6_gram34_run0 0 0 0 5 (148152113736709) true = box12184_6_gram34_right := by decide +kernel

private def box12184_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram34_left.bind (run row12184Orientation.signs 32 0xa08440b1a8b084b0b4a08490b170713090b68496b986b675b075607580a3b073a053705360539062653264b140b14051a8b086b061b032a05370b13086b992b8a3b7b6a7b986b2a5b0a5a675b3756375b175a07582a380a3a253a0537053605365326370537061305130))).map Grid.toRows)
private def box12184_6_gram35_run0 : Option (Grid 12) := box12184_6_gram35_run0Rows.map Grid.ofRows
private theorem box12184_6_gram35_run0_eq : (box12184_6_gram34_left.bind (run row12184Orientation.signs 32 0xa08440b1a8b084b0b4a08490b170713090b68496b986b675b075607580a3b073a053705360539062653264b140b14051a8b086b061b032a05370b13086b992b8a3b7b6a7b986b2a5b0a5a675b3756375b175a07582a380a3a253a0537053605365326370537061305130)) = box12184_6_gram35_run0 := by decide +kernel

private def box12184_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram35_run0.bind (run row12184Orientation.signs 21 0xa08440b1a8b084b0b4a08490b170713090b68496b986b675b075607580a3b073a0537053605390626532))).map Grid.toRows)
private def box12184_6_gram35_run32 : Option (Grid 12) := box12184_6_gram35_run32Rows.map Grid.ofRows
private theorem box12184_6_gram35_run32_eq : (box12184_6_gram35_run0.bind (run row12184Orientation.signs 21 0xa08440b1a8b084b0b4a08490b170713090b68496b986b675b075607580a3b073a0537053605390626532)) = box12184_6_gram35_run32 := by decide +kernel

private theorem box12184_6_gram35_run : box12184_6_gram34_left.bind (run row12184Orientation.signs 53 0xa08440b1a8b084b0b4a08490b170713090b68496b986b675b075607580a3b073a053705360539062653264b140b14051a8b086b061b032a05370b13086b992b8a3b7b6a7b986b2a5b0a5a675b3756375b175a07582a380a3a253a0537053605365326370537061305130) = box12184_6_gram35_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0xa08440b1a8b084b0b4a08490b170713090b68496b986b675b075607580a3b073a053705360539062653264b140b14051a8b086b061b032a05370b13086b992b8a3b7b6a7b986b2a5b0a5a675b3756375b175a07582a380a3a253a0537053605365326370537061305130 box12184_6_gram35_run0_eq (box12184_6_gram35_run32_eq)

def box12184_6_gram35 : Tree 12 := .close 53 0xa08440b1a8b084b0b4a08490b170713090b68496b986b675b075607580a3b073a053705360539062653264b140b14051a8b086b061b032a05370b13086b992b8a3b7b6a7b986b2a5b0a5a675b3756375b175a07582a380a3a253a0537053605365326370537061305130
private theorem box12184_6_gram35_checked : box12184_6_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram35_run (by decide +kernel)

private def box12184_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram34_right.bind (run row12184Orientation.signs 32 0xa194a16464b0a98061306498b6a791b690b68496b986a675637561b4b1a29062653240b19041a8b086b064b084a053a0b2a032a0b130a1306130213086b992b8a3b7b6a7b986b2a5a675b375637591a482a380a3b073a253653240a1a8b086b053a032a06370a250a13086b9a3b7b6a7b986b0a5a675b375b1756175a0756075a052605265326370215051305310))).map Grid.toRows)
private def box12184_6_gram36_run0 : Option (Grid 12) := box12184_6_gram36_run0Rows.map Grid.ofRows
private theorem box12184_6_gram36_run0_eq : (box12184_6_gram34_right.bind (run row12184Orientation.signs 32 0xa194a16464b0a98061306498b6a791b690b68496b986a675637561b4b1a29062653240b19041a8b086b064b084a053a0b2a032a0b130a1306130213086b992b8a3b7b6a7b986b2a5a675b375637591a482a380a3b073a253653240a1a8b086b053a032a06370a250a13086b9a3b7b6a7b986b0a5a675b375b1756175a0756075a052605265326370215051305310)) = box12184_6_gram36_run0 := by decide +kernel

private def box12184_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram36_run0.bind (run row12184Orientation.signs 32 0xa194a16464b0a98061306498b6a791b690b68496b986a675637561b4b1a29062653240b19041a8b086b064b084a053a0b2a032a0b130a1306130213086b992b8a3b7b6a7b986b2a5a675b3756375))).map Grid.toRows)
private def box12184_6_gram36_run32 : Option (Grid 12) := box12184_6_gram36_run32Rows.map Grid.ofRows
private theorem box12184_6_gram36_run32_eq : (box12184_6_gram36_run0.bind (run row12184Orientation.signs 32 0xa194a16464b0a98061306498b6a791b690b68496b986a675637561b4b1a29062653240b19041a8b086b064b084a053a0b2a032a0b130a1306130213086b992b8a3b7b6a7b986b2a5a675b3756375)) = box12184_6_gram36_run32 := by decide +kernel

private def box12184_6_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram36_run32.bind (run row12184Orientation.signs 7 0xa194a16464b0a98061306498b6a7))).map Grid.toRows)
private def box12184_6_gram36_run64 : Option (Grid 12) := box12184_6_gram36_run64Rows.map Grid.ofRows
private theorem box12184_6_gram36_run64_eq : (box12184_6_gram36_run32.bind (run row12184Orientation.signs 7 0xa194a16464b0a98061306498b6a7)) = box12184_6_gram36_run64 := by decide +kernel

private theorem box12184_6_gram36_run : box12184_6_gram34_right.bind (run row12184Orientation.signs 71 0xa194a16464b0a98061306498b6a791b690b68496b986a675637561b4b1a29062653240b19041a8b086b064b084a053a0b2a032a0b130a1306130213086b992b8a3b7b6a7b986b2a5a675b375637591a482a380a3b073a253653240a1a8b086b053a032a06370a250a13086b9a3b7b6a7b986b0a5a675b375b1756175a0756075a052605265326370215051305310) = box12184_6_gram36_run64 :=
  run_from_eq row12184Orientation.signs 32 39 0xa194a16464b0a98061306498b6a791b690b68496b986a675637561b4b1a29062653240b19041a8b086b064b084a053a0b2a032a0b130a1306130213086b992b8a3b7b6a7b986b2a5a675b375637591a482a380a3b073a253653240a1a8b086b053a032a06370a250a13086b9a3b7b6a7b986b0a5a675b375b1756175a0756075a052605265326370215051305310 box12184_6_gram36_run0_eq (run_from_eq row12184Orientation.signs 32 7 0xa194a16464b0a98061306498b6a791b690b68496b986a675637561b4b1a29062653240b19041a8b086b064b084a053a0b2a032a0b130a1306130213086b992b8a3b7b6a7b986b2a5a675b3756375 box12184_6_gram36_run32_eq (box12184_6_gram36_run64_eq))

def box12184_6_gram36 : Tree 12 := .close 71 0xa194a16464b0a98061306498b6a791b690b68496b986a675637561b4b1a29062653240b19041a8b086b064b084a053a0b2a032a0b130a1306130213086b992b8a3b7b6a7b986b2a5a675b375637591a482a380a3b073a253653240a1a8b086b053a032a06370a250a13086b9a3b7b6a7b986b0a5a675b375b1756175a0756075a052605265326370215051305310
private theorem box12184_6_gram36_checked : box12184_6_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram36_run (by decide +kernel)

def box12184_6_gram34 : Tree 12 := .split 13 0x607386b9b98686b0b6a7a6756375b07365325132637051707130 0 5 (148152113736709) box12184_6_gram35 box12184_6_gram36
private theorem box12184_6_gram34_checked : box12184_6_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram34_run box12184_6_gram34_left_eq box12184_6_gram34_right_eq box12184_6_gram35_checked box12184_6_gram36_checked

private def box12184_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram33_right.bind (run row12184Orientation.signs 32 0x109881b791b690b6b196819687b561b491a490a487b380a3b173b073b3a2b0a2b1324031a8b086b064b085a043a032a0b980a98061304310a3b7b6a785b6b2a5a675b375637580a3a253b1a2b0a253629062653240a1a8b032a0a13086b992b8a3b7b6a7b986b2a5a675b375637582a380a3b263a2535362653286b053a032a06370b6a7b0a5a6756375b075a075607580a3653263707130))).map Grid.toRows)
private def box12184_6_gram37_run0 : Option (Grid 12) := box12184_6_gram37_run0Rows.map Grid.ofRows
private theorem box12184_6_gram37_run0_eq : (box12184_6_gram33_right.bind (run row12184Orientation.signs 32 0x109881b791b690b6b196819687b561b491a490a487b380a3b173b073b3a2b0a2b1324031a8b086b064b085a043a032a0b980a98061304310a3b7b6a785b6b2a5a675b375637580a3a253b1a2b0a253629062653240a1a8b032a0a13086b992b8a3b7b6a7b986b2a5a675b375637582a380a3b263a2535362653286b053a032a06370b6a7b0a5a6756375b075a075607580a3653263707130)) = box12184_6_gram37_run0 := by decide +kernel

private def box12184_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram37_run0.bind (run row12184Orientation.signs 32 0x109881b791b690b6b196819687b561b491a490a487b380a3b173b073b3a2b0a2b1324031a8b086b064b085a043a032a0b980a98061304310a3b7b6a785b6b2a5a675b375637580a3a253b1a2b0a253629062653240a1a8b0))).map Grid.toRows)
private def box12184_6_gram37_run32 : Option (Grid 12) := box12184_6_gram37_run32Rows.map Grid.ofRows
private theorem box12184_6_gram37_run32_eq : (box12184_6_gram37_run0.bind (run row12184Orientation.signs 32 0x109881b791b690b6b196819687b561b491a490a487b380a3b173b073b3a2b0a2b1324031a8b086b064b085a043a032a0b980a98061304310a3b7b6a785b6b2a5a675b375637580a3a253b1a2b0a253629062653240a1a8b0)) = box12184_6_gram37_run32 := by decide +kernel

private def box12184_6_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram37_run32.bind (run row12184Orientation.signs 12 0x109881b791b690b6b196819687b561b491a490a487b380a3))).map Grid.toRows)
private def box12184_6_gram37_run64 : Option (Grid 12) := box12184_6_gram37_run64Rows.map Grid.ofRows
private theorem box12184_6_gram37_run64_eq : (box12184_6_gram37_run32.bind (run row12184Orientation.signs 12 0x109881b791b690b6b196819687b561b491a490a487b380a3)) = box12184_6_gram37_run64 := by decide +kernel

private theorem box12184_6_gram37_run : box12184_6_gram33_right.bind (run row12184Orientation.signs 76 0x109881b791b690b6b196819687b561b491a490a487b380a3b173b073b3a2b0a2b1324031a8b086b064b085a043a032a0b980a98061304310a3b7b6a785b6b2a5a675b375637580a3a253b1a2b0a253629062653240a1a8b032a0a13086b992b8a3b7b6a7b986b2a5a675b375637582a380a3b263a2535362653286b053a032a06370b6a7b0a5a6756375b075a075607580a3653263707130) = box12184_6_gram37_run64 :=
  run_from_eq row12184Orientation.signs 32 44 0x109881b791b690b6b196819687b561b491a490a487b380a3b173b073b3a2b0a2b1324031a8b086b064b085a043a032a0b980a98061304310a3b7b6a785b6b2a5a675b375637580a3a253b1a2b0a253629062653240a1a8b032a0a13086b992b8a3b7b6a7b986b2a5a675b375637582a380a3b263a2535362653286b053a032a06370b6a7b0a5a6756375b075a075607580a3653263707130 box12184_6_gram37_run0_eq (run_from_eq row12184Orientation.signs 32 12 0x109881b791b690b6b196819687b561b491a490a487b380a3b173b073b3a2b0a2b1324031a8b086b064b085a043a032a0b980a98061304310a3b7b6a785b6b2a5a675b375637580a3a253b1a2b0a253629062653240a1a8b0 box12184_6_gram37_run32_eq (box12184_6_gram37_run64_eq))

def box12184_6_gram37 : Tree 12 := .close 76 0x109881b791b690b6b196819687b561b491a490a487b380a3b173b073b3a2b0a2b1324031a8b086b064b085a043a032a0b980a98061304310a3b7b6a785b6b2a5a675b375637580a3a253b1a2b0a253629062653240a1a8b032a0a13086b992b8a3b7b6a7b986b2a5a675b375637582a380a3b263a2535362653286b053a032a06370b6a7b0a5a6756375b075a075607580a3653263707130
private theorem box12184_6_gram37_checked : box12184_6_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram37_run (by decide +kernel)

def box12184_6_gram33 : Tree 12 := .split 38 0xa6b5653286b9637565322130637565326375653232a06375a25365326375653263756532a3b753b7b3756375b3a2653232a0a2535310b2a532a051a06370a250a130b0a5a0756075a0526052 0 7 (183642296086521) box12184_6_gram34 box12184_6_gram37
private theorem box12184_6_gram33_checked : box12184_6_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram33_run box12184_6_gram33_left_eq box12184_6_gram33_right_eq box12184_6_gram34_checked box12184_6_gram37_checked

def box12184_6_gram31 : Tree 12 := .split 0 0x0 0 5 (136507749586643) box12184_6_gram32 box12184_6_gram33
private theorem box12184_6_gram31_checked : box12184_6_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram31_run box12184_6_gram31_left_eq box12184_6_gram31_right_eq box12184_6_gram32_checked box12184_6_gram33_checked

def box12184_6_gram25 : Tree 12 := .split 0 0x0 0 7 (160910657686000) box12184_6_gram26 box12184_6_gram31
theorem box12184_6_gram25_checked : box12184_6_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram25_run box12184_6_gram25_left_eq box12184_6_gram25_right_eq box12184_6_gram26_checked box12184_6_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
