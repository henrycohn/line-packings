module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box04.Bounds

/-! # Gram checks for row 11987 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_4_gram1_run : box11987_4_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_4_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_4_gram0_left

private def box11987_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram0_left 0 0 0 7 (114066519206825) false).map Grid.toRows)
private def box11987_4_gram1_left : Option (Grid 12) := box11987_4_gram1_leftRows.map Grid.ofRows
private theorem box11987_4_gram1_left_eq : splitChild? row11987Orientation.signs box11987_4_gram0_left 0 0 0 7 (114066519206825) false = box11987_4_gram1_left := by decide +kernel

private def box11987_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram0_left 0 0 0 7 (114066519206825) true).map Grid.toRows)
private def box11987_4_gram1_right : Option (Grid 12) := box11987_4_gram1_rightRows.map Grid.ofRows
private theorem box11987_4_gram1_right_eq : splitChild? row11987Orientation.signs box11987_4_gram0_left 0 0 0 7 (114066519206825) true = box11987_4_gram1_right := by decide +kernel

private def box11987_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram1_left.bind (run row11987Orientation.signs 7 0x548084704210a183407181702170))).map Grid.toRows)
private def box11987_4_gram2_run0 : Option (Grid 12) := box11987_4_gram2_run0Rows.map Grid.ofRows
private theorem box11987_4_gram2_run0_eq : (box11987_4_gram1_left.bind (run row11987Orientation.signs 7 0x548084704210a183407181702170)) = box11987_4_gram2_run0 := by decide +kernel

private theorem box11987_4_gram2_run : box11987_4_gram1_left.bind (run row11987Orientation.signs 7 0x548084704210a183407181702170) = box11987_4_gram2_run0 :=
  box11987_4_gram2_run0_eq

private def box11987_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram2_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box11987_4_gram2_left : Option (Grid 12) := box11987_4_gram2_leftRows.map Grid.ofRows
private theorem box11987_4_gram2_left_eq : splitChild? row11987Orientation.signs box11987_4_gram2_run0 0 0 0 5 (64837470614226) false = box11987_4_gram2_left := by decide +kernel

private def box11987_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram2_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box11987_4_gram2_right : Option (Grid 12) := box11987_4_gram2_rightRows.map Grid.ofRows
private theorem box11987_4_gram2_right_eq : splitChild? row11987Orientation.signs box11987_4_gram2_run0 0 0 0 5 (64837470614226) true = box11987_4_gram2_right := by decide +kernel

private def box11987_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram2_left.bind (run row11987Orientation.signs 17 0x2074407370437042427174502150431054ba40b5b4a542a5b47551a454805470b450))).map Grid.toRows)
private def box11987_4_gram3_run0 : Option (Grid 12) := box11987_4_gram3_run0Rows.map Grid.ofRows
private theorem box11987_4_gram3_run0_eq : (box11987_4_gram2_left.bind (run row11987Orientation.signs 17 0x2074407370437042427174502150431054ba40b5b4a542a5b47551a454805470b450)) = box11987_4_gram3_run0 := by decide +kernel

private theorem box11987_4_gram3_run : box11987_4_gram2_left.bind (run row11987Orientation.signs 17 0x2074407370437042427174502150431054ba40b5b4a542a5b47551a454805470b450) = box11987_4_gram3_run0 :=
  box11987_4_gram3_run0_eq

def box11987_4_gram3 : Tree 12 := .close 17 0x2074407370437042427174502150431054ba40b5b4a542a5b47551a454805470b450
private theorem box11987_4_gram3_checked : box11987_4_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram3_run (by decide +kernel)

private theorem box11987_4_gram4_run : box11987_4_gram2_right.bind (run row11987Orientation.signs 0 0x0) = box11987_4_gram2_right :=
  run_from_zero row11987Orientation.signs 0 box11987_4_gram2_right

private def box11987_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram2_right 0 0 0 7 (68282247473649) false).map Grid.toRows)
private def box11987_4_gram4_left : Option (Grid 12) := box11987_4_gram4_leftRows.map Grid.ofRows
private theorem box11987_4_gram4_left_eq : splitChild? row11987Orientation.signs box11987_4_gram2_right 0 0 0 7 (68282247473649) false = box11987_4_gram4_left := by decide +kernel

private def box11987_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram2_right 0 0 0 7 (68282247473649) true).map Grid.toRows)
private def box11987_4_gram4_right : Option (Grid 12) := box11987_4_gram4_rightRows.map Grid.ofRows
private theorem box11987_4_gram4_right_eq : splitChild? row11987Orientation.signs box11987_4_gram2_right 0 0 0 7 (68282247473649) true = box11987_4_gram4_right := by decide +kernel

private def box11987_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram4_left.bind (run row11987Orientation.signs 6 0x825442718470547021708730))).map Grid.toRows)
private def box11987_4_gram5_run0 : Option (Grid 12) := box11987_4_gram5_run0Rows.map Grid.ofRows
private theorem box11987_4_gram5_run0_eq : (box11987_4_gram4_left.bind (run row11987Orientation.signs 6 0x825442718470547021708730)) = box11987_4_gram5_run0 := by decide +kernel

private theorem box11987_4_gram5_run : box11987_4_gram4_left.bind (run row11987Orientation.signs 6 0x825442718470547021708730) = box11987_4_gram5_run0 :=
  box11987_4_gram5_run0_eq

def box11987_4_gram5 : Tree 12 := .close 6 0x825442718470547021708730
private theorem box11987_4_gram5_checked : box11987_4_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram5_run (by decide +kernel)

private def box11987_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram4_right.bind (run row11987Orientation.signs 1 0x4071))).map Grid.toRows)
private def box11987_4_gram6_run0 : Option (Grid 12) := box11987_4_gram6_run0Rows.map Grid.ofRows
private theorem box11987_4_gram6_run0_eq : (box11987_4_gram4_right.bind (run row11987Orientation.signs 1 0x4071)) = box11987_4_gram6_run0 := by decide +kernel

private theorem box11987_4_gram6_run : box11987_4_gram4_right.bind (run row11987Orientation.signs 1 0x4071) = box11987_4_gram6_run0 :=
  box11987_4_gram6_run0_eq

private def box11987_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram6_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box11987_4_gram6_left : Option (Grid 12) := box11987_4_gram6_leftRows.map Grid.ofRows
private theorem box11987_4_gram6_left_eq : splitChild? row11987Orientation.signs box11987_4_gram6_run0 0 0 0 5 (88303735957384) false = box11987_4_gram6_left := by decide +kernel

private def box11987_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram6_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box11987_4_gram6_right : Option (Grid 12) := box11987_4_gram6_rightRows.map Grid.ofRows
private theorem box11987_4_gram6_right_eq : splitChild? row11987Orientation.signs box11987_4_gram6_run0 0 0 0 5 (88303735957384) true = box11987_4_gram6_right := by decide +kernel

private def box11987_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram6_left.bind (run row11987Orientation.signs 1 0x5480))).map Grid.toRows)
private def box11987_4_gram7_run0 : Option (Grid 12) := box11987_4_gram7_run0Rows.map Grid.ofRows
private theorem box11987_4_gram7_run0_eq : (box11987_4_gram6_left.bind (run row11987Orientation.signs 1 0x5480)) = box11987_4_gram7_run0 := by decide +kernel

private theorem box11987_4_gram7_run : box11987_4_gram6_left.bind (run row11987Orientation.signs 1 0x5480) = box11987_4_gram7_run0 :=
  box11987_4_gram7_run0_eq

private def box11987_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram7_run0 0 0 0 7 (91174383340237) false).map Grid.toRows)
private def box11987_4_gram7_left : Option (Grid 12) := box11987_4_gram7_leftRows.map Grid.ofRows
private theorem box11987_4_gram7_left_eq : splitChild? row11987Orientation.signs box11987_4_gram7_run0 0 0 0 7 (91174383340237) false = box11987_4_gram7_left := by decide +kernel

private def box11987_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram7_run0 0 0 0 7 (91174383340237) true).map Grid.toRows)
private def box11987_4_gram7_right : Option (Grid 12) := box11987_4_gram7_rightRows.map Grid.ofRows
private theorem box11987_4_gram7_right_eq : splitChild? row11987Orientation.signs box11987_4_gram7_run0 0 0 0 7 (91174383340237) true = box11987_4_gram7_right := by decide +kernel

private def box11987_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram7_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_4_gram8_run0 : Option (Grid 12) := box11987_4_gram8_run0Rows.map Grid.ofRows
private theorem box11987_4_gram8_run0_eq : (box11987_4_gram7_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_4_gram8_run0 := by decide +kernel

private theorem box11987_4_gram8_run : box11987_4_gram7_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_4_gram8_run0 :=
  box11987_4_gram8_run0_eq

def box11987_4_gram8 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_4_gram8_checked : box11987_4_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram8_run (by decide +kernel)

private def box11987_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram7_right.bind (run row11987Orientation.signs 32 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340743021304310321054bab4a7b2a7b27653745174a25340314370743021304310321054bab4a740314370743021304310321040314370b45021502130431054a753745174403143707430431054a7403154a0437074304310b05482a340314370a2504310403143705340431054baa0b7a074b0546072407132705170b4507130))).map Grid.toRows)
private def box11987_4_gram9_run0 : Option (Grid 12) := box11987_4_gram9_run0Rows.map Grid.ofRows
private theorem box11987_4_gram9_run0_eq : (box11987_4_gram7_right.bind (run row11987Orientation.signs 32 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340743021304310321054bab4a7b2a7b27653745174a25340314370743021304310321054bab4a740314370743021304310321040314370b45021502130431054a753745174403143707430431054a7403154a0437074304310b05482a340314370a2504310403143705340431054baa0b7a074b0546072407132705170b4507130)) = box11987_4_gram9_run0 := by decide +kernel

private def box11987_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram9_run0.bind (run row11987Orientation.signs 32 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340743021304310321054bab4a7b2a7b27653745174a25340314370743021304310321054bab4a740314370743021304310321040314370b45021502130431054a7))).map Grid.toRows)
private def box11987_4_gram9_run32 : Option (Grid 12) := box11987_4_gram9_run32Rows.map Grid.ofRows
private theorem box11987_4_gram9_run32_eq : (box11987_4_gram9_run0.bind (run row11987Orientation.signs 32 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340743021304310321054bab4a7b2a7b27653745174a25340314370743021304310321054bab4a740314370743021304310321040314370b45021502130431054a7)) = box11987_4_gram9_run32 := by decide +kernel

private def box11987_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram9_run32.bind (run row11987Orientation.signs 25 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340))).map Grid.toRows)
private def box11987_4_gram9_run64 : Option (Grid 12) := box11987_4_gram9_run64Rows.map Grid.ofRows
private theorem box11987_4_gram9_run64_eq : (box11987_4_gram9_run32.bind (run row11987Orientation.signs 25 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340)) = box11987_4_gram9_run64 := by decide +kernel

private theorem box11987_4_gram9_run : box11987_4_gram7_right.bind (run row11987Orientation.signs 89 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340743021304310321054bab4a7b2a7b27653745174a25340314370743021304310321054bab4a740314370743021304310321040314370b45021502130431054a753745174403143707430431054a7403154a0437074304310b05482a340314370a2504310403143705340431054baa0b7a074b0546072407132705170b4507130) = box11987_4_gram9_run64 :=
  run_from_eq row11987Orientation.signs 32 57 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340743021304310321054bab4a7b2a7b27653745174a25340314370743021304310321054bab4a740314370743021304310321040314370b45021502130431054a753745174403143707430431054a7403154a0437074304310b05482a340314370a2504310403143705340431054baa0b7a074b0546072407132705170b4507130 box11987_4_gram9_run0_eq (run_from_eq row11987Orientation.signs 32 25 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340743021304310321054bab4a7b2a7b27653745174a25340314370743021304310321054bab4a740314370743021304310321040314370b45021502130431054a7 box11987_4_gram9_run32_eq (box11987_4_gram9_run64_eq))

private def box11987_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram9_run64 0 0 0 5 (76570603285805) false).map Grid.toRows)
private def box11987_4_gram9_left : Option (Grid 12) := box11987_4_gram9_leftRows.map Grid.ofRows
private theorem box11987_4_gram9_left_eq : splitChild? row11987Orientation.signs box11987_4_gram9_run64 0 0 0 5 (76570603285805) false = box11987_4_gram9_left := by decide +kernel

private def box11987_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram9_run64 0 0 0 5 (76570603285805) true).map Grid.toRows)
private def box11987_4_gram9_right : Option (Grid 12) := box11987_4_gram9_rightRows.map Grid.ofRows
private theorem box11987_4_gram9_right_eq : splitChild? row11987Orientation.signs box11987_4_gram9_run64 0 0 0 5 (76570603285805) true = box11987_4_gram9_right := by decide +kernel

private def box11987_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram9_left.bind (run row11987Orientation.signs 1 0x5470))).map Grid.toRows)
private def box11987_4_gram10_run0 : Option (Grid 12) := box11987_4_gram10_run0Rows.map Grid.ofRows
private theorem box11987_4_gram10_run0_eq : (box11987_4_gram9_left.bind (run row11987Orientation.signs 1 0x5470)) = box11987_4_gram10_run0 := by decide +kernel

private theorem box11987_4_gram10_run : box11987_4_gram9_left.bind (run row11987Orientation.signs 1 0x5470) = box11987_4_gram10_run0 :=
  box11987_4_gram10_run0_eq

def box11987_4_gram10 : Tree 12 := .close 1 0x5470
private theorem box11987_4_gram10_checked : box11987_4_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram10_run (by decide +kernel)

private def box11987_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram9_right.bind (run row11987Orientation.signs 32 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074b154b05470548073924376b2617290629041403184a054a04370b4508450b25064203210b27687b5a0b5b0a5a075938491846074b0548073924376b2b1324271403184a04370b8502130642051204310321054bab4a7b27687b5a0b5b2857285a0859384b05476b24271403184a04370b8508450825042508150215074302130))).map Grid.toRows)
private def box11987_4_gram11_run0 : Option (Grid 12) := box11987_4_gram11_run0Rows.map Grid.ofRows
private theorem box11987_4_gram11_run0_eq : (box11987_4_gram9_right.bind (run row11987Orientation.signs 32 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074b154b05470548073924376b2617290629041403184a054a04370b4508450b25064203210b27687b5a0b5b0a5a075938491846074b0548073924376b2b1324271403184a04370b8502130642051204310321054bab4a7b27687b5a0b5b2857285a0859384b05476b24271403184a04370b8508450825042508150215074302130)) = box11987_4_gram11_run0 := by decide +kernel

private def box11987_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram11_run0.bind (run row11987Orientation.signs 32 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074b154b05470548073924376b2617290629041403184a054a04370b4508450b25064203210b27687b5a0b5b0a5a075938491846074b0548073924376b2b1324271))).map Grid.toRows)
private def box11987_4_gram11_run32 : Option (Grid 12) := box11987_4_gram11_run32Rows.map Grid.ofRows
private theorem box11987_4_gram11_run32_eq : (box11987_4_gram11_run0.bind (run row11987Orientation.signs 32 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074b154b05470548073924376b2617290629041403184a054a04370b4508450b25064203210b27687b5a0b5b0a5a075938491846074b0548073924376b2b1324271)) = box11987_4_gram11_run32 := by decide +kernel

private def box11987_4_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram11_run32.bind (run row11987Orientation.signs 29 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074))).map Grid.toRows)
private def box11987_4_gram11_run64 : Option (Grid 12) := box11987_4_gram11_run64Rows.map Grid.ofRows
private theorem box11987_4_gram11_run64_eq : (box11987_4_gram11_run32.bind (run row11987Orientation.signs 29 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074)) = box11987_4_gram11_run64 := by decide +kernel

private theorem box11987_4_gram11_run : box11987_4_gram9_right.bind (run row11987Orientation.signs 93 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074b154b05470548073924376b2617290629041403184a054a04370b4508450b25064203210b27687b5a0b5b0a5a075938491846074b0548073924376b2b1324271403184a04370b8502130642051204310321054bab4a7b27687b5a0b5b2857285a0859384b05476b24271403184a04370b8508450825042508150215074302130) = box11987_4_gram11_run64 :=
  run_from_eq row11987Orientation.signs 32 61 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074b154b05470548073924376b2617290629041403184a054a04370b4508450b25064203210b27687b5a0b5b0a5a075938491846074b0548073924376b2b1324271403184a04370b8502130642051204310321054bab4a7b27687b5a0b5b2857285a0859384b05476b24271403184a04370b8508450825042508150215074302130 box11987_4_gram11_run0_eq (run_from_eq row11987Orientation.signs 32 29 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074b154b05470548073924376b2617290629041403184a054a04370b4508450b25064203210b27687b5a0b5b0a5a075938491846074b0548073924376b2b1324271 box11987_4_gram11_run32_eq (box11987_4_gram11_run64_eq))

def box11987_4_gram11 : Tree 12 := .close 93 0xb09690b5b985609490848073875360b26472b962906276b1403184a095804370b170b850b2509540534071306120b276a0b5b075908453746074b154b05470548073924376b2617290629041403184a054a04370b4508450b25064203210b27687b5a0b5b0a5a075938491846074b0548073924376b2b1324271403184a04370b8502130642051204310321054bab4a7b27687b5a0b5b2857285a0859384b05476b24271403184a04370b8508450825042508150215074302130
private theorem box11987_4_gram11_checked : box11987_4_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram11_run (by decide +kernel)

def box11987_4_gram9 : Tree 12 := .split 89 0xb2a7b276a0b55174b05480738753a253a04376b24310321054baa3b7b4a7b2a7b276b3755374a25376b24031437021505340743021304310321054bab4a7b2a7b27653745174a25340314370743021304310321054bab4a740314370743021304310321040314370b45021502130431054a753745174403143707430431054a7403154a0437074304310b05482a340314370a2504310403143705340431054baa0b7a074b0546072407132705170b4507130 0 5 (76570603285805) box11987_4_gram10 box11987_4_gram11
private theorem box11987_4_gram9_checked : box11987_4_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram9_run box11987_4_gram9_left_eq box11987_4_gram9_right_eq box11987_4_gram10_checked box11987_4_gram11_checked

def box11987_4_gram7 : Tree 12 := .split 1 0x5480 0 7 (91174383340237) box11987_4_gram8 box11987_4_gram9
private theorem box11987_4_gram7_checked : box11987_4_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram7_run box11987_4_gram7_left_eq box11987_4_gram7_right_eq box11987_4_gram8_checked box11987_4_gram9_checked

private def box11987_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram6_right.bind (run row11987Orientation.signs 2 0xb085a085))).map Grid.toRows)
private def box11987_4_gram12_run0 : Option (Grid 12) := box11987_4_gram12_run0Rows.map Grid.ofRows
private theorem box11987_4_gram12_run0_eq : (box11987_4_gram6_right.bind (run row11987Orientation.signs 2 0xb085a085)) = box11987_4_gram12_run0 := by decide +kernel

private theorem box11987_4_gram12_run : box11987_4_gram6_right.bind (run row11987Orientation.signs 2 0xb085a085) = box11987_4_gram12_run0 :=
  box11987_4_gram12_run0_eq

private def box11987_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram12_run0 0 0 0 7 (91174383340237) false).map Grid.toRows)
private def box11987_4_gram12_left : Option (Grid 12) := box11987_4_gram12_leftRows.map Grid.ofRows
private theorem box11987_4_gram12_left_eq : splitChild? row11987Orientation.signs box11987_4_gram12_run0 0 0 0 7 (91174383340237) false = box11987_4_gram12_left := by decide +kernel

private def box11987_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram12_run0 0 0 0 7 (91174383340237) true).map Grid.toRows)
private def box11987_4_gram12_right : Option (Grid 12) := box11987_4_gram12_rightRows.map Grid.ofRows
private theorem box11987_4_gram12_right_eq : splitChild? row11987Orientation.signs box11987_4_gram12_run0 0 0 0 7 (91174383340237) true = box11987_4_gram12_right := by decide +kernel

private def box11987_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram12_left.bind (run row11987Orientation.signs 8 0x82545480847087404271407121707130))).map Grid.toRows)
private def box11987_4_gram13_run0 : Option (Grid 12) := box11987_4_gram13_run0Rows.map Grid.ofRows
private theorem box11987_4_gram13_run0_eq : (box11987_4_gram12_left.bind (run row11987Orientation.signs 8 0x82545480847087404271407121707130)) = box11987_4_gram13_run0 := by decide +kernel

private theorem box11987_4_gram13_run : box11987_4_gram12_left.bind (run row11987Orientation.signs 8 0x82545480847087404271407121707130) = box11987_4_gram13_run0 :=
  box11987_4_gram13_run0_eq

private def box11987_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram13_run0 0 0 0 5 (100036868628963) false).map Grid.toRows)
private def box11987_4_gram13_left : Option (Grid 12) := box11987_4_gram13_leftRows.map Grid.ofRows
private theorem box11987_4_gram13_left_eq : splitChild? row11987Orientation.signs box11987_4_gram13_run0 0 0 0 5 (100036868628963) false = box11987_4_gram13_left := by decide +kernel

private def box11987_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram13_run0 0 0 0 5 (100036868628963) true).map Grid.toRows)
private def box11987_4_gram13_right : Option (Grid 12) := box11987_4_gram13_rightRows.map Grid.ofRows
private theorem box11987_4_gram13_right_eq : splitChild? row11987Orientation.signs box11987_4_gram13_run0 0 0 0 5 (100036868628963) true = box11987_4_gram13_right := by decide +kernel

private def box11987_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram13_left.bind (run row11987Orientation.signs 2 0x54707450))).map Grid.toRows)
private def box11987_4_gram14_run0 : Option (Grid 12) := box11987_4_gram14_run0Rows.map Grid.ofRows
private theorem box11987_4_gram14_run0_eq : (box11987_4_gram13_left.bind (run row11987Orientation.signs 2 0x54707450)) = box11987_4_gram14_run0 := by decide +kernel

private theorem box11987_4_gram14_run : box11987_4_gram13_left.bind (run row11987Orientation.signs 2 0x54707450) = box11987_4_gram14_run0 :=
  box11987_4_gram14_run0_eq

def box11987_4_gram14 : Tree 12 := .close 2 0x54707450
private theorem box11987_4_gram14_checked : box11987_4_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram14_run (by decide +kernel)

private def box11987_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram13_right.bind (run row11987Orientation.signs 32 0x504242714071547021707450713074205420429892b6b98592857285407195808470b85084508250b2a772859084b0547054807354a0b4508450a250825087b5a0b5b0a5a07590a4b05454a0b850b450a0b5b085a085b0545480))).map Grid.toRows)
private def box11987_4_gram15_run0 : Option (Grid 12) := box11987_4_gram15_run0Rows.map Grid.ofRows
private theorem box11987_4_gram15_run0_eq : (box11987_4_gram13_right.bind (run row11987Orientation.signs 32 0x504242714071547021707450713074205420429892b6b98592857285407195808470b85084508250b2a772859084b0547054807354a0b4508450a250825087b5a0b5b0a5a07590a4b05454a0b850b450a0b5b085a085b0545480)) = box11987_4_gram15_run0 := by decide +kernel

private def box11987_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram15_run0.bind (run row11987Orientation.signs 13 0x504242714071547021707450713074205420429892b6b9859285))).map Grid.toRows)
private def box11987_4_gram15_run32 : Option (Grid 12) := box11987_4_gram15_run32Rows.map Grid.ofRows
private theorem box11987_4_gram15_run32_eq : (box11987_4_gram15_run0.bind (run row11987Orientation.signs 13 0x504242714071547021707450713074205420429892b6b9859285)) = box11987_4_gram15_run32 := by decide +kernel

private theorem box11987_4_gram15_run : box11987_4_gram13_right.bind (run row11987Orientation.signs 45 0x504242714071547021707450713074205420429892b6b98592857285407195808470b85084508250b2a772859084b0547054807354a0b4508450a250825087b5a0b5b0a5a07590a4b05454a0b850b450a0b5b085a085b0545480) = box11987_4_gram15_run32 :=
  run_from_eq row11987Orientation.signs 32 13 0x504242714071547021707450713074205420429892b6b98592857285407195808470b85084508250b2a772859084b0547054807354a0b4508450a250825087b5a0b5b0a5a07590a4b05454a0b850b450a0b5b085a085b0545480 box11987_4_gram15_run0_eq (box11987_4_gram15_run32_eq)

def box11987_4_gram15 : Tree 12 := .close 45 0x504242714071547021707450713074205420429892b6b98592857285407195808470b85084508250b2a772859084b0547054807354a0b4508450a250825087b5a0b5b0a5a07590a4b05454a0b850b450a0b5b085a085b0545480
private theorem box11987_4_gram15_checked : box11987_4_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram15_run (by decide +kernel)

def box11987_4_gram13 : Tree 12 := .split 8 0x82545480847087404271407121707130 0 5 (100036868628963) box11987_4_gram14 box11987_4_gram15
private theorem box11987_4_gram13_checked : box11987_4_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram13_run box11987_4_gram13_left_eq box11987_4_gram13_right_eq box11987_4_gram14_checked box11987_4_gram15_checked

private def box11987_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram12_right.bind (run row11987Orientation.signs 32 0x517454bab4a74031b470437074304310b276a074b05476b2403154a0437074304310b27690a4a074403143704310b2854031437082504310b8758273807360724271407132705170217087507130))).map Grid.toRows)
private def box11987_4_gram16_run0 : Option (Grid 12) := box11987_4_gram16_run0Rows.map Grid.ofRows
private theorem box11987_4_gram16_run0_eq : (box11987_4_gram12_right.bind (run row11987Orientation.signs 32 0x517454bab4a74031b470437074304310b276a074b05476b2403154a0437074304310b27690a4a074403143704310b2854031437082504310b8758273807360724271407132705170217087507130)) = box11987_4_gram16_run0 := by decide +kernel

private def box11987_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram16_run0.bind (run row11987Orientation.signs 7 0x517454bab4a74031b47043707430))).map Grid.toRows)
private def box11987_4_gram16_run32 : Option (Grid 12) := box11987_4_gram16_run32Rows.map Grid.ofRows
private theorem box11987_4_gram16_run32_eq : (box11987_4_gram16_run0.bind (run row11987Orientation.signs 7 0x517454bab4a74031b47043707430)) = box11987_4_gram16_run32 := by decide +kernel

private theorem box11987_4_gram16_run : box11987_4_gram12_right.bind (run row11987Orientation.signs 39 0x517454bab4a74031b470437074304310b276a074b05476b2403154a0437074304310b27690a4a074403143704310b2854031437082504310b8758273807360724271407132705170217087507130) = box11987_4_gram16_run32 :=
  run_from_eq row11987Orientation.signs 32 7 0x517454bab4a74031b470437074304310b276a074b05476b2403154a0437074304310b27690a4a074403143704310b2854031437082504310b8758273807360724271407132705170217087507130 box11987_4_gram16_run0_eq (box11987_4_gram16_run32_eq)

private def box11987_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram16_run32 0 0 0 5 (100036868628963) false).map Grid.toRows)
private def box11987_4_gram16_left : Option (Grid 12) := box11987_4_gram16_leftRows.map Grid.ofRows
private theorem box11987_4_gram16_left_eq : splitChild? row11987Orientation.signs box11987_4_gram16_run32 0 0 0 5 (100036868628963) false = box11987_4_gram16_left := by decide +kernel

private def box11987_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram16_run32 0 0 0 5 (100036868628963) true).map Grid.toRows)
private def box11987_4_gram16_right : Option (Grid 12) := box11987_4_gram16_rightRows.map Grid.ofRows
private theorem box11987_4_gram16_right_eq : splitChild? row11987Orientation.signs box11987_4_gram16_run32 0 0 0 5 (100036868628963) true = box11987_4_gram16_right := by decide +kernel

private def box11987_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram16_left.bind (run row11987Orientation.signs 32 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a021507430213064204310321054bab4a7b27687b5b28593845174a07460748073924376b2403184a04370b8508450425021507430213064204310321054bab4a7b27687b5b28590a493845174a0746074b05476b2403184a04370b8508450425021507430213064204310321054bab4a7b276b28572855174a074b05476b24031437082504250215074304310))).map Grid.toRows)
private def box11987_4_gram17_run0 : Option (Grid 12) := box11987_4_gram17_run0Rows.map Grid.ofRows
private theorem box11987_4_gram17_run0_eq : (box11987_4_gram16_left.bind (run row11987Orientation.signs 32 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a021507430213064204310321054bab4a7b27687b5b28593845174a07460748073924376b2403184a04370b8508450425021507430213064204310321054bab4a7b27687b5b28590a493845174a0746074b05476b2403184a04370b8508450425021507430213064204310321054bab4a7b276b28572855174a074b05476b24031437082504250215074304310)) = box11987_4_gram17_run0 := by decide +kernel

private def box11987_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram17_run0.bind (run row11987Orientation.signs 32 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a021507430213064204310321054bab4a7b27687b5b28593845174a07460748073924376b2403184a04370b8508450425021507430213064204310321054bab4a7b27687b5b28590a493845174))).map Grid.toRows)
private def box11987_4_gram17_run32 : Option (Grid 12) := box11987_4_gram17_run32Rows.map Grid.ofRows
private theorem box11987_4_gram17_run32_eq : (box11987_4_gram17_run0.bind (run row11987Orientation.signs 32 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a021507430213064204310321054bab4a7b27687b5b28593845174a07460748073924376b2403184a04370b8508450425021507430213064204310321054bab4a7b27687b5b28590a493845174)) = box11987_4_gram17_run32 := by decide +kernel

private def box11987_4_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram17_run32.bind (run row11987Orientation.signs 32 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a0215074302130642043103210))).map Grid.toRows)
private def box11987_4_gram17_run64 : Option (Grid 12) := box11987_4_gram17_run64Rows.map Grid.ofRows
private theorem box11987_4_gram17_run64_eq : (box11987_4_gram17_run32.bind (run row11987Orientation.signs 32 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a0215074302130642043103210)) = box11987_4_gram17_run64 := by decide +kernel

private def box11987_4_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram17_run64.bind (run row11987Orientation.signs 18 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062))).map Grid.toRows)
private def box11987_4_gram17_run96 : Option (Grid 12) := box11987_4_gram17_run96Rows.map Grid.ofRows
private theorem box11987_4_gram17_run96_eq : (box11987_4_gram17_run64.bind (run row11987Orientation.signs 18 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062)) = box11987_4_gram17_run96 := by decide +kernel

private theorem box11987_4_gram17_run : box11987_4_gram16_left.bind (run row11987Orientation.signs 114 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a021507430213064204310321054bab4a7b27687b5b28593845174a07460748073924376b2403184a04370b8508450425021507430213064204310321054bab4a7b27687b5b28590a493845174a0746074b05476b2403184a04370b8508450425021507430213064204310321054bab4a7b276b28572855174a074b05476b24031437082504250215074304310) = box11987_4_gram17_run96 :=
  run_from_eq row11987Orientation.signs 32 82 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a021507430213064204310321054bab4a7b27687b5b28593845174a07460748073924376b2403184a04370b8508450425021507430213064204310321054bab4a7b27687b5b28590a493845174a0746074b05476b2403184a04370b8508450425021507430213064204310321054bab4a7b276b28572855174a074b05476b24031437082504250215074304310 box11987_4_gram17_run0_eq (run_from_eq row11987Orientation.signs 32 50 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a021507430213064204310321054bab4a7b27687b5b28593845174a07460748073924376b2403184a04370b8508450425021507430213064204310321054bab4a7b27687b5b28590a493845174 box11987_4_gram17_run32_eq (run_from_eq row11987Orientation.signs 32 18 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a0215074302130642043103210 box11987_4_gram17_run64_eq (box11987_4_gram17_run96_eq)))

def box11987_4_gram17 : Tree 12 := .close 114 0xb296b98592439580b850425095404310321054bab4a74296b28593849084b05492439062403184a084904370b850825042502150743021306420431032106094938490845174a0746074b0548073924376b29062403184a021507430213064204310321054bab4a7b27687b5b28593845174a07460748073924376b2403184a04370b8508450425021507430213064204310321054bab4a7b27687b5b28590a493845174a0746074b05476b2403184a04370b8508450425021507430213064204310321054bab4a7b276b28572855174a074b05476b24031437082504250215074304310
private theorem box11987_4_gram17_checked : box11987_4_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram17_run (by decide +kernel)

private def box11987_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram16_right.bind (run row11987Orientation.signs 12 0xb296b985b285928595808250b8759084807384a087508450))).map Grid.toRows)
private def box11987_4_gram18_run0 : Option (Grid 12) := box11987_4_gram18_run0Rows.map Grid.ofRows
private theorem box11987_4_gram18_run0_eq : (box11987_4_gram16_right.bind (run row11987Orientation.signs 12 0xb296b985b285928595808250b8759084807384a087508450)) = box11987_4_gram18_run0 := by decide +kernel

private theorem box11987_4_gram18_run : box11987_4_gram16_right.bind (run row11987Orientation.signs 12 0xb296b985b285928595808250b8759084807384a087508450) = box11987_4_gram18_run0 :=
  box11987_4_gram18_run0_eq

def box11987_4_gram18 : Tree 12 := .close 12 0xb296b985b285928595808250b8759084807384a087508450
private theorem box11987_4_gram18_checked : box11987_4_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram18_run (by decide +kernel)

def box11987_4_gram16 : Tree 12 := .split 39 0x517454bab4a74031b470437074304310b276a074b05476b2403154a0437074304310b27690a4a074403143704310b2854031437082504310b8758273807360724271407132705170217087507130 0 5 (100036868628963) box11987_4_gram17 box11987_4_gram18
private theorem box11987_4_gram16_checked : box11987_4_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram16_run box11987_4_gram16_left_eq box11987_4_gram16_right_eq box11987_4_gram17_checked box11987_4_gram18_checked

def box11987_4_gram12 : Tree 12 := .split 2 0xb085a085 0 7 (91174383340237) box11987_4_gram13 box11987_4_gram16
private theorem box11987_4_gram12_checked : box11987_4_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram12_run box11987_4_gram12_left_eq box11987_4_gram12_right_eq box11987_4_gram13_checked box11987_4_gram16_checked

def box11987_4_gram6 : Tree 12 := .split 1 0x4071 0 5 (88303735957384) box11987_4_gram7 box11987_4_gram12
private theorem box11987_4_gram6_checked : box11987_4_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram6_run box11987_4_gram6_left_eq box11987_4_gram6_right_eq box11987_4_gram7_checked box11987_4_gram12_checked

def box11987_4_gram4 : Tree 12 := .split 0 0x0 0 7 (68282247473649) box11987_4_gram5 box11987_4_gram6
private theorem box11987_4_gram4_checked : box11987_4_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram4_run box11987_4_gram4_left_eq box11987_4_gram4_right_eq box11987_4_gram5_checked box11987_4_gram6_checked

def box11987_4_gram2 : Tree 12 := .split 7 0x548084704210a183407181702170 0 5 (64837470614226) box11987_4_gram3 box11987_4_gram4
private theorem box11987_4_gram2_checked : box11987_4_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram2_run box11987_4_gram2_left_eq box11987_4_gram2_right_eq box11987_4_gram3_checked box11987_4_gram4_checked

private theorem box11987_4_gram19_run : box11987_4_gram1_right.bind (run row11987Orientation.signs 0 0x0) = box11987_4_gram1_right :=
  run_from_zero row11987Orientation.signs 0 box11987_4_gram1_right

private def box11987_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram1_right 0 0 0 5 (64154140174944) false).map Grid.toRows)
private def box11987_4_gram19_left : Option (Grid 12) := box11987_4_gram19_leftRows.map Grid.ofRows
private theorem box11987_4_gram19_left_eq : splitChild? row11987Orientation.signs box11987_4_gram1_right 0 0 0 5 (64154140174944) false = box11987_4_gram19_left := by decide +kernel

private def box11987_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram1_right 0 0 0 5 (64154140174944) true).map Grid.toRows)
private def box11987_4_gram19_right : Option (Grid 12) := box11987_4_gram19_rightRows.map Grid.ofRows
private theorem box11987_4_gram19_right_eq : splitChild? row11987Orientation.signs box11987_4_gram1_right 0 0 0 5 (64154140174944) true = box11987_4_gram19_right := by decide +kernel

private theorem box11987_4_gram20_run : box11987_4_gram19_left.bind (run row11987Orientation.signs 0 0x0) = box11987_4_gram19_left :=
  run_from_zero row11987Orientation.signs 0 box11987_4_gram19_left

private def box11987_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram19_left 0 0 0 7 (141793091062175) false).map Grid.toRows)
private def box11987_4_gram20_left : Option (Grid 12) := box11987_4_gram20_leftRows.map Grid.ofRows
private theorem box11987_4_gram20_left_eq : splitChild? row11987Orientation.signs box11987_4_gram19_left 0 0 0 7 (141793091062175) false = box11987_4_gram20_left := by decide +kernel

private def box11987_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram19_left 0 0 0 7 (141793091062175) true).map Grid.toRows)
private def box11987_4_gram20_right : Option (Grid 12) := box11987_4_gram20_rightRows.map Grid.ofRows
private theorem box11987_4_gram20_right_eq : splitChild? row11987Orientation.signs box11987_4_gram19_left 0 0 0 7 (141793091062175) true = box11987_4_gram20_right := by decide +kernel

private def box11987_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram20_left.bind (run row11987Orientation.signs 21 0x4075507440737043431054a7403143707430542043104271403143702130431042103210407121707130))).map Grid.toRows)
private def box11987_4_gram21_run0 : Option (Grid 12) := box11987_4_gram21_run0Rows.map Grid.ofRows
private theorem box11987_4_gram21_run0_eq : (box11987_4_gram20_left.bind (run row11987Orientation.signs 21 0x4075507440737043431054a7403143707430542043104271403143702130431042103210407121707130)) = box11987_4_gram21_run0 := by decide +kernel

private theorem box11987_4_gram21_run : box11987_4_gram20_left.bind (run row11987Orientation.signs 21 0x4075507440737043431054a7403143707430542043104271403143702130431042103210407121707130) = box11987_4_gram21_run0 :=
  box11987_4_gram21_run0_eq

def box11987_4_gram21 : Tree 12 := .close 21 0x4075507440737043431054a7403143707430542043104271403143702130431042103210407121707130
private theorem box11987_4_gram21_checked : box11987_4_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram21_run (by decide +kernel)

private def box11987_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram20_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_4_gram22_run0 : Option (Grid 12) := box11987_4_gram22_run0Rows.map Grid.ofRows
private theorem box11987_4_gram22_run0_eq : (box11987_4_gram20_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_4_gram22_run0 := by decide +kernel

private theorem box11987_4_gram22_run : box11987_4_gram20_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_4_gram22_run0 :=
  box11987_4_gram22_run0_eq

def box11987_4_gram22 : Tree 12 := .close 1 0x7230
private theorem box11987_4_gram22_checked : box11987_4_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram22_run (by decide +kernel)

def box11987_4_gram20 : Tree 12 := .split 0 0x0 0 7 (141793091062175) box11987_4_gram21 box11987_4_gram22
private theorem box11987_4_gram20_checked : box11987_4_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram20_run box11987_4_gram20_left_eq box11987_4_gram20_right_eq box11987_4_gram21_checked box11987_4_gram22_checked

private theorem box11987_4_gram23_run : box11987_4_gram19_right.bind (run row11987Orientation.signs 0 0x0) = box11987_4_gram19_right :=
  run_from_zero row11987Orientation.signs 0 box11987_4_gram19_right

private def box11987_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram19_right 0 0 0 7 (141793091062175) false).map Grid.toRows)
private def box11987_4_gram23_left : Option (Grid 12) := box11987_4_gram23_leftRows.map Grid.ofRows
private theorem box11987_4_gram23_left_eq : splitChild? row11987Orientation.signs box11987_4_gram19_right 0 0 0 7 (141793091062175) false = box11987_4_gram23_left := by decide +kernel

private def box11987_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram19_right 0 0 0 7 (141793091062175) true).map Grid.toRows)
private def box11987_4_gram23_right : Option (Grid 12) := box11987_4_gram23_rightRows.map Grid.ofRows
private theorem box11987_4_gram23_right_eq : splitChild? row11987Orientation.signs box11987_4_gram19_right 0 0 0 7 (141793091062175) true = box11987_4_gram23_right := by decide +kernel

private def box11987_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram23_left.bind (run row11987Orientation.signs 13 0x7043437043104073431040314370431040314370431040717130))).map Grid.toRows)
private def box11987_4_gram24_run0 : Option (Grid 12) := box11987_4_gram24_run0Rows.map Grid.ofRows
private theorem box11987_4_gram24_run0_eq : (box11987_4_gram23_left.bind (run row11987Orientation.signs 13 0x7043437043104073431040314370431040314370431040717130)) = box11987_4_gram24_run0 := by decide +kernel

private theorem box11987_4_gram24_run : box11987_4_gram23_left.bind (run row11987Orientation.signs 13 0x7043437043104073431040314370431040314370431040717130) = box11987_4_gram24_run0 :=
  box11987_4_gram24_run0_eq

def box11987_4_gram24 : Tree 12 := .close 13 0x7043437043104073431040314370431040314370431040717130
private theorem box11987_4_gram24_checked : box11987_4_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram24_run (by decide +kernel)

private def box11987_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram23_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_4_gram25_run0 : Option (Grid 12) := box11987_4_gram25_run0Rows.map Grid.ofRows
private theorem box11987_4_gram25_run0_eq : (box11987_4_gram23_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_4_gram25_run0 := by decide +kernel

private theorem box11987_4_gram25_run : box11987_4_gram23_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_4_gram25_run0 :=
  box11987_4_gram25_run0_eq

def box11987_4_gram25 : Tree 12 := .close 1 0x7230
private theorem box11987_4_gram25_checked : box11987_4_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram25_run (by decide +kernel)

def box11987_4_gram23 : Tree 12 := .split 0 0x0 0 7 (141793091062175) box11987_4_gram24 box11987_4_gram25
private theorem box11987_4_gram23_checked : box11987_4_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram23_run box11987_4_gram23_left_eq box11987_4_gram23_right_eq box11987_4_gram24_checked box11987_4_gram25_checked

def box11987_4_gram19 : Tree 12 := .split 0 0x0 0 5 (64154140174944) box11987_4_gram20 box11987_4_gram23
private theorem box11987_4_gram19_checked : box11987_4_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram19_run box11987_4_gram19_left_eq box11987_4_gram19_right_eq box11987_4_gram20_checked box11987_4_gram23_checked

def box11987_4_gram1 : Tree 12 := .split 0 0x0 0 7 (114066519206825) box11987_4_gram2 box11987_4_gram19
theorem box11987_4_gram1_checked : box11987_4_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram1_run box11987_4_gram1_left_eq box11987_4_gram1_right_eq box11987_4_gram2_checked box11987_4_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
