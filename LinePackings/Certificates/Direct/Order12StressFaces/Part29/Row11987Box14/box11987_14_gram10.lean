module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.Bounds

/-! # Gram checks for row 11987 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram2_right.bind (run row11987Orientation.signs 5 0x42102130407132707130))).map Grid.toRows)
private def box11987_14_gram10_run0 : Option (Grid 12) := box11987_14_gram10_run0Rows.map Grid.ofRows
private theorem box11987_14_gram10_run0_eq : (box11987_14_gram2_right.bind (run row11987Orientation.signs 5 0x42102130407132707130)) = box11987_14_gram10_run0 := by decide +kernel

private theorem box11987_14_gram10_run : box11987_14_gram2_right.bind (run row11987Orientation.signs 5 0x42102130407132707130) = box11987_14_gram10_run0 :=
  box11987_14_gram10_run0_eq

private def box11987_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram10_run0 0 0 0 5 (71334599095632) false).map Grid.toRows)
private def box11987_14_gram10_left : Option (Grid 12) := box11987_14_gram10_leftRows.map Grid.ofRows
private theorem box11987_14_gram10_left_eq : splitChild? row11987Orientation.signs box11987_14_gram10_run0 0 0 0 5 (71334599095632) false = box11987_14_gram10_left := by decide +kernel

private def box11987_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram10_run0 0 0 0 5 (71334599095632) true).map Grid.toRows)
private def box11987_14_gram10_right : Option (Grid 12) := box11987_14_gram10_rightRows.map Grid.ofRows
private theorem box11987_14_gram10_right_eq : splitChild? row11987Orientation.signs box11987_14_gram10_run0 0 0 0 5 (71334599095632) true = box11987_14_gram10_right := by decide +kernel

private theorem box11987_14_gram11_run : box11987_14_gram10_left.bind (run row11987Orientation.signs 0 0x0) = box11987_14_gram10_left :=
  run_from_zero row11987Orientation.signs 0 box11987_14_gram10_left

private def box11987_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram10_left 0 0 0 7 (96938404396724) false).map Grid.toRows)
private def box11987_14_gram11_left : Option (Grid 12) := box11987_14_gram11_leftRows.map Grid.ofRows
private theorem box11987_14_gram11_left_eq : splitChild? row11987Orientation.signs box11987_14_gram10_left 0 0 0 7 (96938404396724) false = box11987_14_gram11_left := by decide +kernel

private def box11987_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram10_left 0 0 0 7 (96938404396724) true).map Grid.toRows)
private def box11987_14_gram11_right : Option (Grid 12) := box11987_14_gram11_rightRows.map Grid.ofRows
private theorem box11987_14_gram11_right_eq : splitChild? row11987Orientation.signs box11987_14_gram10_left 0 0 0 7 (96938404396724) true = box11987_14_gram11_right := by decide +kernel

private def box11987_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_14_gram12_run0 : Option (Grid 12) := box11987_14_gram12_run0Rows.map Grid.ofRows
private theorem box11987_14_gram12_run0_eq : (box11987_14_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_14_gram12_run0 := by decide +kernel

private theorem box11987_14_gram12_run : box11987_14_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_14_gram12_run0 :=
  box11987_14_gram12_run0_eq

def box11987_14_gram12 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_14_gram12_checked : box11987_14_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram12_run (by decide +kernel)

private def box11987_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram11_right.bind (run row11987Orientation.signs 32 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a491a490a45174a0745074b05470548073875360b260725471b4517451b2514051547053705170b150a15021507130213053103210b075a07551745074a954b154705440515470b170b450745021505120b0a5a0755174507454a02130a0753210a0b7b054b45021305420321042712130a074b072407132705170217072307130))).map Grid.toRows)
private def box11987_14_gram13_run0 : Option (Grid 12) := box11987_14_gram13_run0Rows.map Grid.ofRows
private theorem box11987_14_gram13_run0_eq : (box11987_14_gram11_right.bind (run row11987Orientation.signs 32 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a491a490a45174a0745074b05470548073875360b260725471b4517451b2514051547053705170b150a15021507130213053103210b075a07551745074a954b154705440515470b170b450745021505120b0a5a0755174507454a02130a0753210a0b7b054b45021305420321042712130a074b072407132705170217072307130)) = box11987_14_gram13_run0 := by decide +kernel

private def box11987_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram13_run0.bind (run row11987Orientation.signs 32 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a491a490a45174a0745074b05470548073875360b260725471b4517451b2514051547053705170b150a15021507130213053103210b075a07551745074a954b154))).map Grid.toRows)
private def box11987_14_gram13_run32 : Option (Grid 12) := box11987_14_gram13_run32Rows.map Grid.ofRows
private theorem box11987_14_gram13_run32_eq : (box11987_14_gram13_run0.bind (run row11987Orientation.signs 32 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a491a490a45174a0745074b05470548073875360b260725471b4517451b2514051547053705170b150a15021507130213053103210b075a07551745074a954b154)) = box11987_14_gram13_run32 := by decide +kernel

private def box11987_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram13_run32.bind (run row11987Orientation.signs 24 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a4))).map Grid.toRows)
private def box11987_14_gram13_run64 : Option (Grid 12) := box11987_14_gram13_run64Rows.map Grid.ofRows
private theorem box11987_14_gram13_run64_eq : (box11987_14_gram13_run32.bind (run row11987Orientation.signs 24 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a4)) = box11987_14_gram13_run64 := by decide +kernel

private theorem box11987_14_gram13_run : box11987_14_gram11_right.bind (run row11987Orientation.signs 88 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a491a490a45174a0745074b05470548073875360b260725471b4517451b2514051547053705170b150a15021507130213053103210b075a07551745074a954b154705440515470b170b450745021505120b0a5a0755174507454a02130a0753210a0b7b054b45021305420321042712130a074b072407132705170217072307130) = box11987_14_gram13_run64 :=
  run_from_eq row11987Orientation.signs 32 56 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a491a490a45174a0745074b05470548073875360b260725471b4517451b2514051547053705170b150a15021507130213053103210b075a07551745074a954b154705440515470b170b450745021505120b0a5a0755174507454a02130a0753210a0b7b054b45021305420321042712130a074b072407132705170217072307130 box11987_14_gram13_run0_eq (run_from_eq row11987Orientation.signs 32 24 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a491a490a45174a0745074b05470548073875360b260725471b4517451b2514051547053705170b150a15021507130213053103210b075a07551745074a954b154 box11987_14_gram13_run32_eq (box11987_14_gram13_run64_eq))

def box11987_14_gram13 : Tree 12 := .close 88 0x9174915497839583918387539342427154704370725042508150954072307130213053104310321092b690b6b075b9a491a490a45174a0745074b05470548073875360b260725471b4517451b2514051547053705170b150a15021507130213053103210b075a07551745074a954b154705440515470b170b450745021505120b0a5a0755174507454a02130a0753210a0b7b054b45021305420321042712130a074b072407132705170217072307130
private theorem box11987_14_gram13_checked : box11987_14_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram13_run (by decide +kernel)

def box11987_14_gram11 : Tree 12 := .split 0 0x0 0 7 (96938404396724) box11987_14_gram12 box11987_14_gram13
private theorem box11987_14_gram11_checked : box11987_14_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram11_run box11987_14_gram11_left_eq box11987_14_gram11_right_eq box11987_14_gram12_checked box11987_14_gram13_checked

private def box11987_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram10_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_14_gram14_run0 : Option (Grid 12) := box11987_14_gram14_run0Rows.map Grid.ofRows
private theorem box11987_14_gram14_run0_eq : (box11987_14_gram10_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_14_gram14_run0 := by decide +kernel

private theorem box11987_14_gram14_run : box11987_14_gram10_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_14_gram14_run0 :=
  box11987_14_gram14_run0_eq

private def box11987_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram14_run0 0 0 0 7 (96938404396724) false).map Grid.toRows)
private def box11987_14_gram14_left : Option (Grid 12) := box11987_14_gram14_leftRows.map Grid.ofRows
private theorem box11987_14_gram14_left_eq : splitChild? row11987Orientation.signs box11987_14_gram14_run0 0 0 0 7 (96938404396724) false = box11987_14_gram14_left := by decide +kernel

private def box11987_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram14_run0 0 0 0 7 (96938404396724) true).map Grid.toRows)
private def box11987_14_gram14_right : Option (Grid 12) := box11987_14_gram14_rightRows.map Grid.ofRows
private theorem box11987_14_gram14_right_eq : splitChild? row11987Orientation.signs box11987_14_gram14_run0 0 0 0 7 (96938404396724) true = box11987_14_gram14_right := by decide +kernel

private def box11987_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130))).map Grid.toRows)
private def box11987_14_gram15_run0 : Option (Grid 12) := box11987_14_gram15_run0Rows.map Grid.ofRows
private theorem box11987_14_gram15_run0_eq : (box11987_14_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130)) = box11987_14_gram15_run0 := by decide +kernel

private theorem box11987_14_gram15_run : box11987_14_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130) = box11987_14_gram15_run0 :=
  box11987_14_gram15_run0_eq

private def box11987_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram15_run0 0 0 0 5 (92612717514093) false).map Grid.toRows)
private def box11987_14_gram15_left : Option (Grid 12) := box11987_14_gram15_leftRows.map Grid.ofRows
private theorem box11987_14_gram15_left_eq : splitChild? row11987Orientation.signs box11987_14_gram15_run0 0 0 0 5 (92612717514093) false = box11987_14_gram15_left := by decide +kernel

private def box11987_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram15_run0 0 0 0 5 (92612717514093) true).map Grid.toRows)
private def box11987_14_gram15_right : Option (Grid 12) := box11987_14_gram15_rightRows.map Grid.ofRows
private theorem box11987_14_gram15_right_eq : splitChild? row11987Orientation.signs box11987_14_gram15_run0 0 0 0 5 (92612717514093) true = box11987_14_gram15_right := by decide +kernel

private def box11987_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram15_left.bind (run row11987Orientation.signs 32 0x90424271405192a072502150a940713092b642b690b6b276b9a490845174a0746074507470548073875360b2643254714271b4517451b251405176b063b05470b3703270b170517021708450a250725042507130531043108475b0754075b1a490a4a1745174a0745074b054705440715470b4507450a150b075517454a08740b0a5a07584505140))).map Grid.toRows)
private def box11987_14_gram16_run0 : Option (Grid 12) := box11987_14_gram16_run0Rows.map Grid.ofRows
private theorem box11987_14_gram16_run0_eq : (box11987_14_gram15_left.bind (run row11987Orientation.signs 32 0x90424271405192a072502150a940713092b642b690b6b276b9a490845174a0746074507470548073875360b2643254714271b4517451b251405176b063b05470b3703270b170517021708450a250725042507130531043108475b0754075b1a490a4a1745174a0745074b054705440715470b4507450a150b075517454a08740b0a5a07584505140)) = box11987_14_gram16_run0 := by decide +kernel

private def box11987_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram16_run0.bind (run row11987Orientation.signs 32 0x90424271405192a072502150a940713092b642b690b6b276b9a490845174a0746074507470548073875360b2643254714271b4517451b251405176b063b05470b3703270b1705170))).map Grid.toRows)
private def box11987_14_gram16_run32 : Option (Grid 12) := box11987_14_gram16_run32Rows.map Grid.ofRows
private theorem box11987_14_gram16_run32_eq : (box11987_14_gram16_run0.bind (run row11987Orientation.signs 32 0x90424271405192a072502150a940713092b642b690b6b276b9a490845174a0746074507470548073875360b2643254714271b4517451b251405176b063b05470b3703270b1705170)) = box11987_14_gram16_run32 := by decide +kernel

private def box11987_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram16_run32.bind (run row11987Orientation.signs 4 0x90424271405192a0))).map Grid.toRows)
private def box11987_14_gram16_run64 : Option (Grid 12) := box11987_14_gram16_run64Rows.map Grid.ofRows
private theorem box11987_14_gram16_run64_eq : (box11987_14_gram16_run32.bind (run row11987Orientation.signs 4 0x90424271405192a0)) = box11987_14_gram16_run64 := by decide +kernel

private theorem box11987_14_gram16_run : box11987_14_gram15_left.bind (run row11987Orientation.signs 68 0x90424271405192a072502150a940713092b642b690b6b276b9a490845174a0746074507470548073875360b2643254714271b4517451b251405176b063b05470b3703270b170517021708450a250725042507130531043108475b0754075b1a490a4a1745174a0745074b054705440715470b4507450a150b075517454a08740b0a5a07584505140) = box11987_14_gram16_run64 :=
  run_from_eq row11987Orientation.signs 32 36 0x90424271405192a072502150a940713092b642b690b6b276b9a490845174a0746074507470548073875360b2643254714271b4517451b251405176b063b05470b3703270b170517021708450a250725042507130531043108475b0754075b1a490a4a1745174a0745074b054705440715470b4507450a150b075517454a08740b0a5a07584505140 box11987_14_gram16_run0_eq (run_from_eq row11987Orientation.signs 32 4 0x90424271405192a072502150a940713092b642b690b6b276b9a490845174a0746074507470548073875360b2643254714271b4517451b251405176b063b05470b3703270b1705170 box11987_14_gram16_run32_eq (box11987_14_gram16_run64_eq))

def box11987_14_gram16 : Tree 12 := .close 68 0x90424271405192a072502150a940713092b642b690b6b276b9a490845174a0746074507470548073875360b2643254714271b4517451b251405176b063b05470b3703270b170517021708450a250725042507130531043108475b0754075b1a490a4a1745174a0745074b054705440715470b4507450a150b075517454a08740b0a5a07584505140
private theorem box11987_14_gram16_checked : box11987_14_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram16_run (by decide +kernel)

private def box11987_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram15_right.bind (run row11987Orientation.signs 8 0x90a4b085a085a875b075548051708750))).map Grid.toRows)
private def box11987_14_gram17_run0 : Option (Grid 12) := box11987_14_gram17_run0Rows.map Grid.ofRows
private theorem box11987_14_gram17_run0_eq : (box11987_14_gram15_right.bind (run row11987Orientation.signs 8 0x90a4b085a085a875b075548051708750)) = box11987_14_gram17_run0 := by decide +kernel

private theorem box11987_14_gram17_run : box11987_14_gram15_right.bind (run row11987Orientation.signs 8 0x90a4b085a085a875b075548051708750) = box11987_14_gram17_run0 :=
  box11987_14_gram17_run0_eq

private def box11987_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram17_run0 0 0 0 7 (86234923469049) false).map Grid.toRows)
private def box11987_14_gram17_left : Option (Grid 12) := box11987_14_gram17_leftRows.map Grid.ofRows
private theorem box11987_14_gram17_left_eq : splitChild? row11987Orientation.signs box11987_14_gram17_run0 0 0 0 7 (86234923469049) false = box11987_14_gram17_left := by decide +kernel

private def box11987_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram17_run0 0 0 0 7 (86234923469049) true).map Grid.toRows)
private def box11987_14_gram17_right : Option (Grid 12) := box11987_14_gram17_rightRows.map Grid.ofRows
private theorem box11987_14_gram17_right_eq : splitChild? row11987Orientation.signs box11987_14_gram17_run0 0 0 0 7 (86234923469049) true = box11987_14_gram17_right := by decide +kernel

private def box11987_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram17_left.bind (run row11987Orientation.signs 10 0x5174825454ba90a442714071b470847021707130))).map Grid.toRows)
private def box11987_14_gram18_run0 : Option (Grid 12) := box11987_14_gram18_run0Rows.map Grid.ofRows
private theorem box11987_14_gram18_run0_eq : (box11987_14_gram17_left.bind (run row11987Orientation.signs 10 0x5174825454ba90a442714071b470847021707130)) = box11987_14_gram18_run0 := by decide +kernel

private theorem box11987_14_gram18_run : box11987_14_gram17_left.bind (run row11987Orientation.signs 10 0x5174825454ba90a442714071b470847021707130) = box11987_14_gram18_run0 :=
  box11987_14_gram18_run0_eq

private def box11987_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram18_run0 0 0 0 5 (103251776723324) false).map Grid.toRows)
private def box11987_14_gram18_left : Option (Grid 12) := box11987_14_gram18_leftRows.map Grid.ofRows
private theorem box11987_14_gram18_left_eq : splitChild? row11987Orientation.signs box11987_14_gram18_run0 0 0 0 5 (103251776723324) false = box11987_14_gram18_left := by decide +kernel

private def box11987_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram18_run0 0 0 0 5 (103251776723324) true).map Grid.toRows)
private def box11987_14_gram18_right : Option (Grid 12) := box11987_14_gram18_rightRows.map Grid.ofRows
private theorem box11987_14_gram18_right_eq : splitChild? row11987Orientation.signs box11987_14_gram18_run0 0 0 0 5 (103251776723324) true = box11987_14_gram18_right := by decide +kernel

private def box11987_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram18_left.bind (run row11987Orientation.signs 32 0x706476b264b260b2764264324271b4517451b25172514051704163b05470b370437032704250b15021507130b075407551745074b1547154b054705460724071b47054705170745072505120))).map Grid.toRows)
private def box11987_14_gram19_run0 : Option (Grid 12) := box11987_14_gram19_run0Rows.map Grid.ofRows
private theorem box11987_14_gram19_run0_eq : (box11987_14_gram18_left.bind (run row11987Orientation.signs 32 0x706476b264b260b2764264324271b4517451b25172514051704163b05470b370437032704250b15021507130b075407551745074b1547154b054705460724071b47054705170745072505120)) = box11987_14_gram19_run0 := by decide +kernel

private def box11987_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram19_run0.bind (run row11987Orientation.signs 6 0x706476b264b260b276426432))).map Grid.toRows)
private def box11987_14_gram19_run32 : Option (Grid 12) := box11987_14_gram19_run32Rows.map Grid.ofRows
private theorem box11987_14_gram19_run32_eq : (box11987_14_gram19_run0.bind (run row11987Orientation.signs 6 0x706476b264b260b276426432)) = box11987_14_gram19_run32 := by decide +kernel

private theorem box11987_14_gram19_run : box11987_14_gram18_left.bind (run row11987Orientation.signs 38 0x706476b264b260b2764264324271b4517451b25172514051704163b05470b370437032704250b15021507130b075407551745074b1547154b054705460724071b47054705170745072505120) = box11987_14_gram19_run32 :=
  run_from_eq row11987Orientation.signs 32 6 0x706476b264b260b2764264324271b4517451b25172514051704163b05470b370437032704250b15021507130b075407551745074b1547154b054705460724071b47054705170745072505120 box11987_14_gram19_run0_eq (box11987_14_gram19_run32_eq)

def box11987_14_gram19 : Tree 12 := .close 38 0x706476b264b260b2764264324271b4517451b25172514051704163b05470b370437032704250b15021507130b075407551745074b1547154b054705460724071b47054705170745072505120
private theorem box11987_14_gram19_checked : box11987_14_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram19_run (by decide +kernel)

private def box11987_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram18_right.bind (run row11987Orientation.signs 21 0x9052904242712170429892b6b985b28592857285908495808450825095a8b875a8759084807387508450))).map Grid.toRows)
private def box11987_14_gram20_run0 : Option (Grid 12) := box11987_14_gram20_run0Rows.map Grid.ofRows
private theorem box11987_14_gram20_run0_eq : (box11987_14_gram18_right.bind (run row11987Orientation.signs 21 0x9052904242712170429892b6b985b28592857285908495808450825095a8b875a8759084807387508450)) = box11987_14_gram20_run0 := by decide +kernel

private theorem box11987_14_gram20_run : box11987_14_gram18_right.bind (run row11987Orientation.signs 21 0x9052904242712170429892b6b985b28592857285908495808450825095a8b875a8759084807387508450) = box11987_14_gram20_run0 :=
  box11987_14_gram20_run0_eq

def box11987_14_gram20 : Tree 12 := .close 21 0x9052904242712170429892b6b985b28592857285908495808450825095a8b875a8759084807387508450
private theorem box11987_14_gram20_checked : box11987_14_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram20_run (by decide +kernel)

def box11987_14_gram18 : Tree 12 := .split 10 0x5174825454ba90a442714071b470847021707130 0 5 (103251776723324) box11987_14_gram19 box11987_14_gram20
private theorem box11987_14_gram18_checked : box11987_14_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram18_run box11987_14_gram18_left_eq box11987_14_gram18_right_eq box11987_14_gram19_checked box11987_14_gram20_checked

private def box11987_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram17_right.bind (run row11987Orientation.signs 20 0x9084847043708270b1708450431095a853a8b875a875b07590a4a074807342714071a98087507130))).map Grid.toRows)
private def box11987_14_gram21_run0 : Option (Grid 12) := box11987_14_gram21_run0Rows.map Grid.ofRows
private theorem box11987_14_gram21_run0_eq : (box11987_14_gram17_right.bind (run row11987Orientation.signs 20 0x9084847043708270b1708450431095a853a8b875a875b07590a4a074807342714071a98087507130)) = box11987_14_gram21_run0 := by decide +kernel

private theorem box11987_14_gram21_run : box11987_14_gram17_right.bind (run row11987Orientation.signs 20 0x9084847043708270b1708450431095a853a8b875a875b07590a4a074807342714071a98087507130) = box11987_14_gram21_run0 :=
  box11987_14_gram21_run0_eq

private def box11987_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram21_run0 0 0 0 5 (103251776723324) false).map Grid.toRows)
private def box11987_14_gram21_left : Option (Grid 12) := box11987_14_gram21_leftRows.map Grid.ofRows
private theorem box11987_14_gram21_left_eq : splitChild? row11987Orientation.signs box11987_14_gram21_run0 0 0 0 5 (103251776723324) false = box11987_14_gram21_left := by decide +kernel

private def box11987_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram21_run0 0 0 0 5 (103251776723324) true).map Grid.toRows)
private def box11987_14_gram21_right : Option (Grid 12) := box11987_14_gram21_rightRows.map Grid.ofRows
private theorem box11987_14_gram21_right_eq : splitChild? row11987Orientation.signs box11987_14_gram21_run0 0 0 0 5 (103251776723324) true = box11987_14_gram21_right := by decide +kernel

private def box11987_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram21_left.bind (run row11987Orientation.signs 32 0x219792b6b985b28591a482949274a983978395839742934297414298a3b792b6b9859785b3759184a17291724271958032702170531092b681b5b9859785b2859285728593849084517454a095808450a2508250))).map Grid.toRows)
private def box11987_14_gram22_run0 : Option (Grid 12) := box11987_14_gram22_run0Rows.map Grid.ofRows
private theorem box11987_14_gram22_run0_eq : (box11987_14_gram21_left.bind (run row11987Orientation.signs 32 0x219792b6b985b28591a482949274a983978395839742934297414298a3b792b6b9859785b3759184a17291724271958032702170531092b681b5b9859785b2859285728593849084517454a095808450a2508250)) = box11987_14_gram22_run0 := by decide +kernel

private def box11987_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram22_run0.bind (run row11987Orientation.signs 10 0x219792b6b985b28591a482949274a98397839583))).map Grid.toRows)
private def box11987_14_gram22_run32 : Option (Grid 12) := box11987_14_gram22_run32Rows.map Grid.ofRows
private theorem box11987_14_gram22_run32_eq : (box11987_14_gram22_run0.bind (run row11987Orientation.signs 10 0x219792b6b985b28591a482949274a98397839583)) = box11987_14_gram22_run32 := by decide +kernel

private theorem box11987_14_gram22_run : box11987_14_gram21_left.bind (run row11987Orientation.signs 42 0x219792b6b985b28591a482949274a983978395839742934297414298a3b792b6b9859785b3759184a17291724271958032702170531092b681b5b9859785b2859285728593849084517454a095808450a2508250) = box11987_14_gram22_run32 :=
  run_from_eq row11987Orientation.signs 32 10 0x219792b6b985b28591a482949274a983978395839742934297414298a3b792b6b9859785b3759184a17291724271958032702170531092b681b5b9859785b2859285728593849084517454a095808450a2508250 box11987_14_gram22_run0_eq (box11987_14_gram22_run32_eq)

def box11987_14_gram22 : Tree 12 := .close 42 0x219792b6b985b28591a482949274a983978395839742934297414298a3b792b6b9859785b3759184a17291724271958032702170531092b681b5b9859785b2859285728593849084517454a095808450a2508250
private theorem box11987_14_gram22_checked : box11987_14_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram22_run (by decide +kernel)

private def box11987_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram21_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285b085b875b0759580875084508250))).map Grid.toRows)
private def box11987_14_gram23_run0 : Option (Grid 12) := box11987_14_gram23_run0Rows.map Grid.ofRows
private theorem box11987_14_gram23_run0_eq : (box11987_14_gram21_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285b085b875b0759580875084508250)) = box11987_14_gram23_run0 := by decide +kernel

private theorem box11987_14_gram23_run : box11987_14_gram21_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285b085b875b0759580875084508250) = box11987_14_gram23_run0 :=
  box11987_14_gram23_run0_eq

def box11987_14_gram23 : Tree 12 := .close 15 0x54a054204298a0b792b6b985b2859285b085b875b0759580875084508250
private theorem box11987_14_gram23_checked : box11987_14_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram23_run (by decide +kernel)

def box11987_14_gram21 : Tree 12 := .split 20 0x9084847043708270b1708450431095a853a8b875a875b07590a4a074807342714071a98087507130 0 5 (103251776723324) box11987_14_gram22 box11987_14_gram23
private theorem box11987_14_gram21_checked : box11987_14_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram21_run box11987_14_gram21_left_eq box11987_14_gram21_right_eq box11987_14_gram22_checked box11987_14_gram23_checked

def box11987_14_gram17 : Tree 12 := .split 8 0x90a4b085a085a875b075548051708750 0 7 (86234923469049) box11987_14_gram18 box11987_14_gram21
private theorem box11987_14_gram17_checked : box11987_14_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram17_run box11987_14_gram17_left_eq box11987_14_gram17_right_eq box11987_14_gram18_checked box11987_14_gram21_checked

def box11987_14_gram15 : Tree 12 := .split 3 0xa07440717130 0 5 (92612717514093) box11987_14_gram16 box11987_14_gram17
private theorem box11987_14_gram15_checked : box11987_14_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram15_run box11987_14_gram15_left_eq box11987_14_gram15_right_eq box11987_14_gram16_checked box11987_14_gram17_checked

private def box11987_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram14_right.bind (run row11987Orientation.signs 8 0xa0748073407132705170875072307130))).map Grid.toRows)
private def box11987_14_gram24_run0 : Option (Grid 12) := box11987_14_gram24_run0Rows.map Grid.ofRows
private theorem box11987_14_gram24_run0_eq : (box11987_14_gram14_right.bind (run row11987Orientation.signs 8 0xa0748073407132705170875072307130)) = box11987_14_gram24_run0 := by decide +kernel

private theorem box11987_14_gram24_run : box11987_14_gram14_right.bind (run row11987Orientation.signs 8 0xa0748073407132705170875072307130) = box11987_14_gram24_run0 :=
  box11987_14_gram24_run0_eq

private def box11987_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram24_run0 0 0 0 5 (92612717514093) false).map Grid.toRows)
private def box11987_14_gram24_left : Option (Grid 12) := box11987_14_gram24_leftRows.map Grid.ofRows
private theorem box11987_14_gram24_left_eq : splitChild? row11987Orientation.signs box11987_14_gram24_run0 0 0 0 5 (92612717514093) false = box11987_14_gram24_left := by decide +kernel

private def box11987_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram24_run0 0 0 0 5 (92612717514093) true).map Grid.toRows)
private def box11987_14_gram24_right : Option (Grid 12) := box11987_14_gram24_rightRows.map Grid.ofRows
private theorem box11987_14_gram24_right_eq : splitChild? row11987Orientation.signs box11987_14_gram24_run0 0 0 0 5 (92612717514093) true = box11987_14_gram24_right := by decide +kernel

private def box11987_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram24_left.bind (run row11987Orientation.signs 5 0xb3755310b075517454a0))).map Grid.toRows)
private def box11987_14_gram25_run0 : Option (Grid 12) := box11987_14_gram25_run0Rows.map Grid.ofRows
private theorem box11987_14_gram25_run0_eq : (box11987_14_gram24_left.bind (run row11987Orientation.signs 5 0xb3755310b075517454a0)) = box11987_14_gram25_run0 := by decide +kernel

private theorem box11987_14_gram25_run : box11987_14_gram24_left.bind (run row11987Orientation.signs 5 0xb3755310b075517454a0) = box11987_14_gram25_run0 :=
  box11987_14_gram25_run0_eq

private def box11987_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram25_run0 0 0 0 7 (107641885324399) false).map Grid.toRows)
private def box11987_14_gram25_left : Option (Grid 12) := box11987_14_gram25_leftRows.map Grid.ofRows
private theorem box11987_14_gram25_left_eq : splitChild? row11987Orientation.signs box11987_14_gram25_run0 0 0 0 7 (107641885324399) false = box11987_14_gram25_left := by decide +kernel

private def box11987_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram25_run0 0 0 0 7 (107641885324399) true).map Grid.toRows)
private def box11987_14_gram25_right : Option (Grid 12) := box11987_14_gram25_rightRows.map Grid.ofRows
private theorem box11987_14_gram25_right_eq : splitChild? row11987Orientation.signs box11987_14_gram25_run0 0 0 0 7 (107641885324399) true = box11987_14_gram25_right := by decide +kernel

private def box11987_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram25_left.bind (run row11987Orientation.signs 10 0xb1758254517454a0a07442714071847021707130))).map Grid.toRows)
private def box11987_14_gram26_run0 : Option (Grid 12) := box11987_14_gram26_run0Rows.map Grid.ofRows
private theorem box11987_14_gram26_run0_eq : (box11987_14_gram25_left.bind (run row11987Orientation.signs 10 0xb1758254517454a0a07442714071847021707130)) = box11987_14_gram26_run0 := by decide +kernel

private theorem box11987_14_gram26_run : box11987_14_gram25_left.bind (run row11987Orientation.signs 10 0xb1758254517454a0a07442714071847021707130) = box11987_14_gram26_run0 :=
  box11987_14_gram26_run0_eq

private def box11987_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram26_run0 0 0 0 5 (81973658304862) false).map Grid.toRows)
private def box11987_14_gram26_left : Option (Grid 12) := box11987_14_gram26_leftRows.map Grid.ofRows
private theorem box11987_14_gram26_left_eq : splitChild? row11987Orientation.signs box11987_14_gram26_run0 0 0 0 5 (81973658304862) false = box11987_14_gram26_left := by decide +kernel

private def box11987_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram26_run0 0 0 0 5 (81973658304862) true).map Grid.toRows)
private def box11987_14_gram26_right : Option (Grid 12) := box11987_14_gram26_rightRows.map Grid.ofRows
private theorem box11987_14_gram26_right_eq : splitChild? row11987Orientation.signs box11987_14_gram26_run0 0 0 0 5 (81973658304862) true = box11987_14_gram26_right := by decide +kernel

private def box11987_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram26_left.bind (run row11987Orientation.signs 32 0x869486a3a64363b26472a3726372a63276b142717451b25163b0b370437032708450a25072504250b1502150713061204310a0b5a8758475a375b075a07551745074b154b054705461726072547174514051b47054705370517021708750745072505120))).map Grid.toRows)
private def box11987_14_gram27_run0 : Option (Grid 12) := box11987_14_gram27_run0Rows.map Grid.ofRows
private theorem box11987_14_gram27_run0_eq : (box11987_14_gram26_left.bind (run row11987Orientation.signs 32 0x869486a3a64363b26472a3726372a63276b142717451b25163b0b370437032708450a25072504250b1502150713061204310a0b5a8758475a375b075a07551745074b154b054705461726072547174514051b47054705370517021708750745072505120)) = box11987_14_gram27_run0 := by decide +kernel

private def box11987_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram27_run0.bind (run row11987Orientation.signs 18 0x869486a3a64363b26472a3726372a63276b142717451b25163b0b370437032708450a250))).map Grid.toRows)
private def box11987_14_gram27_run32 : Option (Grid 12) := box11987_14_gram27_run32Rows.map Grid.ofRows
private theorem box11987_14_gram27_run32_eq : (box11987_14_gram27_run0.bind (run row11987Orientation.signs 18 0x869486a3a64363b26472a3726372a63276b142717451b25163b0b370437032708450a250)) = box11987_14_gram27_run32 := by decide +kernel

private theorem box11987_14_gram27_run : box11987_14_gram26_left.bind (run row11987Orientation.signs 50 0x869486a3a64363b26472a3726372a63276b142717451b25163b0b370437032708450a25072504250b1502150713061204310a0b5a8758475a375b075a07551745074b154b054705461726072547174514051b47054705370517021708750745072505120) = box11987_14_gram27_run32 :=
  run_from_eq row11987Orientation.signs 32 18 0x869486a3a64363b26472a3726372a63276b142717451b25163b0b370437032708450a25072504250b1502150713061204310a0b5a8758475a375b075a07551745074b154b054705461726072547174514051b47054705370517021708750745072505120 box11987_14_gram27_run0_eq (box11987_14_gram27_run32_eq)

def box11987_14_gram27 : Tree 12 := .close 50 0x869486a3a64363b26472a3726372a63276b142717451b25163b0b370437032708450a25072504250b1502150713061204310a0b5a8758475a375b075a07551745074b154b054705461726072547174514051b47054705370517021708750745072505120
private theorem box11987_14_gram27_checked : box11987_14_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram27_run (by decide +kernel)

private def box11987_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram26_right.bind (run row11987Orientation.signs 10 0x512054a02170b27672858250b085a08580738750))).map Grid.toRows)
private def box11987_14_gram28_run0 : Option (Grid 12) := box11987_14_gram28_run0Rows.map Grid.ofRows
private theorem box11987_14_gram28_run0_eq : (box11987_14_gram26_right.bind (run row11987Orientation.signs 10 0x512054a02170b27672858250b085a08580738750)) = box11987_14_gram28_run0 := by decide +kernel

private theorem box11987_14_gram28_run : box11987_14_gram26_right.bind (run row11987Orientation.signs 10 0x512054a02170b27672858250b085a08580738750) = box11987_14_gram28_run0 :=
  box11987_14_gram28_run0_eq

private def box11987_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram28_run0 0 0 0 7 (102290144860561) false).map Grid.toRows)
private def box11987_14_gram28_left : Option (Grid 12) := box11987_14_gram28_leftRows.map Grid.ofRows
private theorem box11987_14_gram28_left_eq : splitChild? row11987Orientation.signs box11987_14_gram28_run0 0 0 0 7 (102290144860561) false = box11987_14_gram28_left := by decide +kernel

private def box11987_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram28_run0 0 0 0 7 (102290144860561) true).map Grid.toRows)
private def box11987_14_gram28_right : Option (Grid 12) := box11987_14_gram28_rightRows.map Grid.ofRows
private theorem box11987_14_gram28_right_eq : splitChild? row11987Orientation.signs box11987_14_gram28_run0 0 0 0 7 (102290144860561) true = box11987_14_gram28_right := by decide +kernel

private def box11987_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram28_left.bind (run row11987Orientation.signs 32 0x80b6b08686946074b05460b26472865276b165b1b4517451b25184a0b170b850845042506120a0b7b276b0755174b154b05476b2617260725471427140717451b470547051702170745072507130))).map Grid.toRows)
private def box11987_14_gram29_run0 : Option (Grid 12) := box11987_14_gram29_run0Rows.map Grid.ofRows
private theorem box11987_14_gram29_run0_eq : (box11987_14_gram28_left.bind (run row11987Orientation.signs 32 0x80b6b08686946074b05460b26472865276b165b1b4517451b25184a0b170b850845042506120a0b7b276b0755174b154b05476b2617260725471427140717451b470547051702170745072507130)) = box11987_14_gram29_run0 := by decide +kernel

private def box11987_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram29_run0.bind (run row11987Orientation.signs 7 0x80b6b08686946074b05460b26472))).map Grid.toRows)
private def box11987_14_gram29_run32 : Option (Grid 12) := box11987_14_gram29_run32Rows.map Grid.ofRows
private theorem box11987_14_gram29_run32_eq : (box11987_14_gram29_run0.bind (run row11987Orientation.signs 7 0x80b6b08686946074b05460b26472)) = box11987_14_gram29_run32 := by decide +kernel

private theorem box11987_14_gram29_run : box11987_14_gram28_left.bind (run row11987Orientation.signs 39 0x80b6b08686946074b05460b26472865276b165b1b4517451b25184a0b170b850845042506120a0b7b276b0755174b154b05476b2617260725471427140717451b470547051702170745072507130) = box11987_14_gram29_run32 :=
  run_from_eq row11987Orientation.signs 32 7 0x80b6b08686946074b05460b26472865276b165b1b4517451b25184a0b170b850845042506120a0b7b276b0755174b154b05476b2617260725471427140717451b470547051702170745072507130 box11987_14_gram29_run0_eq (box11987_14_gram29_run32_eq)

def box11987_14_gram29 : Tree 12 := .close 39 0x80b6b08686946074b05460b26472865276b165b1b4517451b25184a0b170b850845042506120a0b7b276b0755174b154b05476b2617260725471427140717451b470547051702170745072507130
private theorem box11987_14_gram29_checked : box11987_14_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram29_run (by decide +kernel)

private def box11987_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram28_right.bind (run row11987Orientation.signs 30 0x504240717421429892b6b985924395803270b28593849084427184a054a0437084508250431095a8a0b7b875a875b075a07590a48073407187507130))).map Grid.toRows)
private def box11987_14_gram30_run0 : Option (Grid 12) := box11987_14_gram30_run0Rows.map Grid.ofRows
private theorem box11987_14_gram30_run0_eq : (box11987_14_gram28_right.bind (run row11987Orientation.signs 30 0x504240717421429892b6b985924395803270b28593849084427184a054a0437084508250431095a8a0b7b875a875b075a07590a48073407187507130)) = box11987_14_gram30_run0 := by decide +kernel

private theorem box11987_14_gram30_run : box11987_14_gram28_right.bind (run row11987Orientation.signs 30 0x504240717421429892b6b985924395803270b28593849084427184a054a0437084508250431095a8a0b7b875a875b075a07590a48073407187507130) = box11987_14_gram30_run0 :=
  box11987_14_gram30_run0_eq

def box11987_14_gram30 : Tree 12 := .close 30 0x504240717421429892b6b985924395803270b28593849084427184a054a0437084508250431095a8a0b7b875a875b075a07590a48073407187507130
private theorem box11987_14_gram30_checked : box11987_14_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram30_run (by decide +kernel)

def box11987_14_gram28 : Tree 12 := .split 10 0x512054a02170b27672858250b085a08580738750 0 7 (102290144860561) box11987_14_gram29 box11987_14_gram30
private theorem box11987_14_gram28_checked : box11987_14_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram28_run box11987_14_gram28_left_eq box11987_14_gram28_right_eq box11987_14_gram29_checked box11987_14_gram30_checked

def box11987_14_gram26 : Tree 12 := .split 10 0xb1758254517454a0a07442714071847021707130 0 5 (81973658304862) box11987_14_gram27 box11987_14_gram28
private theorem box11987_14_gram26_checked : box11987_14_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram26_run box11987_14_gram26_left_eq box11987_14_gram26_right_eq box11987_14_gram27_checked box11987_14_gram28_checked

private def box11987_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram25_right.bind (run row11987Orientation.signs 25 0x21306120321076b2427121303210b285825021304310b276b8758273b1738073617260724071327021708750723071307620))).map Grid.toRows)
private def box11987_14_gram31_run0 : Option (Grid 12) := box11987_14_gram31_run0Rows.map Grid.ofRows
private theorem box11987_14_gram31_run0_eq : (box11987_14_gram25_right.bind (run row11987Orientation.signs 25 0x21306120321076b2427121303210b285825021304310b276b8758273b1738073617260724071327021708750723071307620)) = box11987_14_gram31_run0 := by decide +kernel

private theorem box11987_14_gram31_run : box11987_14_gram25_right.bind (run row11987Orientation.signs 25 0x21306120321076b2427121303210b285825021304310b276b8758273b1738073617260724071327021708750723071307620) = box11987_14_gram31_run0 :=
  box11987_14_gram31_run0_eq

private def box11987_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram31_run0 0 0 0 5 (81973658304862) false).map Grid.toRows)
private def box11987_14_gram31_left : Option (Grid 12) := box11987_14_gram31_leftRows.map Grid.ofRows
private theorem box11987_14_gram31_left_eq : splitChild? row11987Orientation.signs box11987_14_gram31_run0 0 0 0 5 (81973658304862) false = box11987_14_gram31_left := by decide +kernel

private def box11987_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram31_run0 0 0 0 5 (81973658304862) true).map Grid.toRows)
private def box11987_14_gram31_right : Option (Grid 12) := box11987_14_gram31_rightRows.map Grid.ofRows
private theorem box11987_14_gram31_right_eq : splitChild? row11987Orientation.signs box11987_14_gram31_run0 0 0 0 5 (81973658304862) true = box11987_14_gram31_right := by decide +kernel

private def box11987_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram31_left.bind (run row11987Orientation.signs 18 0xb27676b1b154b451b375b1755174b154b45154a0a25064205310a0b7b175b07542505120))).map Grid.toRows)
private def box11987_14_gram32_run0 : Option (Grid 12) := box11987_14_gram32_run0Rows.map Grid.ofRows
private theorem box11987_14_gram32_run0_eq : (box11987_14_gram31_left.bind (run row11987Orientation.signs 18 0xb27676b1b154b451b375b1755174b154b45154a0a25064205310a0b7b175b07542505120)) = box11987_14_gram32_run0 := by decide +kernel

private theorem box11987_14_gram32_run : box11987_14_gram31_left.bind (run row11987Orientation.signs 18 0xb27676b1b154b451b375b1755174b154b45154a0a25064205310a0b7b175b07542505120) = box11987_14_gram32_run0 :=
  box11987_14_gram32_run0_eq

private def box11987_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram32_run0 0 0 0 7 (112993625788237) false).map Grid.toRows)
private def box11987_14_gram32_left : Option (Grid 12) := box11987_14_gram32_leftRows.map Grid.ofRows
private theorem box11987_14_gram32_left_eq : splitChild? row11987Orientation.signs box11987_14_gram32_run0 0 0 0 7 (112993625788237) false = box11987_14_gram32_left := by decide +kernel

private def box11987_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram32_run0 0 0 0 7 (112993625788237) true).map Grid.toRows)
private def box11987_14_gram32_right : Option (Grid 12) := box11987_14_gram32_rightRows.map Grid.ofRows
private theorem box11987_14_gram32_right_eq : splitChild? row11987Orientation.signs box11987_14_gram32_run0 0 0 0 7 (112993625788237) true = box11987_14_gram32_right := by decide +kernel

private def box11987_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram32_left.bind (run row11987Orientation.signs 32 0xb086b87586946074807364728652605276b165b142717451405184a054a0b170b850875084508250425021303210a0b7a875b07561745174b154b054b0738073617276b154714071b4517451547051702170875074507130))).map Grid.toRows)
private def box11987_14_gram33_run0 : Option (Grid 12) := box11987_14_gram33_run0Rows.map Grid.ofRows
private theorem box11987_14_gram33_run0_eq : (box11987_14_gram32_left.bind (run row11987Orientation.signs 32 0xb086b87586946074807364728652605276b165b142717451405184a054a0b170b850875084508250425021303210a0b7a875b07561745174b154b054b0738073617276b154714071b4517451547051702170875074507130)) = box11987_14_gram33_run0 := by decide +kernel

private def box11987_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram33_run0.bind (run row11987Orientation.signs 12 0xb086b87586946074807364728652605276b165b142717451))).map Grid.toRows)
private def box11987_14_gram33_run32 : Option (Grid 12) := box11987_14_gram33_run32Rows.map Grid.ofRows
private theorem box11987_14_gram33_run32_eq : (box11987_14_gram33_run0.bind (run row11987Orientation.signs 12 0xb086b87586946074807364728652605276b165b142717451)) = box11987_14_gram33_run32 := by decide +kernel

private theorem box11987_14_gram33_run : box11987_14_gram32_left.bind (run row11987Orientation.signs 44 0xb086b87586946074807364728652605276b165b142717451405184a054a0b170b850875084508250425021303210a0b7a875b07561745174b154b054b0738073617276b154714071b4517451547051702170875074507130) = box11987_14_gram33_run32 :=
  run_from_eq row11987Orientation.signs 32 12 0xb086b87586946074807364728652605276b165b142717451405184a054a0b170b850875084508250425021303210a0b7a875b07561745174b154b054b0738073617276b154714071b4517451547051702170875074507130 box11987_14_gram33_run0_eq (box11987_14_gram33_run32_eq)

def box11987_14_gram33 : Tree 12 := .close 44 0xb086b87586946074807364728652605276b165b142717451405184a054a0b170b850875084508250425021303210a0b7a875b07561745174b154b054b0738073617276b154714071b4517451547051702170875074507130
private theorem box11987_14_gram33_checked : box11987_14_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram33_run (by decide +kernel)

private def box11987_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram32_right.bind (run row11987Orientation.signs 32 0x605265b161b860b851b7b18686946174517486a36472a3726372b1726172b072a63276b1427184a054a0b17081708450a25042507430213043103210a0b7b276b875a275b075a075617480736472a3726372b172617276b142714031437032702170875072307130))).map Grid.toRows)
private def box11987_14_gram34_run0 : Option (Grid 12) := box11987_14_gram34_run0Rows.map Grid.ofRows
private theorem box11987_14_gram34_run0_eq : (box11987_14_gram32_right.bind (run row11987Orientation.signs 32 0x605265b161b860b851b7b18686946174517486a36472a3726372b1726172b072a63276b1427184a054a0b17081708450a25042507430213043103210a0b7b276b875a275b075a075617480736472a3726372b172617276b142714031437032702170875072307130)) = box11987_14_gram34_run0 := by decide +kernel

private def box11987_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram34_run0.bind (run row11987Orientation.signs 20 0x605265b161b860b851b7b18686946174517486a36472a3726372b1726172b072a63276b1427184a0))).map Grid.toRows)
private def box11987_14_gram34_run32 : Option (Grid 12) := box11987_14_gram34_run32Rows.map Grid.ofRows
private theorem box11987_14_gram34_run32_eq : (box11987_14_gram34_run0.bind (run row11987Orientation.signs 20 0x605265b161b860b851b7b18686946174517486a36472a3726372b1726172b072a63276b1427184a0)) = box11987_14_gram34_run32 := by decide +kernel

private theorem box11987_14_gram34_run : box11987_14_gram32_right.bind (run row11987Orientation.signs 52 0x605265b161b860b851b7b18686946174517486a36472a3726372b1726172b072a63276b1427184a054a0b17081708450a25042507430213043103210a0b7b276b875a275b075a075617480736472a3726372b172617276b142714031437032702170875072307130) = box11987_14_gram34_run32 :=
  run_from_eq row11987Orientation.signs 32 20 0x605265b161b860b851b7b18686946174517486a36472a3726372b1726172b072a63276b1427184a054a0b17081708450a25042507430213043103210a0b7b276b875a275b075a075617480736472a3726372b172617276b142714031437032702170875072307130 box11987_14_gram34_run0_eq (box11987_14_gram34_run32_eq)

def box11987_14_gram34 : Tree 12 := .close 52 0x605265b161b860b851b7b18686946174517486a36472a3726372b1726172b072a63276b1427184a054a0b17081708450a25042507430213043103210a0b7b276b875a275b075a075617480736472a3726372b172617276b142714031437032702170875072307130
private theorem box11987_14_gram34_checked : box11987_14_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram34_run (by decide +kernel)

def box11987_14_gram32 : Tree 12 := .split 18 0xb27676b1b154b451b375b1755174b154b45154a0a25064205310a0b7b175b07542505120 0 7 (112993625788237) box11987_14_gram33 box11987_14_gram34
private theorem box11987_14_gram32_checked : box11987_14_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram32_run box11987_14_gram32_left_eq box11987_14_gram32_right_eq box11987_14_gram33_checked box11987_14_gram34_checked

private def box11987_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram31_right.bind (run row11987Orientation.signs 32 0xb08686b560b5869486a365a363b2647276b165206320a6b860b8a6b7b27686946174647263726172607276b1b28561746472a372617276b184a0b370b1708450a250825064205310a0b7b085a085b875a875b0758073517087504250))).map Grid.toRows)
private def box11987_14_gram35_run0 : Option (Grid 12) := box11987_14_gram35_run0Rows.map Grid.ofRows
private theorem box11987_14_gram35_run0_eq : (box11987_14_gram31_right.bind (run row11987Orientation.signs 32 0xb08686b560b5869486a365a363b2647276b165206320a6b860b8a6b7b27686946174647263726172607276b1b28561746472a372617276b184a0b370b1708450a250825064205310a0b7b085a085b875a875b0758073517087504250)) = box11987_14_gram35_run0 := by decide +kernel

private def box11987_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram35_run0.bind (run row11987Orientation.signs 14 0xb08686b560b5869486a365a363b2647276b165206320a6b860b8a6b7))).map Grid.toRows)
private def box11987_14_gram35_run32 : Option (Grid 12) := box11987_14_gram35_run32Rows.map Grid.ofRows
private theorem box11987_14_gram35_run32_eq : (box11987_14_gram35_run0.bind (run row11987Orientation.signs 14 0xb08686b560b5869486a365a363b2647276b165206320a6b860b8a6b7)) = box11987_14_gram35_run32 := by decide +kernel

private theorem box11987_14_gram35_run : box11987_14_gram31_right.bind (run row11987Orientation.signs 46 0xb08686b560b5869486a365a363b2647276b165206320a6b860b8a6b7b27686946174647263726172607276b1b28561746472a372617276b184a0b370b1708450a250825064205310a0b7b085a085b875a875b0758073517087504250) = box11987_14_gram35_run32 :=
  run_from_eq row11987Orientation.signs 32 14 0xb08686b560b5869486a365a363b2647276b165206320a6b860b8a6b7b27686946174647263726172607276b1b28561746472a372617276b184a0b370b1708450a250825064205310a0b7b085a085b875a875b0758073517087504250 box11987_14_gram35_run0_eq (box11987_14_gram35_run32_eq)

def box11987_14_gram35 : Tree 12 := .close 46 0xb08686b560b5869486a365a363b2647276b165206320a6b860b8a6b7b27686946174647263726172607276b1b28561746472a372617276b184a0b370b1708450a250825064205310a0b7b085a085b875a875b0758073517087504250
private theorem box11987_14_gram35_checked : box11987_14_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram35_run (by decide +kernel)

def box11987_14_gram31 : Tree 12 := .split 25 0x21306120321076b2427121303210b285825021304310b276b8758273b1738073617260724071327021708750723071307620 0 5 (81973658304862) box11987_14_gram32 box11987_14_gram35
private theorem box11987_14_gram31_checked : box11987_14_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram31_run box11987_14_gram31_left_eq box11987_14_gram31_right_eq box11987_14_gram32_checked box11987_14_gram35_checked

def box11987_14_gram25 : Tree 12 := .split 5 0xb3755310b075517454a0 0 7 (107641885324399) box11987_14_gram26 box11987_14_gram31
private theorem box11987_14_gram25_checked : box11987_14_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram25_run box11987_14_gram25_left_eq box11987_14_gram25_right_eq box11987_14_gram26_checked box11987_14_gram31_checked

private def box11987_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram24_right.bind (run row11987Orientation.signs 10 0x90a484a0a0b7a085b875a875b075827380738750))).map Grid.toRows)
private def box11987_14_gram36_run0 : Option (Grid 12) := box11987_14_gram36_run0Rows.map Grid.ofRows
private theorem box11987_14_gram36_run0_eq : (box11987_14_gram24_right.bind (run row11987Orientation.signs 10 0x90a484a0a0b7a085b875a875b075827380738750)) = box11987_14_gram36_run0 := by decide +kernel

private theorem box11987_14_gram36_run : box11987_14_gram24_right.bind (run row11987Orientation.signs 10 0x90a484a0a0b7a085b875a875b075827380738750) = box11987_14_gram36_run0 :=
  box11987_14_gram36_run0_eq

private def box11987_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram36_run0 0 0 0 7 (107641885324399) false).map Grid.toRows)
private def box11987_14_gram36_left : Option (Grid 12) := box11987_14_gram36_leftRows.map Grid.ofRows
private theorem box11987_14_gram36_left_eq : splitChild? row11987Orientation.signs box11987_14_gram36_run0 0 0 0 7 (107641885324399) false = box11987_14_gram36_left := by decide +kernel

private def box11987_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram36_run0 0 0 0 7 (107641885324399) true).map Grid.toRows)
private def box11987_14_gram36_right : Option (Grid 12) := box11987_14_gram36_rightRows.map Grid.ofRows
private theorem box11987_14_gram36_right_eq : splitChild? row11987Orientation.signs box11987_14_gram36_run0 0 0 0 7 (107641885324399) true = box11987_14_gram36_right := by decide +kernel

private def box11987_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram36_left.bind (run row11987Orientation.signs 18 0x905290424250429892b6b985b28592859084427184a054a0958082509084807340717130))).map Grid.toRows)
private def box11987_14_gram37_run0 : Option (Grid 12) := box11987_14_gram37_run0Rows.map Grid.ofRows
private theorem box11987_14_gram37_run0_eq : (box11987_14_gram36_left.bind (run row11987Orientation.signs 18 0x905290424250429892b6b985b28592859084427184a054a0958082509084807340717130)) = box11987_14_gram37_run0 := by decide +kernel

private theorem box11987_14_gram37_run : box11987_14_gram36_left.bind (run row11987Orientation.signs 18 0x905290424250429892b6b985b28592859084427184a054a0958082509084807340717130) = box11987_14_gram37_run0 :=
  box11987_14_gram37_run0_eq

def box11987_14_gram37 : Tree 12 := .close 18 0x905290424250429892b6b985b28592859084427184a054a0958082509084807340717130
private theorem box11987_14_gram37_checked : box11987_14_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram37_run (by decide +kernel)

private def box11987_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram36_right.bind (run row11987Orientation.signs 32 0xb962b981927197a081a02150a140b1307130513097b8b3a870a8a3875387a087508792b672b681b570b5b285b085b875a875b075918490848273807340713270b17081705170875072307130))).map Grid.toRows)
private def box11987_14_gram38_run0 : Option (Grid 12) := box11987_14_gram38_run0Rows.map Grid.ofRows
private theorem box11987_14_gram38_run0_eq : (box11987_14_gram36_right.bind (run row11987Orientation.signs 32 0xb962b981927197a081a02150a140b1307130513097b8b3a870a8a3875387a087508792b672b681b570b5b285b085b875a875b075918490848273807340713270b17081705170875072307130)) = box11987_14_gram38_run0 := by decide +kernel

private def box11987_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram38_run0.bind (run row11987Orientation.signs 6 0xb962b981927197a081a02150))).map Grid.toRows)
private def box11987_14_gram38_run32 : Option (Grid 12) := box11987_14_gram38_run32Rows.map Grid.ofRows
private theorem box11987_14_gram38_run32_eq : (box11987_14_gram38_run0.bind (run row11987Orientation.signs 6 0xb962b981927197a081a02150)) = box11987_14_gram38_run32 := by decide +kernel

private theorem box11987_14_gram38_run : box11987_14_gram36_right.bind (run row11987Orientation.signs 38 0xb962b981927197a081a02150a140b1307130513097b8b3a870a8a3875387a087508792b672b681b570b5b285b085b875a875b075918490848273807340713270b17081705170875072307130) = box11987_14_gram38_run32 :=
  run_from_eq row11987Orientation.signs 32 6 0xb962b981927197a081a02150a140b1307130513097b8b3a870a8a3875387a087508792b672b681b570b5b285b085b875a875b075918490848273807340713270b17081705170875072307130 box11987_14_gram38_run0_eq (box11987_14_gram38_run32_eq)

def box11987_14_gram38 : Tree 12 := .close 38 0xb962b981927197a081a02150a140b1307130513097b8b3a870a8a3875387a087508792b672b681b570b5b285b085b875a875b075918490848273807340713270b17081705170875072307130
private theorem box11987_14_gram38_checked : box11987_14_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram38_run (by decide +kernel)

def box11987_14_gram36 : Tree 12 := .split 10 0x90a484a0a0b7a085b875a875b075827380738750 0 7 (107641885324399) box11987_14_gram37 box11987_14_gram38
private theorem box11987_14_gram36_checked : box11987_14_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram36_run box11987_14_gram36_left_eq box11987_14_gram36_right_eq box11987_14_gram37_checked box11987_14_gram38_checked

def box11987_14_gram24 : Tree 12 := .split 8 0xa0748073407132705170875072307130 0 5 (92612717514093) box11987_14_gram25 box11987_14_gram36
private theorem box11987_14_gram24_checked : box11987_14_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram24_run box11987_14_gram24_left_eq box11987_14_gram24_right_eq box11987_14_gram25_checked box11987_14_gram36_checked

def box11987_14_gram14 : Tree 12 := .split 1 0xa085 0 7 (96938404396724) box11987_14_gram15 box11987_14_gram24
private theorem box11987_14_gram14_checked : box11987_14_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram14_run box11987_14_gram14_left_eq box11987_14_gram14_right_eq box11987_14_gram15_checked box11987_14_gram24_checked

def box11987_14_gram10 : Tree 12 := .split 5 0x42102130407132707130 0 5 (71334599095632) box11987_14_gram11 box11987_14_gram14
theorem box11987_14_gram10_checked : box11987_14_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram10_run box11987_14_gram10_left_eq box11987_14_gram10_right_eq box11987_14_gram11_checked box11987_14_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
