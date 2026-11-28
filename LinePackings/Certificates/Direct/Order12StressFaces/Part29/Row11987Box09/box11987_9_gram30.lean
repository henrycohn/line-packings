module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box09.Bounds

/-! # Gram checks for row 11987 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram0_right.bind (run row11987Orientation.signs 7 0x70a5b085a085b875b07560528750))).map Grid.toRows)
private def box11987_9_gram30_run0 : Option (Grid 12) := box11987_9_gram30_run0Rows.map Grid.ofRows
private theorem box11987_9_gram30_run0_eq : (box11987_9_gram0_right.bind (run row11987Orientation.signs 7 0x70a5b085a085b875b07560528750)) = box11987_9_gram30_run0 := by decide +kernel

private theorem box11987_9_gram30_run : box11987_9_gram0_right.bind (run row11987Orientation.signs 7 0x70a5b085a085b875b07560528750) = box11987_9_gram30_run0 :=
  box11987_9_gram30_run0_eq

private def box11987_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram30_run0 0 0 0 7 (73709683980664) false).map Grid.toRows)
private def box11987_9_gram30_left : Option (Grid 12) := box11987_9_gram30_leftRows.map Grid.ofRows
private theorem box11987_9_gram30_left_eq : splitChild? row11987Orientation.signs box11987_9_gram30_run0 0 0 0 7 (73709683980664) false = box11987_9_gram30_left := by decide +kernel

private def box11987_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram30_run0 0 0 0 7 (73709683980664) true).map Grid.toRows)
private def box11987_9_gram30_right : Option (Grid 12) := box11987_9_gram30_rightRows.map Grid.ofRows
private theorem box11987_9_gram30_right_eq : splitChild? row11987Orientation.signs box11987_9_gram30_run0 0 0 0 7 (73709683980664) true = box11987_9_gram30_right := by decide +kernel

private def box11987_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram30_left.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_9_gram31_run0 : Option (Grid 12) := box11987_9_gram31_run0Rows.map Grid.ofRows
private theorem box11987_9_gram31_run0_eq : (box11987_9_gram30_left.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_9_gram31_run0 := by decide +kernel

private theorem box11987_9_gram31_run : box11987_9_gram30_left.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_9_gram31_run0 :=
  box11987_9_gram31_run0_eq

private def box11987_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram31_run0 0 0 0 5 (148411165098400) false).map Grid.toRows)
private def box11987_9_gram31_left : Option (Grid 12) := box11987_9_gram31_leftRows.map Grid.ofRows
private theorem box11987_9_gram31_left_eq : splitChild? row11987Orientation.signs box11987_9_gram31_run0 0 0 0 5 (148411165098400) false = box11987_9_gram31_left := by decide +kernel

private def box11987_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram31_run0 0 0 0 5 (148411165098400) true).map Grid.toRows)
private def box11987_9_gram31_right : Option (Grid 12) := box11987_9_gram31_rightRows.map Grid.ofRows
private theorem box11987_9_gram31_right_eq : splitChild? row11987Orientation.signs box11987_9_gram31_run0 0 0 0 5 (148411165098400) true = box11987_9_gram31_right := by decide +kernel

private theorem box11987_9_gram32_run : box11987_9_gram31_left.bind (run row11987Orientation.signs 0 0x0) = box11987_9_gram31_left :=
  run_from_zero row11987Orientation.signs 0 box11987_9_gram31_left

private def box11987_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram31_left 0 0 0 7 (50642289966380) false).map Grid.toRows)
private def box11987_9_gram32_left : Option (Grid 12) := box11987_9_gram32_leftRows.map Grid.ofRows
private theorem box11987_9_gram32_left_eq : splitChild? row11987Orientation.signs box11987_9_gram31_left 0 0 0 7 (50642289966380) false = box11987_9_gram32_left := by decide +kernel

private def box11987_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram31_left 0 0 0 7 (50642289966380) true).map Grid.toRows)
private def box11987_9_gram32_right : Option (Grid 12) := box11987_9_gram32_rightRows.map Grid.ofRows
private theorem box11987_9_gram32_right_eq : splitChild? row11987Orientation.signs box11987_9_gram31_left 0 0 0 7 (50642289966380) true = box11987_9_gram32_right := by decide +kernel

private def box11987_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram32_left.bind (run row11987Orientation.signs 6 0x514054ba53a840715480b470))).map Grid.toRows)
private def box11987_9_gram33_run0 : Option (Grid 12) := box11987_9_gram33_run0Rows.map Grid.ofRows
private theorem box11987_9_gram33_run0_eq : (box11987_9_gram32_left.bind (run row11987Orientation.signs 6 0x514054ba53a840715480b470)) = box11987_9_gram33_run0 := by decide +kernel

private theorem box11987_9_gram33_run : box11987_9_gram32_left.bind (run row11987Orientation.signs 6 0x514054ba53a840715480b470) = box11987_9_gram33_run0 :=
  box11987_9_gram33_run0_eq

private def box11987_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram33_run0 0 0 0 5 (130914170158302) false).map Grid.toRows)
private def box11987_9_gram33_left : Option (Grid 12) := box11987_9_gram33_leftRows.map Grid.ofRows
private theorem box11987_9_gram33_left_eq : splitChild? row11987Orientation.signs box11987_9_gram33_run0 0 0 0 5 (130914170158302) false = box11987_9_gram33_left := by decide +kernel

private def box11987_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram33_run0 0 0 0 5 (130914170158302) true).map Grid.toRows)
private def box11987_9_gram33_right : Option (Grid 12) := box11987_9_gram33_rightRows.map Grid.ofRows
private theorem box11987_9_gram33_right_eq : splitChild? row11987Orientation.signs box11987_9_gram33_run0 0 0 0 5 (130914170158302) true = box11987_9_gram33_right := by decide +kernel

private def box11987_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram33_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450))).map Grid.toRows)
private def box11987_9_gram34_run0 : Option (Grid 12) := box11987_9_gram34_run0Rows.map Grid.ofRows
private theorem box11987_9_gram34_run0_eq : (box11987_9_gram33_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450)) = box11987_9_gram34_run0 := by decide +kernel

private theorem box11987_9_gram34_run : box11987_9_gram33_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450) = box11987_9_gram34_run0 :=
  box11987_9_gram34_run0_eq

def box11987_9_gram34 : Tree 12 := .close 7 0x4310437540755374547043707450
private theorem box11987_9_gram34_checked : box11987_9_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram34_run (by decide +kernel)

private def box11987_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram33_right.bind (run row11987Orientation.signs 32 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254b054a183718360b24071b25176b0b48084706470b370427081702170b8508450825053408730b130612074ba54ba51b853a8a3b7b27681b580b57285b875a875b375517460748254b154b0547183518376b0b480548084704270b1708170b8508450825053408730813053a880b5b085a8755174b05460525480b47084708750))).map Grid.toRows)
private def box11987_9_gram35_run0 : Option (Grid 12) := box11987_9_gram35_run0Rows.map Grid.ofRows
private theorem box11987_9_gram35_run0_eq : (box11987_9_gram33_right.bind (run row11987Orientation.signs 32 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254b054a183718360b24071b25176b0b48084706470b370427081702170b8508450825053408730b130612074ba54ba51b853a8a3b7b27681b580b57285b875a875b375517460748254b154b0547183518376b0b480548084704270b1708170b8508450825053408730813053a880b5b085a8755174b05460525480b47084708750)) = box11987_9_gram35_run0 := by decide +kernel

private def box11987_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram35_run0.bind (run row11987Orientation.signs 32 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254b054a183718360b24071b25176b0b48084706470b370427081702170b8508450825053408730b130612074ba54ba51b853a8a3b7b27681b580b57285b875a875))).map Grid.toRows)
private def box11987_9_gram35_run32 : Option (Grid 12) := box11987_9_gram35_run32Rows.map Grid.ofRows
private theorem box11987_9_gram35_run32_eq : (box11987_9_gram35_run0.bind (run row11987Orientation.signs 32 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254b054a183718360b24071b25176b0b48084706470b370427081702170b8508450825053408730b130612074ba54ba51b853a8a3b7b27681b580b57285b875a875)) = box11987_9_gram35_run32 := by decide +kernel

private def box11987_9_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram35_run32.bind (run row11987Orientation.signs 32 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254))).map Grid.toRows)
private def box11987_9_gram35_run64 : Option (Grid 12) := box11987_9_gram35_run64Rows.map Grid.ofRows
private theorem box11987_9_gram35_run64_eq : (box11987_9_gram35_run32.bind (run row11987Orientation.signs 32 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254)) = box11987_9_gram35_run64 := by decide +kernel

private def box11987_9_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram35_run64.bind (run row11987Orientation.signs 6 0x21b6b18681b5b1a486946174))).map Grid.toRows)
private def box11987_9_gram35_run96 : Option (Grid 12) := box11987_9_gram35_run96Rows.map Grid.ofRows
private theorem box11987_9_gram35_run96_eq : (box11987_9_gram35_run64.bind (run row11987Orientation.signs 6 0x21b6b18681b5b1a486946174)) = box11987_9_gram35_run96 := by decide +kernel

private theorem box11987_9_gram35_run : box11987_9_gram33_right.bind (run row11987Orientation.signs 102 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254b054a183718360b24071b25176b0b48084706470b370427081702170b8508450825053408730b130612074ba54ba51b853a8a3b7b27681b580b57285b875a875b375517460748254b154b0547183518376b0b480548084704270b1708170b8508450825053408730813053a880b5b085a8755174b05460525480b47084708750) = box11987_9_gram35_run96 :=
  run_from_eq row11987Orientation.signs 32 70 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254b054a183718360b24071b25176b0b48084706470b370427081702170b8508450825053408730b130612074ba54ba51b853a8a3b7b27681b580b57285b875a875b375517460748254b154b0547183518376b0b480548084704270b1708170b8508450825053408730813053a880b5b085a8755174b05460525480b47084708750 box11987_9_gram35_run0_eq (run_from_eq row11987Orientation.signs 32 38 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254b054a183718360b24071b25176b0b48084706470b370427081702170b8508450825053408730b130612074ba54ba51b853a8a3b7b27681b580b57285b875a875 box11987_9_gram35_run32_eq (run_from_eq row11987Orientation.signs 32 6 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254 box11987_9_gram35_run64_eq (box11987_9_gram35_run96_eq)))

def box11987_9_gram35 : Tree 12 := .close 102 0x21b6b18681b5b1a4869461745174a183718361b2b25186b076b0b480548084706470817061702170b8508450b13074ba51b860b8a3b7b27681b580b57285b875a875b375b1a4869451748254b054a183718360b24071b25176b0b48084706470b370427081702170b8508450825053408730b130612074ba54ba51b853a8a3b7b27681b580b57285b875a875b375517460748254b154b0547183518376b0b480548084704270b1708170b8508450825053408730813053a880b5b085a8755174b05460525480b47084708750
private theorem box11987_9_gram35_checked : box11987_9_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram35_run (by decide +kernel)

def box11987_9_gram33 : Tree 12 := .split 6 0x514054ba53a840715480b470 0 5 (130914170158302) box11987_9_gram34 box11987_9_gram35
private theorem box11987_9_gram33_checked : box11987_9_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram33_run box11987_9_gram33_left_eq box11987_9_gram33_right_eq box11987_9_gram34_checked box11987_9_gram35_checked

private def box11987_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram32_right.bind (run row11987Orientation.signs 15 0xb17053a8b276b1a45174b0545480b4708470a18360724071817051707130))).map Grid.toRows)
private def box11987_9_gram36_run0 : Option (Grid 12) := box11987_9_gram36_run0Rows.map Grid.ofRows
private theorem box11987_9_gram36_run0_eq : (box11987_9_gram32_right.bind (run row11987Orientation.signs 15 0xb17053a8b276b1a45174b0545480b4708470a18360724071817051707130)) = box11987_9_gram36_run0 := by decide +kernel

private theorem box11987_9_gram36_run : box11987_9_gram32_right.bind (run row11987Orientation.signs 15 0xb17053a8b276b1a45174b0545480b4708470a18360724071817051707130) = box11987_9_gram36_run0 :=
  box11987_9_gram36_run0_eq

private def box11987_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram36_run0 0 0 0 5 (130914170158302) false).map Grid.toRows)
private def box11987_9_gram36_left : Option (Grid 12) := box11987_9_gram36_leftRows.map Grid.ofRows
private theorem box11987_9_gram36_left_eq : splitChild? row11987Orientation.signs box11987_9_gram36_run0 0 0 0 5 (130914170158302) false = box11987_9_gram36_left := by decide +kernel

private def box11987_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram36_run0 0 0 0 5 (130914170158302) true).map Grid.toRows)
private def box11987_9_gram36_right : Option (Grid 12) := box11987_9_gram36_rightRows.map Grid.ofRows
private theorem box11987_9_gram36_right_eq : splitChild? row11987Orientation.signs box11987_9_gram36_run0 0 0 0 5 (130914170158302) true = box11987_9_gram36_right := by decide +kernel

private def box11987_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram36_left.bind (run row11987Orientation.signs 19 0x76b2b850b250b27687b5b05476b254bab27680b5b05476b2b850b450b25054bab054b45054ba))).map Grid.toRows)
private def box11987_9_gram37_run0 : Option (Grid 12) := box11987_9_gram37_run0Rows.map Grid.ofRows
private theorem box11987_9_gram37_run0_eq : (box11987_9_gram36_left.bind (run row11987Orientation.signs 19 0x76b2b850b250b27687b5b05476b254bab27680b5b05476b2b850b450b25054bab054b45054ba)) = box11987_9_gram37_run0 := by decide +kernel

private theorem box11987_9_gram37_run : box11987_9_gram36_left.bind (run row11987Orientation.signs 19 0x76b2b850b250b27687b5b05476b254bab27680b5b05476b2b850b450b25054bab054b45054ba) = box11987_9_gram37_run0 :=
  box11987_9_gram37_run0_eq

private def box11987_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram37_run0 0 0 0 7 (62175986973522) false).map Grid.toRows)
private def box11987_9_gram37_left : Option (Grid 12) := box11987_9_gram37_leftRows.map Grid.ofRows
private theorem box11987_9_gram37_left_eq : splitChild? row11987Orientation.signs box11987_9_gram37_run0 0 0 0 7 (62175986973522) false = box11987_9_gram37_left := by decide +kernel

private def box11987_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram37_run0 0 0 0 7 (62175986973522) true).map Grid.toRows)
private def box11987_9_gram37_right : Option (Grid 12) := box11987_9_gram37_rightRows.map Grid.ofRows
private theorem box11987_9_gram37_right_eq : splitChild? row11987Orientation.signs box11987_9_gram37_run0 0 0 0 7 (62175986973522) true = box11987_9_gram37_right := by decide +kernel

private def box11987_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram37_left.bind (run row11987Orientation.signs 29 0x7054745240525042407154704270745072507240713042b6b4a5b285407550748254705442714071823184706470547081702170745072507130))).map Grid.toRows)
private def box11987_9_gram38_run0 : Option (Grid 12) := box11987_9_gram38_run0Rows.map Grid.ofRows
private theorem box11987_9_gram38_run0_eq : (box11987_9_gram37_left.bind (run row11987Orientation.signs 29 0x7054745240525042407154704270745072507240713042b6b4a5b285407550748254705442714071823184706470547081702170745072507130)) = box11987_9_gram38_run0 := by decide +kernel

private theorem box11987_9_gram38_run : box11987_9_gram37_left.bind (run row11987Orientation.signs 29 0x7054745240525042407154704270745072507240713042b6b4a5b285407550748254705442714071823184706470547081702170745072507130) = box11987_9_gram38_run0 :=
  box11987_9_gram38_run0_eq

def box11987_9_gram38 : Tree 12 := .close 29 0x7054745240525042407154704270745072507240713042b6b4a5b285407550748254705442714071823184706470547081702170745072507130
private theorem box11987_9_gram38_checked : box11987_9_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram38_run (by decide +kernel)

private def box11987_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram37_right.bind (run row11987Orientation.signs 32 0xb296b985b285928582544271958084702170b850825095a880b57285a87590848254b0544271407174a05480b470847021708450825090a4a0748073407187507130))).map Grid.toRows)
private def box11987_9_gram39_run0 : Option (Grid 12) := box11987_9_gram39_run0Rows.map Grid.ofRows
private theorem box11987_9_gram39_run0_eq : (box11987_9_gram37_right.bind (run row11987Orientation.signs 32 0xb296b985b285928582544271958084702170b850825095a880b57285a87590848254b0544271407174a05480b470847021708450825090a4a0748073407187507130)) = box11987_9_gram39_run0 := by decide +kernel

private def box11987_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram39_run0.bind (run row11987Orientation.signs 1 0xb296))).map Grid.toRows)
private def box11987_9_gram39_run32 : Option (Grid 12) := box11987_9_gram39_run32Rows.map Grid.ofRows
private theorem box11987_9_gram39_run32_eq : (box11987_9_gram39_run0.bind (run row11987Orientation.signs 1 0xb296)) = box11987_9_gram39_run32 := by decide +kernel

private theorem box11987_9_gram39_run : box11987_9_gram37_right.bind (run row11987Orientation.signs 33 0xb296b985b285928582544271958084702170b850825095a880b57285a87590848254b0544271407174a05480b470847021708450825090a4a0748073407187507130) = box11987_9_gram39_run32 :=
  run_from_eq row11987Orientation.signs 32 1 0xb296b985b285928582544271958084702170b850825095a880b57285a87590848254b0544271407174a05480b470847021708450825090a4a0748073407187507130 box11987_9_gram39_run0_eq (box11987_9_gram39_run32_eq)

def box11987_9_gram39 : Tree 12 := .close 33 0xb296b985b285928582544271958084702170b850825095a880b57285a87590848254b0544271407174a05480b470847021708450825090a4a0748073407187507130
private theorem box11987_9_gram39_checked : box11987_9_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram39_run (by decide +kernel)

def box11987_9_gram37 : Tree 12 := .split 19 0x76b2b850b250b27687b5b05476b254bab27680b5b05476b2b850b450b25054bab054b45054ba 0 7 (62175986973522) box11987_9_gram38 box11987_9_gram39
private theorem box11987_9_gram37_checked : box11987_9_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram37_run box11987_9_gram37_left_eq box11987_9_gram37_right_eq box11987_9_gram38_checked box11987_9_gram39_checked

private def box11987_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram36_right.bind (run row11987Orientation.signs 32 0x542054ba409842b690b6b27680b5b285b9a46074b05460b2407176b082b074a0b4805480847064708450b25082507130b27680b570a5b085a085b875b075a07590a476b26052b25187505130))).map Grid.toRows)
private def box11987_9_gram40_run0 : Option (Grid 12) := box11987_9_gram40_run0Rows.map Grid.ofRows
private theorem box11987_9_gram40_run0_eq : (box11987_9_gram36_right.bind (run row11987Orientation.signs 32 0x542054ba409842b690b6b27680b5b285b9a46074b05460b2407176b082b074a0b4805480847064708450b25082507130b27680b570a5b085a085b875b075a07590a476b26052b25187505130)) = box11987_9_gram40_run0 := by decide +kernel

private def box11987_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram40_run0.bind (run row11987Orientation.signs 6 0x542054ba409842b690b6b276))).map Grid.toRows)
private def box11987_9_gram40_run32 : Option (Grid 12) := box11987_9_gram40_run32Rows.map Grid.ofRows
private theorem box11987_9_gram40_run32_eq : (box11987_9_gram40_run0.bind (run row11987Orientation.signs 6 0x542054ba409842b690b6b276)) = box11987_9_gram40_run32 := by decide +kernel

private theorem box11987_9_gram40_run : box11987_9_gram36_right.bind (run row11987Orientation.signs 38 0x542054ba409842b690b6b27680b5b285b9a46074b05460b2407176b082b074a0b4805480847064708450b25082507130b27680b570a5b085a085b875b075a07590a476b26052b25187505130) = box11987_9_gram40_run32 :=
  run_from_eq row11987Orientation.signs 32 6 0x542054ba409842b690b6b27680b5b285b9a46074b05460b2407176b082b074a0b4805480847064708450b25082507130b27680b570a5b085a085b875b075a07590a476b26052b25187505130 box11987_9_gram40_run0_eq (box11987_9_gram40_run32_eq)

def box11987_9_gram40 : Tree 12 := .close 38 0x542054ba409842b690b6b27680b5b285b9a46074b05460b2407176b082b074a0b4805480847064708450b25082507130b27680b570a5b085a085b875b075a07590a476b26052b25187505130
private theorem box11987_9_gram40_checked : box11987_9_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram40_run (by decide +kernel)

def box11987_9_gram36 : Tree 12 := .split 15 0xb17053a8b276b1a45174b0545480b4708470a18360724071817051707130 0 5 (130914170158302) box11987_9_gram37 box11987_9_gram40
private theorem box11987_9_gram36_checked : box11987_9_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram36_run box11987_9_gram36_left_eq box11987_9_gram36_right_eq box11987_9_gram37_checked box11987_9_gram40_checked

def box11987_9_gram32 : Tree 12 := .split 0 0x0 0 7 (50642289966380) box11987_9_gram33 box11987_9_gram36
private theorem box11987_9_gram32_checked : box11987_9_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram32_run box11987_9_gram32_left_eq box11987_9_gram32_right_eq box11987_9_gram33_checked box11987_9_gram36_checked

private def box11987_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram31_right.bind (run row11987Orientation.signs 3 0x513053878750))).map Grid.toRows)
private def box11987_9_gram41_run0 : Option (Grid 12) := box11987_9_gram41_run0Rows.map Grid.ofRows
private theorem box11987_9_gram41_run0_eq : (box11987_9_gram31_right.bind (run row11987Orientation.signs 3 0x513053878750)) = box11987_9_gram41_run0 := by decide +kernel

private theorem box11987_9_gram41_run : box11987_9_gram31_right.bind (run row11987Orientation.signs 3 0x513053878750) = box11987_9_gram41_run0 :=
  box11987_9_gram41_run0_eq

def box11987_9_gram41 : Tree 12 := .close 3 0x513053878750
private theorem box11987_9_gram41_checked : box11987_9_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram41_run (by decide +kernel)

def box11987_9_gram31 : Tree 12 := .split 3 0x421040712170 0 5 (148411165098400) box11987_9_gram32 box11987_9_gram41
private theorem box11987_9_gram31_checked : box11987_9_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram31_run box11987_9_gram31_left_eq box11987_9_gram31_right_eq box11987_9_gram32_checked box11987_9_gram41_checked

private def box11987_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram30_right.bind (run row11987Orientation.signs 32 0x90a44071a9808470713070a5b28590a48073407182a0a980713050b8a0b770a5b07590a442a0a980a25050b895a853a8a0b770a5b875a875b07590a4a07480735072407187507130))).map Grid.toRows)
private def box11987_9_gram42_run0 : Option (Grid 12) := box11987_9_gram42_run0Rows.map Grid.ofRows
private theorem box11987_9_gram42_run0_eq : (box11987_9_gram30_right.bind (run row11987Orientation.signs 32 0x90a44071a9808470713070a5b28590a48073407182a0a980713050b8a0b770a5b07590a442a0a980a25050b895a853a8a0b770a5b875a875b07590a4a07480735072407187507130)) = box11987_9_gram42_run0 := by decide +kernel

private def box11987_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram42_run0.bind (run row11987Orientation.signs 4 0x90a44071a9808470))).map Grid.toRows)
private def box11987_9_gram42_run32 : Option (Grid 12) := box11987_9_gram42_run32Rows.map Grid.ofRows
private theorem box11987_9_gram42_run32_eq : (box11987_9_gram42_run0.bind (run row11987Orientation.signs 4 0x90a44071a9808470)) = box11987_9_gram42_run32 := by decide +kernel

private theorem box11987_9_gram42_run : box11987_9_gram30_right.bind (run row11987Orientation.signs 36 0x90a44071a9808470713070a5b28590a48073407182a0a980713050b8a0b770a5b07590a442a0a980a25050b895a853a8a0b770a5b875a875b07590a4a07480735072407187507130) = box11987_9_gram42_run32 :=
  run_from_eq row11987Orientation.signs 32 4 0x90a44071a9808470713070a5b28590a48073407182a0a980713050b8a0b770a5b07590a442a0a980a25050b895a853a8a0b770a5b875a875b07590a4a07480735072407187507130 box11987_9_gram42_run0_eq (box11987_9_gram42_run32_eq)

private def box11987_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram42_run32 0 0 0 5 (128718496500830) false).map Grid.toRows)
private def box11987_9_gram42_left : Option (Grid 12) := box11987_9_gram42_leftRows.map Grid.ofRows
private theorem box11987_9_gram42_left_eq : splitChild? row11987Orientation.signs box11987_9_gram42_run32 0 0 0 5 (128718496500830) false = box11987_9_gram42_left := by decide +kernel

private def box11987_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram42_run32 0 0 0 5 (128718496500830) true).map Grid.toRows)
private def box11987_9_gram42_right : Option (Grid 12) := box11987_9_gram42_rightRows.map Grid.ofRows
private theorem box11987_9_gram42_right_eq : splitChild? row11987Orientation.signs box11987_9_gram42_run32 0 0 0 5 (128718496500830) true = box11987_9_gram42_right := by decide +kernel

private def box11987_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram42_left.bind (run row11987Orientation.signs 26 0x9240429892b690b6b9859285908460b26072407195804250713084bab27670a5b2857285b075908476b254a0b4808450b2508250))).map Grid.toRows)
private def box11987_9_gram43_run0 : Option (Grid 12) := box11987_9_gram43_run0Rows.map Grid.ofRows
private theorem box11987_9_gram43_run0_eq : (box11987_9_gram42_left.bind (run row11987Orientation.signs 26 0x9240429892b690b6b9859285908460b26072407195804250713084bab27670a5b2857285b075908476b254a0b4808450b2508250)) = box11987_9_gram43_run0 := by decide +kernel

private theorem box11987_9_gram43_run : box11987_9_gram42_left.bind (run row11987Orientation.signs 26 0x9240429892b690b6b9859285908460b26072407195804250713084bab27670a5b2857285b075908476b254a0b4808450b2508250) = box11987_9_gram43_run0 :=
  box11987_9_gram43_run0_eq

def box11987_9_gram43 : Tree 12 := .close 26 0x9240429892b690b6b9859285908460b26072407195804250713084bab27670a5b2857285b075908476b254a0b4808450b2508250
private theorem box11987_9_gram43_checked : box11987_9_gram43.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram43_run (by decide +kernel)

private def box11987_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram42_right.bind (run row11987Orientation.signs 1 0x7350))).map Grid.toRows)
private def box11987_9_gram44_run0 : Option (Grid 12) := box11987_9_gram44_run0Rows.map Grid.ofRows
private theorem box11987_9_gram44_run0_eq : (box11987_9_gram42_right.bind (run row11987Orientation.signs 1 0x7350)) = box11987_9_gram44_run0 := by decide +kernel

private theorem box11987_9_gram44_run : box11987_9_gram42_right.bind (run row11987Orientation.signs 1 0x7350) = box11987_9_gram44_run0 :=
  box11987_9_gram44_run0_eq

def box11987_9_gram44 : Tree 12 := .close 1 0x7350
private theorem box11987_9_gram44_checked : box11987_9_gram44.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram44_run (by decide +kernel)

def box11987_9_gram42 : Tree 12 := .split 36 0x90a44071a9808470713070a5b28590a48073407182a0a980713050b8a0b770a5b07590a442a0a980a25050b895a853a8a0b770a5b875a875b07590a4a07480735072407187507130 0 5 (128718496500830) box11987_9_gram43 box11987_9_gram44
private theorem box11987_9_gram42_checked : box11987_9_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram42_run box11987_9_gram42_left_eq box11987_9_gram42_right_eq box11987_9_gram43_checked box11987_9_gram44_checked

def box11987_9_gram30 : Tree 12 := .split 7 0x70a5b085a085b875b07560528750 0 7 (73709683980664) box11987_9_gram31 box11987_9_gram42
theorem box11987_9_gram30_checked : box11987_9_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram30_run box11987_9_gram30_left_eq box11987_9_gram30_right_eq box11987_9_gram31_checked box11987_9_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
