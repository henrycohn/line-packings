module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box11.Bounds

/-! # Gram checks for row 11987 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram0_right.bind (run row11987Orientation.signs 10 0xb07554808470407170a5b085a085b87560528750))).map Grid.toRows)
private def box11987_11_gram36_run0 : Option (Grid 12) := box11987_11_gram36_run0Rows.map Grid.ofRows
private theorem box11987_11_gram36_run0_eq : (box11987_11_gram0_right.bind (run row11987Orientation.signs 10 0xb07554808470407170a5b085a085b87560528750)) = box11987_11_gram36_run0 := by decide +kernel

private theorem box11987_11_gram36_run : box11987_11_gram0_right.bind (run row11987Orientation.signs 10 0xb07554808470407170a5b085a085b87560528750) = box11987_11_gram36_run0 :=
  box11987_11_gram36_run0_eq

private def box11987_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram36_run0 0 0 0 7 (71652565253212) false).map Grid.toRows)
private def box11987_11_gram36_left : Option (Grid 12) := box11987_11_gram36_leftRows.map Grid.ofRows
private theorem box11987_11_gram36_left_eq : splitChild? row11987Orientation.signs box11987_11_gram36_run0 0 0 0 7 (71652565253212) false = box11987_11_gram36_left := by decide +kernel

private def box11987_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram36_run0 0 0 0 7 (71652565253212) true).map Grid.toRows)
private def box11987_11_gram36_right : Option (Grid 12) := box11987_11_gram36_rightRows.map Grid.ofRows
private theorem box11987_11_gram36_right_eq : splitChild? row11987Orientation.signs box11987_11_gram36_run0 0 0 0 7 (71652565253212) true = box11987_11_gram36_right := by decide +kernel

private def box11987_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram36_left.bind (run row11987Orientation.signs 2 0x42102170))).map Grid.toRows)
private def box11987_11_gram37_run0 : Option (Grid 12) := box11987_11_gram37_run0Rows.map Grid.ofRows
private theorem box11987_11_gram37_run0_eq : (box11987_11_gram36_left.bind (run row11987Orientation.signs 2 0x42102170)) = box11987_11_gram37_run0 := by decide +kernel

private theorem box11987_11_gram37_run : box11987_11_gram36_left.bind (run row11987Orientation.signs 2 0x42102170) = box11987_11_gram37_run0 :=
  box11987_11_gram37_run0_eq

private def box11987_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram37_run0 0 0 0 5 (145751070012159) false).map Grid.toRows)
private def box11987_11_gram37_left : Option (Grid 12) := box11987_11_gram37_leftRows.map Grid.ofRows
private theorem box11987_11_gram37_left_eq : splitChild? row11987Orientation.signs box11987_11_gram37_run0 0 0 0 5 (145751070012159) false = box11987_11_gram37_left := by decide +kernel

private def box11987_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram37_run0 0 0 0 5 (145751070012159) true).map Grid.toRows)
private def box11987_11_gram37_right : Option (Grid 12) := box11987_11_gram37_rightRows.map Grid.ofRows
private theorem box11987_11_gram37_right_eq : splitChild? row11987Orientation.signs box11987_11_gram37_run0 0 0 0 5 (145751070012159) true = box11987_11_gram37_right := by decide +kernel

private theorem box11987_11_gram38_run : box11987_11_gram37_left.bind (run row11987Orientation.signs 0 0x0) = box11987_11_gram37_left :=
  run_from_zero row11987Orientation.signs 0 box11987_11_gram37_left

private def box11987_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram37_left 0 0 0 7 (50638327087987) false).map Grid.toRows)
private def box11987_11_gram38_left : Option (Grid 12) := box11987_11_gram38_leftRows.map Grid.ofRows
private theorem box11987_11_gram38_left_eq : splitChild? row11987Orientation.signs box11987_11_gram37_left 0 0 0 7 (50638327087987) false = box11987_11_gram38_left := by decide +kernel

private def box11987_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram37_left 0 0 0 7 (50638327087987) true).map Grid.toRows)
private def box11987_11_gram38_right : Option (Grid 12) := box11987_11_gram38_rightRows.map Grid.ofRows
private theorem box11987_11_gram38_right_eq : splitChild? row11987Orientation.signs box11987_11_gram37_left 0 0 0 7 (50638327087987) true = box11987_11_gram38_right := by decide +kernel

private def box11987_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram38_left.bind (run row11987Orientation.signs 9 0xb073b375534054ba53a8a8754071b4708730))).map Grid.toRows)
private def box11987_11_gram39_run0 : Option (Grid 12) := box11987_11_gram39_run0Rows.map Grid.ofRows
private theorem box11987_11_gram39_run0_eq : (box11987_11_gram38_left.bind (run row11987Orientation.signs 9 0xb073b375534054ba53a8a8754071b4708730)) = box11987_11_gram39_run0 := by decide +kernel

private theorem box11987_11_gram39_run : box11987_11_gram38_left.bind (run row11987Orientation.signs 9 0xb073b375534054ba53a8a8754071b4708730) = box11987_11_gram39_run0 :=
  box11987_11_gram39_run0_eq

private def box11987_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram39_run0 0 0 0 5 (129687586552360) false).map Grid.toRows)
private def box11987_11_gram39_left : Option (Grid 12) := box11987_11_gram39_leftRows.map Grid.ofRows
private theorem box11987_11_gram39_left_eq : splitChild? row11987Orientation.signs box11987_11_gram39_run0 0 0 0 5 (129687586552360) false = box11987_11_gram39_left := by decide +kernel

private def box11987_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram39_run0 0 0 0 5 (129687586552360) true).map Grid.toRows)
private def box11987_11_gram39_right : Option (Grid 12) := box11987_11_gram39_rightRows.map Grid.ofRows
private theorem box11987_11_gram39_right_eq : splitChild? row11987Orientation.signs box11987_11_gram39_run0 0 0 0 5 (129687586552360) true = box11987_11_gram39_right := by decide +kernel

private def box11987_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram39_left.bind (run row11987Orientation.signs 6 0x541040755174547074505140))).map Grid.toRows)
private def box11987_11_gram40_run0 : Option (Grid 12) := box11987_11_gram40_run0Rows.map Grid.ofRows
private theorem box11987_11_gram40_run0_eq : (box11987_11_gram39_left.bind (run row11987Orientation.signs 6 0x541040755174547074505140)) = box11987_11_gram40_run0 := by decide +kernel

private theorem box11987_11_gram40_run : box11987_11_gram39_left.bind (run row11987Orientation.signs 6 0x541040755174547074505140) = box11987_11_gram40_run0 :=
  box11987_11_gram40_run0_eq

def box11987_11_gram40 : Tree 12 := .close 6 0x541040755174547074505140
private theorem box11987_11_gram40_checked : box11987_11_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram40_run (by decide +kernel)

private def box11987_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram39_right.bind (run row11987Orientation.signs 32 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b084704270b17081702170b4508730513074ba54ba53a8b27681b580b57285b875a875517460748254b154b054718376b05480847064704270b1708170b45082505340873081305130762053a880b5b085a875b05460525480b470847087505120))).map Grid.toRows)
private def box11987_11_gram41_run0 : Option (Grid 12) := box11987_11_gram41_run0Rows.map Grid.ofRows
private theorem box11987_11_gram41_run0_eq : (box11987_11_gram39_right.bind (run row11987Orientation.signs 32 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b084704270b17081702170b4508730513074ba54ba53a8b27681b580b57285b875a875517460748254b154b054718376b05480847064704270b1708170b45082505340873081305130762053a880b5b085a875b05460525480b470847087505120)) = box11987_11_gram41_run0 := by decide +kernel

private def box11987_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram41_run0.bind (run row11987Orientation.signs 32 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b084704270b17081702170b4508730513074ba54ba53a8b27681b580b57285b875))).map Grid.toRows)
private def box11987_11_gram41_run32 : Option (Grid 12) := box11987_11_gram41_run32Rows.map Grid.ofRows
private theorem box11987_11_gram41_run32_eq : (box11987_11_gram41_run0.bind (run row11987Orientation.signs 32 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b084704270b17081702170b4508730513074ba54ba53a8b27681b580b57285b875)) = box11987_11_gram41_run32 := by decide +kernel

private def box11987_11_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram41_run32.bind (run row11987Orientation.signs 22 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8))).map Grid.toRows)
private def box11987_11_gram41_run64 : Option (Grid 12) := box11987_11_gram41_run64Rows.map Grid.ofRows
private theorem box11987_11_gram41_run64_eq : (box11987_11_gram41_run32.bind (run row11987Orientation.signs 22 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8)) = box11987_11_gram41_run64 := by decide +kernel

private theorem box11987_11_gram41_run : box11987_11_gram39_right.bind (run row11987Orientation.signs 86 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b084704270b17081702170b4508730513074ba54ba53a8b27681b580b57285b875a875517460748254b154b054718376b05480847064704270b1708170b45082505340873081305130762053a880b5b085a875b05460525480b470847087505120) = box11987_11_gram41_run64 :=
  run_from_eq row11987Orientation.signs 32 54 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b084704270b17081702170b4508730513074ba54ba53a8b27681b580b57285b875a875517460748254b154b054718376b05480847064704270b1708170b45082505340873081305130762053a880b5b085a875b05460525480b470847087505120 box11987_11_gram41_run0_eq (run_from_eq row11987Orientation.signs 32 22 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b084704270b17081702170b4508730513074ba54ba53a8b27681b580b57285b875 box11987_11_gram41_run32_eq (box11987_11_gram41_run64_eq))

def box11987_11_gram41 : Tree 12 := .close 86 0x764074ba60b8649880b5b8758694b05460b24071b25186b076b0b48084706470217084508730b13054ba51b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b084704270b17081702170b4508730513074ba54ba53a8b27681b580b57285b875a875517460748254b154b054718376b05480847064704270b1708170b45082505340873081305130762053a880b5b085a875b05460525480b470847087505120
private theorem box11987_11_gram41_checked : box11987_11_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram41_run (by decide +kernel)

def box11987_11_gram39 : Tree 12 := .split 9 0xb073b375534054ba53a8a8754071b4708730 0 5 (129687586552360) box11987_11_gram40 box11987_11_gram41
private theorem box11987_11_gram39_checked : box11987_11_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram39_run box11987_11_gram39_left_eq box11987_11_gram39_right_eq box11987_11_gram40_checked box11987_11_gram41_checked

private def box11987_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram38_right.bind (run row11987Orientation.signs 24 0xb1a4a183b17053a8a0b7b27681b5b875a875b1a45174b054a183b47054ba60724071b470817051702170875071307620))).map Grid.toRows)
private def box11987_11_gram42_run0 : Option (Grid 12) := box11987_11_gram42_run0Rows.map Grid.ofRows
private theorem box11987_11_gram42_run0_eq : (box11987_11_gram38_right.bind (run row11987Orientation.signs 24 0xb1a4a183b17053a8a0b7b27681b5b875a875b1a45174b054a183b47054ba60724071b470817051702170875071307620)) = box11987_11_gram42_run0 := by decide +kernel

private theorem box11987_11_gram42_run : box11987_11_gram38_right.bind (run row11987Orientation.signs 24 0xb1a4a183b17053a8a0b7b27681b5b875a875b1a45174b054a183b47054ba60724071b470817051702170875071307620) = box11987_11_gram42_run0 :=
  box11987_11_gram42_run0_eq

private def box11987_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram42_run0 0 0 0 5 (129687586552360) false).map Grid.toRows)
private def box11987_11_gram42_left : Option (Grid 12) := box11987_11_gram42_leftRows.map Grid.ofRows
private theorem box11987_11_gram42_left_eq : splitChild? row11987Orientation.signs box11987_11_gram42_run0 0 0 0 5 (129687586552360) false = box11987_11_gram42_left := by decide +kernel

private def box11987_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram42_run0 0 0 0 5 (129687586552360) true).map Grid.toRows)
private def box11987_11_gram42_right : Option (Grid 12) := box11987_11_gram42_rightRows.map Grid.ofRows
private theorem box11987_11_gram42_right_eq : splitChild? row11987Orientation.signs box11987_11_gram42_run0 0 0 0 5 (129687586552360) true = box11987_11_gram42_right := by decide +kernel

private def box11987_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram42_left.bind (run row11987Orientation.signs 28 0xb1a490a4a983a18351b8a3b781b5a875b375b1a4a18376b2b27687b581b576b28170b8508450b25082505340a0b780b55174b054b45054ba))).map Grid.toRows)
private def box11987_11_gram43_run0 : Option (Grid 12) := box11987_11_gram43_run0Rows.map Grid.ofRows
private theorem box11987_11_gram43_run0_eq : (box11987_11_gram42_left.bind (run row11987Orientation.signs 28 0xb1a490a4a983a18351b8a3b781b5a875b375b1a4a18376b2b27687b581b576b28170b8508450b25082505340a0b780b55174b054b45054ba)) = box11987_11_gram43_run0 := by decide +kernel

private theorem box11987_11_gram43_run : box11987_11_gram42_left.bind (run row11987Orientation.signs 28 0xb1a490a4a983a18351b8a3b781b5a875b375b1a4a18376b2b27687b581b576b28170b8508450b25082505340a0b780b55174b054b45054ba) = box11987_11_gram43_run0 :=
  box11987_11_gram43_run0_eq

private def box11987_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram43_run0 0 0 0 7 (61145446170599) false).map Grid.toRows)
private def box11987_11_gram43_left : Option (Grid 12) := box11987_11_gram43_leftRows.map Grid.ofRows
private theorem box11987_11_gram43_left_eq : splitChild? row11987Orientation.signs box11987_11_gram43_run0 0 0 0 7 (61145446170599) false = box11987_11_gram43_left := by decide +kernel

private def box11987_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram43_run0 0 0 0 7 (61145446170599) true).map Grid.toRows)
private def box11987_11_gram43_right : Option (Grid 12) := box11987_11_gram43_rightRows.map Grid.ofRows
private theorem box11987_11_gram43_right_eq : splitChild? row11987Orientation.signs box11987_11_gram43_run0 0 0 0 7 (61145446170599) true = box11987_11_gram43_right := by decide +kernel

private def box11987_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram43_left.bind (run row11987Orientation.signs 32 0x706464b260b26472764264324071b25176b063b0b37042703270b17051702170b45074507250431042b6b276b285b475b0754075b1a4a174517450748254b054a183518376b26372607242714071b251b470847064705470b17081702170745072507130))).map Grid.toRows)
private def box11987_11_gram44_run0 : Option (Grid 12) := box11987_11_gram44_run0Rows.map Grid.ofRows
private theorem box11987_11_gram44_run0_eq : (box11987_11_gram43_left.bind (run row11987Orientation.signs 32 0x706464b260b26472764264324071b25176b063b0b37042703270b17051702170b45074507250431042b6b276b285b475b0754075b1a4a174517450748254b054a183518376b26372607242714071b251b470847064705470b17081702170745072507130)) = box11987_11_gram44_run0 := by decide +kernel

private def box11987_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram44_run0.bind (run row11987Orientation.signs 18 0x706464b260b26472764264324071b25176b063b0b37042703270b17051702170b4507450))).map Grid.toRows)
private def box11987_11_gram44_run32 : Option (Grid 12) := box11987_11_gram44_run32Rows.map Grid.ofRows
private theorem box11987_11_gram44_run32_eq : (box11987_11_gram44_run0.bind (run row11987Orientation.signs 18 0x706464b260b26472764264324071b25176b063b0b37042703270b17051702170b4507450)) = box11987_11_gram44_run32 := by decide +kernel

private theorem box11987_11_gram44_run : box11987_11_gram43_left.bind (run row11987Orientation.signs 50 0x706464b260b26472764264324071b25176b063b0b37042703270b17051702170b45074507250431042b6b276b285b475b0754075b1a4a174517450748254b054a183518376b26372607242714071b251b470847064705470b17081702170745072507130) = box11987_11_gram44_run32 :=
  run_from_eq row11987Orientation.signs 32 18 0x706464b260b26472764264324071b25176b063b0b37042703270b17051702170b45074507250431042b6b276b285b475b0754075b1a4a174517450748254b054a183518376b26372607242714071b251b470847064705470b17081702170745072507130 box11987_11_gram44_run0_eq (box11987_11_gram44_run32_eq)

def box11987_11_gram44 : Tree 12 := .close 50 0x706464b260b26472764264324071b25176b063b0b37042703270b17051702170b45074507250431042b6b276b285b475b0754075b1a4a174517450748254b054a183518376b26372607242714071b251b470847064705470b17081702170745072507130
private theorem box11987_11_gram44_checked : box11987_11_gram44.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram44_run (by decide +kernel)

private def box11987_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram43_right.bind (run row11987Orientation.signs 25 0x429892b6b985928582544271b251958084702170b8508450825080b57285908451748254b054427140718470b17087507130))).map Grid.toRows)
private def box11987_11_gram45_run0 : Option (Grid 12) := box11987_11_gram45_run0Rows.map Grid.ofRows
private theorem box11987_11_gram45_run0_eq : (box11987_11_gram43_right.bind (run row11987Orientation.signs 25 0x429892b6b985928582544271b251958084702170b8508450825080b57285908451748254b054427140718470b17087507130)) = box11987_11_gram45_run0 := by decide +kernel

private theorem box11987_11_gram45_run : box11987_11_gram43_right.bind (run row11987Orientation.signs 25 0x429892b6b985928582544271b251958084702170b8508450825080b57285908451748254b054427140718470b17087507130) = box11987_11_gram45_run0 :=
  box11987_11_gram45_run0_eq

def box11987_11_gram45 : Tree 12 := .close 25 0x429892b6b985928582544271b251958084702170b8508450825080b57285908451748254b054427140718470b17087507130
private theorem box11987_11_gram45_checked : box11987_11_gram45.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram45_run (by decide +kernel)

def box11987_11_gram43 : Tree 12 := .split 28 0xb1a490a4a983a18351b8a3b781b5a875b375b1a4a18376b2b27687b581b576b28170b8508450b25082505340a0b780b55174b054b45054ba 0 7 (61145446170599) box11987_11_gram44 box11987_11_gram45
private theorem box11987_11_gram43_checked : box11987_11_gram43.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram43_run box11987_11_gram43_left_eq box11987_11_gram43_right_eq box11987_11_gram44_checked box11987_11_gram45_checked

private def box11987_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram42_right.bind (run row11987Orientation.signs 32 0x6540652054ba6498609890b6b9a486949084607460b2407186b076b074a0b480847064708450b2507130a0b7b27680b570a5b085a085b875b07590a476b26052b25187505130))).map Grid.toRows)
private def box11987_11_gram46_run0 : Option (Grid 12) := box11987_11_gram46_run0Rows.map Grid.ofRows
private theorem box11987_11_gram46_run0_eq : (box11987_11_gram42_right.bind (run row11987Orientation.signs 32 0x6540652054ba6498609890b6b9a486949084607460b2407186b076b074a0b480847064708450b2507130a0b7b27680b570a5b085a085b875b07590a476b26052b25187505130)) = box11987_11_gram46_run0 := by decide +kernel

private def box11987_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram46_run0.bind (run row11987Orientation.signs 3 0x6540652054ba))).map Grid.toRows)
private def box11987_11_gram46_run32 : Option (Grid 12) := box11987_11_gram46_run32Rows.map Grid.ofRows
private theorem box11987_11_gram46_run32_eq : (box11987_11_gram46_run0.bind (run row11987Orientation.signs 3 0x6540652054ba)) = box11987_11_gram46_run32 := by decide +kernel

private theorem box11987_11_gram46_run : box11987_11_gram42_right.bind (run row11987Orientation.signs 35 0x6540652054ba6498609890b6b9a486949084607460b2407186b076b074a0b480847064708450b2507130a0b7b27680b570a5b085a085b875b07590a476b26052b25187505130) = box11987_11_gram46_run32 :=
  run_from_eq row11987Orientation.signs 32 3 0x6540652054ba6498609890b6b9a486949084607460b2407186b076b074a0b480847064708450b2507130a0b7b27680b570a5b085a085b875b07590a476b26052b25187505130 box11987_11_gram46_run0_eq (box11987_11_gram46_run32_eq)

def box11987_11_gram46 : Tree 12 := .close 35 0x6540652054ba6498609890b6b9a486949084607460b2407186b076b074a0b480847064708450b2507130a0b7b27680b570a5b085a085b875b07590a476b26052b25187505130
private theorem box11987_11_gram46_checked : box11987_11_gram46.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram46_run (by decide +kernel)

def box11987_11_gram42 : Tree 12 := .split 24 0xb1a4a183b17053a8a0b7b27681b5b875a875b1a45174b054a183b47054ba60724071b470817051702170875071307620 0 5 (129687586552360) box11987_11_gram43 box11987_11_gram46
private theorem box11987_11_gram42_checked : box11987_11_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram42_run box11987_11_gram42_left_eq box11987_11_gram42_right_eq box11987_11_gram43_checked box11987_11_gram46_checked

def box11987_11_gram38 : Tree 12 := .split 0 0x0 0 7 (50638327087987) box11987_11_gram39 box11987_11_gram42
private theorem box11987_11_gram38_checked : box11987_11_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram38_run box11987_11_gram38_left_eq box11987_11_gram38_right_eq box11987_11_gram39_checked box11987_11_gram42_checked

private def box11987_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram37_right.bind (run row11987Orientation.signs 3 0x513053878750))).map Grid.toRows)
private def box11987_11_gram47_run0 : Option (Grid 12) := box11987_11_gram47_run0Rows.map Grid.ofRows
private theorem box11987_11_gram47_run0_eq : (box11987_11_gram37_right.bind (run row11987Orientation.signs 3 0x513053878750)) = box11987_11_gram47_run0 := by decide +kernel

private theorem box11987_11_gram47_run : box11987_11_gram37_right.bind (run row11987Orientation.signs 3 0x513053878750) = box11987_11_gram47_run0 :=
  box11987_11_gram47_run0_eq

def box11987_11_gram47 : Tree 12 := .close 3 0x513053878750
private theorem box11987_11_gram47_checked : box11987_11_gram47.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram47_run (by decide +kernel)

def box11987_11_gram37 : Tree 12 := .split 2 0x42102170 0 5 (145751070012159) box11987_11_gram38 box11987_11_gram47
private theorem box11987_11_gram37_checked : box11987_11_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram37_run box11987_11_gram37_left_eq box11987_11_gram37_right_eq box11987_11_gram38_checked box11987_11_gram47_checked

private def box11987_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram36_right.bind (run row11987Orientation.signs 32 0x807340718470713082a570a590a44071a980713050b8b27670a5b07590a480734071a980a250713050b8a0b770a5b07590a4807350b895a853a8a0b7b875a875b0758750))).map Grid.toRows)
private def box11987_11_gram48_run0 : Option (Grid 12) := box11987_11_gram48_run0Rows.map Grid.ofRows
private theorem box11987_11_gram48_run0_eq : (box11987_11_gram36_right.bind (run row11987Orientation.signs 32 0x807340718470713082a570a590a44071a980713050b8b27670a5b07590a480734071a980a250713050b8a0b770a5b07590a4807350b895a853a8a0b7b875a875b0758750)) = box11987_11_gram48_run0 := by decide +kernel

private def box11987_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram48_run0.bind (run row11987Orientation.signs 2 0x80734071))).map Grid.toRows)
private def box11987_11_gram48_run32 : Option (Grid 12) := box11987_11_gram48_run32Rows.map Grid.ofRows
private theorem box11987_11_gram48_run32_eq : (box11987_11_gram48_run0.bind (run row11987Orientation.signs 2 0x80734071)) = box11987_11_gram48_run32 := by decide +kernel

private theorem box11987_11_gram48_run : box11987_11_gram36_right.bind (run row11987Orientation.signs 34 0x807340718470713082a570a590a44071a980713050b8b27670a5b07590a480734071a980a250713050b8a0b770a5b07590a4807350b895a853a8a0b7b875a875b0758750) = box11987_11_gram48_run32 :=
  run_from_eq row11987Orientation.signs 32 2 0x807340718470713082a570a590a44071a980713050b8b27670a5b07590a480734071a980a250713050b8a0b770a5b07590a4807350b895a853a8a0b7b875a875b0758750 box11987_11_gram48_run0_eq (box11987_11_gram48_run32_eq)

private def box11987_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram48_run32 0 0 0 5 (128359975682032) false).map Grid.toRows)
private def box11987_11_gram48_left : Option (Grid 12) := box11987_11_gram48_leftRows.map Grid.ofRows
private theorem box11987_11_gram48_left_eq : splitChild? row11987Orientation.signs box11987_11_gram48_run32 0 0 0 5 (128359975682032) false = box11987_11_gram48_left := by decide +kernel

private def box11987_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram48_run32 0 0 0 5 (128359975682032) true).map Grid.toRows)
private def box11987_11_gram48_right : Option (Grid 12) := box11987_11_gram48_rightRows.map Grid.ofRows
private theorem box11987_11_gram48_right_eq : splitChild? row11987Orientation.signs box11987_11_gram48_run32 0 0 0 5 (128359975682032) true = box11987_11_gram48_right := by decide +kernel

private def box11987_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram48_left.bind (run row11987Orientation.signs 27 0x905292a0a940952092b690b6b98592859084807360b2607240719580713084ba74bab27670a5b285b075908476b2b4808450b2508250))).map Grid.toRows)
private def box11987_11_gram49_run0 : Option (Grid 12) := box11987_11_gram49_run0Rows.map Grid.ofRows
private theorem box11987_11_gram49_run0_eq : (box11987_11_gram48_left.bind (run row11987Orientation.signs 27 0x905292a0a940952092b690b6b98592859084807360b2607240719580713084ba74bab27670a5b285b075908476b2b4808450b2508250)) = box11987_11_gram49_run0 := by decide +kernel

private theorem box11987_11_gram49_run : box11987_11_gram48_left.bind (run row11987Orientation.signs 27 0x905292a0a940952092b690b6b98592859084807360b2607240719580713084ba74bab27670a5b285b075908476b2b4808450b2508250) = box11987_11_gram49_run0 :=
  box11987_11_gram49_run0_eq

def box11987_11_gram49 : Tree 12 := .close 27 0x905292a0a940952092b690b6b98592859084807360b2607240719580713084ba74bab27670a5b285b075908476b2b4808450b2508250
private theorem box11987_11_gram49_checked : box11987_11_gram49.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram49_run (by decide +kernel)

private def box11987_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram48_right.bind (run row11987Orientation.signs 1 0x7350))).map Grid.toRows)
private def box11987_11_gram50_run0 : Option (Grid 12) := box11987_11_gram50_run0Rows.map Grid.ofRows
private theorem box11987_11_gram50_run0_eq : (box11987_11_gram48_right.bind (run row11987Orientation.signs 1 0x7350)) = box11987_11_gram50_run0 := by decide +kernel

private theorem box11987_11_gram50_run : box11987_11_gram48_right.bind (run row11987Orientation.signs 1 0x7350) = box11987_11_gram50_run0 :=
  box11987_11_gram50_run0_eq

def box11987_11_gram50 : Tree 12 := .close 1 0x7350
private theorem box11987_11_gram50_checked : box11987_11_gram50.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram50_run (by decide +kernel)

def box11987_11_gram48 : Tree 12 := .split 34 0x807340718470713082a570a590a44071a980713050b8b27670a5b07590a480734071a980a250713050b8a0b770a5b07590a4807350b895a853a8a0b7b875a875b0758750 0 5 (128359975682032) box11987_11_gram49 box11987_11_gram50
private theorem box11987_11_gram48_checked : box11987_11_gram48.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram48_run box11987_11_gram48_left_eq box11987_11_gram48_right_eq box11987_11_gram49_checked box11987_11_gram50_checked

def box11987_11_gram36 : Tree 12 := .split 10 0xb07554808470407170a5b085a085b87560528750 0 7 (71652565253212) box11987_11_gram37 box11987_11_gram48
theorem box11987_11_gram36_checked : box11987_11_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram36_run box11987_11_gram36_left_eq box11987_11_gram36_right_eq box11987_11_gram37_checked box11987_11_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
