module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12.Bounds

/-! # Gram checks for row 11987 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram1_right.bind (run row11987Orientation.signs 9 0xb075548084704071b085a085b87560528750))).map Grid.toRows)
private def box11987_12_gram35_run0 : Option (Grid 12) := box11987_12_gram35_run0Rows.map Grid.ofRows
private theorem box11987_12_gram35_run0_eq : (box11987_12_gram1_right.bind (run row11987Orientation.signs 9 0xb075548084704071b085a085b87560528750)) = box11987_12_gram35_run0 := by decide +kernel

private theorem box11987_12_gram35_run : box11987_12_gram1_right.bind (run row11987Orientation.signs 9 0xb075548084704071b085a085b87560528750) = box11987_12_gram35_run0 :=
  box11987_12_gram35_run0_eq

private def box11987_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram35_run0 0 0 0 7 (70674841610219) false).map Grid.toRows)
private def box11987_12_gram35_left : Option (Grid 12) := box11987_12_gram35_leftRows.map Grid.ofRows
private theorem box11987_12_gram35_left_eq : splitChild? row11987Orientation.signs box11987_12_gram35_run0 0 0 0 7 (70674841610219) false = box11987_12_gram35_left := by decide +kernel

private def box11987_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram35_run0 0 0 0 7 (70674841610219) true).map Grid.toRows)
private def box11987_12_gram35_right : Option (Grid 12) := box11987_12_gram35_rightRows.map Grid.ofRows
private theorem box11987_12_gram35_right_eq : splitChild? row11987Orientation.signs box11987_12_gram35_run0 0 0 0 7 (70674841610219) true = box11987_12_gram35_right := by decide +kernel

private def box11987_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram35_left.bind (run row11987Orientation.signs 2 0x42102170))).map Grid.toRows)
private def box11987_12_gram36_run0 : Option (Grid 12) := box11987_12_gram36_run0Rows.map Grid.ofRows
private theorem box11987_12_gram36_run0_eq : (box11987_12_gram35_left.bind (run row11987Orientation.signs 2 0x42102170)) = box11987_12_gram36_run0 := by decide +kernel

private theorem box11987_12_gram36_run : box11987_12_gram35_left.bind (run row11987Orientation.signs 2 0x42102170) = box11987_12_gram36_run0 :=
  box11987_12_gram36_run0_eq

private def box11987_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram36_run0 0 0 0 5 (144197499945275) false).map Grid.toRows)
private def box11987_12_gram36_left : Option (Grid 12) := box11987_12_gram36_leftRows.map Grid.ofRows
private theorem box11987_12_gram36_left_eq : splitChild? row11987Orientation.signs box11987_12_gram36_run0 0 0 0 5 (144197499945275) false = box11987_12_gram36_left := by decide +kernel

private def box11987_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram36_run0 0 0 0 5 (144197499945275) true).map Grid.toRows)
private def box11987_12_gram36_right : Option (Grid 12) := box11987_12_gram36_rightRows.map Grid.ofRows
private theorem box11987_12_gram36_right_eq : splitChild? row11987Orientation.signs box11987_12_gram36_run0 0 0 0 5 (144197499945275) true = box11987_12_gram36_right := by decide +kernel

private theorem box11987_12_gram37_run : box11987_12_gram36_left.bind (run row11987Orientation.signs 0 0x0) = box11987_12_gram36_left :=
  run_from_zero row11987Orientation.signs 0 box11987_12_gram36_left

private def box11987_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram36_left 0 0 0 7 (50663729557993) false).map Grid.toRows)
private def box11987_12_gram37_left : Option (Grid 12) := box11987_12_gram37_leftRows.map Grid.ofRows
private theorem box11987_12_gram37_left_eq : splitChild? row11987Orientation.signs box11987_12_gram36_left 0 0 0 7 (50663729557993) false = box11987_12_gram37_left := by decide +kernel

private def box11987_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram36_left 0 0 0 7 (50663729557993) true).map Grid.toRows)
private def box11987_12_gram37_right : Option (Grid 12) := box11987_12_gram37_rightRows.map Grid.ofRows
private theorem box11987_12_gram37_right_eq : splitChild? row11987Orientation.signs box11987_12_gram36_left 0 0 0 7 (50663729557993) true = box11987_12_gram37_right := by decide +kernel

private def box11987_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram37_left.bind (run row11987Orientation.signs 10 0x54bab470b073b375427053a8a875407153708730))).map Grid.toRows)
private def box11987_12_gram38_run0 : Option (Grid 12) := box11987_12_gram38_run0Rows.map Grid.ofRows
private theorem box11987_12_gram38_run0_eq : (box11987_12_gram37_left.bind (run row11987Orientation.signs 10 0x54bab470b073b375427053a8a875407153708730)) = box11987_12_gram38_run0 := by decide +kernel

private theorem box11987_12_gram38_run : box11987_12_gram37_left.bind (run row11987Orientation.signs 10 0x54bab470b073b375427053a8a875407153708730) = box11987_12_gram38_run0 :=
  box11987_12_gram38_run0_eq

private def box11987_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram38_run0 0 0 0 5 (128958242258863) false).map Grid.toRows)
private def box11987_12_gram38_left : Option (Grid 12) := box11987_12_gram38_leftRows.map Grid.ofRows
private theorem box11987_12_gram38_left_eq : splitChild? row11987Orientation.signs box11987_12_gram38_run0 0 0 0 5 (128958242258863) false = box11987_12_gram38_left := by decide +kernel

private def box11987_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram38_run0 0 0 0 5 (128958242258863) true).map Grid.toRows)
private def box11987_12_gram38_right : Option (Grid 12) := box11987_12_gram38_rightRows.map Grid.ofRows
private theorem box11987_12_gram38_right_eq : splitChild? row11987Orientation.signs box11987_12_gram38_run0 0 0 0 5 (128958242258863) true = box11987_12_gram38_right := by decide +kernel

private def box11987_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram38_left.bind (run row11987Orientation.signs 6 0x541040755174547074505140))).map Grid.toRows)
private def box11987_12_gram39_run0 : Option (Grid 12) := box11987_12_gram39_run0Rows.map Grid.ofRows
private theorem box11987_12_gram39_run0_eq : (box11987_12_gram38_left.bind (run row11987Orientation.signs 6 0x541040755174547074505140)) = box11987_12_gram39_run0 := by decide +kernel

private theorem box11987_12_gram39_run : box11987_12_gram38_left.bind (run row11987Orientation.signs 6 0x541040755174547074505140) = box11987_12_gram39_run0 :=
  box11987_12_gram39_run0_eq

def box11987_12_gram39 : Tree 12 := .close 6 0x541040755174547074505140
private theorem box11987_12_gram39_checked : box11987_12_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram39_run (by decide +kernel)

private def box11987_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram38_right.bind (run row11987Orientation.signs 32 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b1708170217084508250873051b8a3b7b27681b580b57285b085b875a875b375517460748254b154b0547183807360b24071b25176b06470b3704270b17081702170b45087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085b375b054605253705120))).map Grid.toRows)
private def box11987_12_gram40_run0 : Option (Grid 12) := box11987_12_gram40_run0Rows.map Grid.ofRows
private theorem box11987_12_gram40_run0_eq : (box11987_12_gram38_right.bind (run row11987Orientation.signs 32 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b1708170217084508250873051b8a3b7b27681b580b57285b085b875a875b375517460748254b154b0547183807360b24071b25176b06470b3704270b17081702170b45087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085b375b054605253705120)) = box11987_12_gram40_run0 := by decide +kernel

private def box11987_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram40_run0.bind (run row11987Orientation.signs 32 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b1708170217084508250873051b8a3b7b27681b580b57285b085b875a875b375517460748254b154b0547183807360b24071b25176b06470b3704270b17081702170b45087308130))).map Grid.toRows)
private def box11987_12_gram40_run32 : Option (Grid 12) := box11987_12_gram40_run32Rows.map Grid.ofRows
private theorem box11987_12_gram40_run32_eq : (box11987_12_gram40_run0.bind (run row11987Orientation.signs 32 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b1708170217084508250873051b8a3b7b27681b580b57285b085b875a875b375517460748254b154b0547183807360b24071b25176b06470b3704270b17081702170b45087308130)) = box11987_12_gram40_run32 := by decide +kernel

private def box11987_12_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram40_run32.bind (run row11987Orientation.signs 32 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b170817021708450))).map Grid.toRows)
private def box11987_12_gram40_run64 : Option (Grid 12) := box11987_12_gram40_run64Rows.map Grid.ofRows
private theorem box11987_12_gram40_run64_eq : (box11987_12_gram40_run32.bind (run row11987Orientation.signs 32 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b170817021708450)) = box11987_12_gram40_run64 := by decide +kernel

private def box11987_12_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram40_run64.bind (run row11987Orientation.signs 9 0x706460b276424071b25176b064704270b170))).map Grid.toRows)
private def box11987_12_gram40_run96 : Option (Grid 12) := box11987_12_gram40_run96Rows.map Grid.ofRows
private theorem box11987_12_gram40_run96_eq : (box11987_12_gram40_run64.bind (run row11987Orientation.signs 9 0x706460b276424071b25176b064704270b170)) = box11987_12_gram40_run96 := by decide +kernel

private theorem box11987_12_gram40_run : box11987_12_gram38_right.bind (run row11987Orientation.signs 105 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b1708170217084508250873051b8a3b7b27681b580b57285b085b875a875b375517460748254b154b0547183807360b24071b25176b06470b3704270b17081702170b45087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085b375b054605253705120) = box11987_12_gram40_run96 :=
  run_from_eq row11987Orientation.signs 32 73 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b1708170217084508250873051b8a3b7b27681b580b57285b085b875a875b375517460748254b154b0547183807360b24071b25176b06470b3704270b17081702170b45087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085b375b054605253705120 box11987_12_gram40_run0_eq (run_from_eq row11987Orientation.signs 32 41 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b1708170217084508250873051b8a3b7b27681b580b57285b085b875a875b375517460748254b154b0547183807360b24071b25176b06470b3704270b17081702170b45087308130 box11987_12_gram40_run32_eq (run_from_eq row11987Orientation.signs 32 9 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b170817021708450 box11987_12_gram40_run64_eq (box11987_12_gram40_run96_eq)))

def box11987_12_gram40 : Tree 12 := .close 105 0x706460b276424071b25176b064704270b170217074ba51b8649842b6b27681b57285b085b875b1a48694517460748254b054a1837183807360b24071b25186b076b0b480847064704270b1708170217084508250873051b8a3b7b27681b580b57285b085b875a875b375517460748254b154b0547183807360b24071b25176b06470b3704270b17081702170b45087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085b375b054605253705120
private theorem box11987_12_gram40_checked : box11987_12_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram40_run (by decide +kernel)

def box11987_12_gram38 : Tree 12 := .split 10 0x54bab470b073b375427053a8a875407153708730 0 5 (128958242258863) box11987_12_gram39 box11987_12_gram40
private theorem box11987_12_gram38_checked : box11987_12_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram38_run box11987_12_gram38_left_eq box11987_12_gram38_right_eq box11987_12_gram39_checked box11987_12_gram40_checked

private def box11987_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram37_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054534054bab47053a8a8754071517087507130))).map Grid.toRows)
private def box11987_12_gram41_run0 : Option (Grid 12) := box11987_12_gram41_run0Rows.map Grid.ofRows
private theorem box11987_12_gram41_run0_eq : (box11987_12_gram37_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054534054bab47053a8a8754071517087507130)) = box11987_12_gram41_run0 := by decide +kernel

private theorem box11987_12_gram41_run : box11987_12_gram37_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054534054bab47053a8a8754071517087507130) = box11987_12_gram41_run0 :=
  box11987_12_gram41_run0_eq

private def box11987_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram41_run0 0 0 0 5 (128958242258863) false).map Grid.toRows)
private def box11987_12_gram41_left : Option (Grid 12) := box11987_12_gram41_leftRows.map Grid.ofRows
private theorem box11987_12_gram41_left_eq : splitChild? row11987Orientation.signs box11987_12_gram41_run0 0 0 0 5 (128958242258863) false = box11987_12_gram41_left := by decide +kernel

private def box11987_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram41_run0 0 0 0 5 (128958242258863) true).map Grid.toRows)
private def box11987_12_gram41_right : Option (Grid 12) := box11987_12_gram41_rightRows.map Grid.ofRows
private theorem box11987_12_gram41_right_eq : splitChild? row11987Orientation.signs box11987_12_gram41_run0 0 0 0 5 (128958242258863) true = box11987_12_gram41_right := by decide +kernel

private def box11987_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram41_left.bind (run row11987Orientation.signs 32 0x76b2b25151b8b276b1a490a4a983a18376b2b25151b8b27681b5a875b1a4a18376b2b251a0b7b27687b5b1708170b850b4508450825054ba51b881b580b5b1a45174b054a1838170b850b450))).map Grid.toRows)
private def box11987_12_gram42_run0 : Option (Grid 12) := box11987_12_gram42_run0Rows.map Grid.ofRows
private theorem box11987_12_gram42_run0_eq : (box11987_12_gram41_left.bind (run row11987Orientation.signs 32 0x76b2b25151b8b276b1a490a4a983a18376b2b25151b8b27681b5a875b1a4a18376b2b251a0b7b27687b5b1708170b850b4508450825054ba51b881b580b5b1a45174b054a1838170b850b450)) = box11987_12_gram42_run0 := by decide +kernel

private def box11987_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram42_run0.bind (run row11987Orientation.signs 6 0x76b2b25151b8b276b1a490a4))).map Grid.toRows)
private def box11987_12_gram42_run32 : Option (Grid 12) := box11987_12_gram42_run32Rows.map Grid.ofRows
private theorem box11987_12_gram42_run32_eq : (box11987_12_gram42_run0.bind (run row11987Orientation.signs 6 0x76b2b25151b8b276b1a490a4)) = box11987_12_gram42_run32 := by decide +kernel

private theorem box11987_12_gram42_run : box11987_12_gram41_left.bind (run row11987Orientation.signs 38 0x76b2b25151b8b276b1a490a4a983a18376b2b25151b8b27681b5a875b1a4a18376b2b251a0b7b27687b5b1708170b850b4508450825054ba51b881b580b5b1a45174b054a1838170b850b450) = box11987_12_gram42_run32 :=
  run_from_eq row11987Orientation.signs 32 6 0x76b2b25151b8b276b1a490a4a983a18376b2b25151b8b27681b5a875b1a4a18376b2b251a0b7b27687b5b1708170b850b4508450825054ba51b881b580b5b1a45174b054a1838170b850b450 box11987_12_gram42_run0_eq (box11987_12_gram42_run32_eq)

private def box11987_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram42_run32 0 0 0 7 (60669285584106) false).map Grid.toRows)
private def box11987_12_gram42_left : Option (Grid 12) := box11987_12_gram42_leftRows.map Grid.ofRows
private theorem box11987_12_gram42_left_eq : splitChild? row11987Orientation.signs box11987_12_gram42_run32 0 0 0 7 (60669285584106) false = box11987_12_gram42_left := by decide +kernel

private def box11987_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram42_run32 0 0 0 7 (60669285584106) true).map Grid.toRows)
private def box11987_12_gram42_right : Option (Grid 12) := box11987_12_gram42_rightRows.map Grid.ofRows
private theorem box11987_12_gram42_right_eq : splitChild? row11987Orientation.signs box11987_12_gram42_run32 0 0 0 7 (60669285584106) true = box11987_12_gram42_right := by decide +kernel

private def box11987_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram42_left.bind (run row11987Orientation.signs 32 0xb08680b58694607460b26472643276b063b084706470b37042703270b2507250431063b742b6b285b475b075407550748254b05476b2607242714071b470847064705470b3702170745072507130))).map Grid.toRows)
private def box11987_12_gram43_run0 : Option (Grid 12) := box11987_12_gram43_run0Rows.map Grid.ofRows
private theorem box11987_12_gram43_run0_eq : (box11987_12_gram42_left.bind (run row11987Orientation.signs 32 0xb08680b58694607460b26472643276b063b084706470b37042703270b2507250431063b742b6b285b475b075407550748254b05476b2607242714071b470847064705470b3702170745072507130)) = box11987_12_gram43_run0 := by decide +kernel

private def box11987_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram43_run0.bind (run row11987Orientation.signs 7 0xb08680b58694607460b264726432))).map Grid.toRows)
private def box11987_12_gram43_run32 : Option (Grid 12) := box11987_12_gram43_run32Rows.map Grid.ofRows
private theorem box11987_12_gram43_run32_eq : (box11987_12_gram43_run0.bind (run row11987Orientation.signs 7 0xb08680b58694607460b264726432)) = box11987_12_gram43_run32 := by decide +kernel

private theorem box11987_12_gram43_run : box11987_12_gram42_left.bind (run row11987Orientation.signs 39 0xb08680b58694607460b26472643276b063b084706470b37042703270b2507250431063b742b6b285b475b075407550748254b05476b2607242714071b470847064705470b3702170745072507130) = box11987_12_gram43_run32 :=
  run_from_eq row11987Orientation.signs 32 7 0xb08680b58694607460b26472643276b063b084706470b37042703270b2507250431063b742b6b285b475b075407550748254b05476b2607242714071b470847064705470b3702170745072507130 box11987_12_gram43_run0_eq (box11987_12_gram43_run32_eq)

def box11987_12_gram43 : Tree 12 := .close 39 0xb08680b58694607460b26472643276b063b084706470b37042703270b2507250431063b742b6b285b475b075407550748254b05476b2607242714071b470847064705470b3702170745072507130
private theorem box11987_12_gram43_checked : box11987_12_gram43.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram43_run (by decide +kernel)

private def box11987_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram42_right.bind (run row11987Orientation.signs 26 0x429892b6b985928582544271b25195808470b1702170b8508450825080b57285908451748254b054427140718470217087507130))).map Grid.toRows)
private def box11987_12_gram44_run0 : Option (Grid 12) := box11987_12_gram44_run0Rows.map Grid.ofRows
private theorem box11987_12_gram44_run0_eq : (box11987_12_gram42_right.bind (run row11987Orientation.signs 26 0x429892b6b985928582544271b25195808470b1702170b8508450825080b57285908451748254b054427140718470217087507130)) = box11987_12_gram44_run0 := by decide +kernel

private theorem box11987_12_gram44_run : box11987_12_gram42_right.bind (run row11987Orientation.signs 26 0x429892b6b985928582544271b25195808470b1702170b8508450825080b57285908451748254b054427140718470217087507130) = box11987_12_gram44_run0 :=
  box11987_12_gram44_run0_eq

def box11987_12_gram44 : Tree 12 := .close 26 0x429892b6b985928582544271b25195808470b1702170b8508450825080b57285908451748254b054427140718470217087507130
private theorem box11987_12_gram44_checked : box11987_12_gram44.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram44_run (by decide +kernel)

def box11987_12_gram42 : Tree 12 := .split 38 0x76b2b25151b8b276b1a490a4a983a18376b2b25151b8b27681b5a875b1a4a18376b2b251a0b7b27687b5b1708170b850b4508450825054ba51b881b580b5b1a45174b054a1838170b850b450 0 7 (60669285584106) box11987_12_gram43 box11987_12_gram44
private theorem box11987_12_gram42_checked : box11987_12_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram42_run box11987_12_gram42_left_eq box11987_12_gram42_right_eq box11987_12_gram43_checked box11987_12_gram44_checked

private def box11987_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram41_right.bind (run row11987Orientation.signs 28 0xb096b9859084607460b2407176b074a0958084708450b250713095a890a8b27680b570a5b085a085b875a875b07590848073847087508450))).map Grid.toRows)
private def box11987_12_gram45_run0 : Option (Grid 12) := box11987_12_gram45_run0Rows.map Grid.ofRows
private theorem box11987_12_gram45_run0_eq : (box11987_12_gram41_right.bind (run row11987Orientation.signs 28 0xb096b9859084607460b2407176b074a0958084708450b250713095a890a8b27680b570a5b085a085b875a875b07590848073847087508450)) = box11987_12_gram45_run0 := by decide +kernel

private theorem box11987_12_gram45_run : box11987_12_gram41_right.bind (run row11987Orientation.signs 28 0xb096b9859084607460b2407176b074a0958084708450b250713095a890a8b27680b570a5b085a085b875a875b07590848073847087508450) = box11987_12_gram45_run0 :=
  box11987_12_gram45_run0_eq

def box11987_12_gram45 : Tree 12 := .close 28 0xb096b9859084607460b2407176b074a0958084708450b250713095a890a8b27680b570a5b085a085b875a875b07590848073847087508450
private theorem box11987_12_gram45_checked : box11987_12_gram45.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram45_run (by decide +kernel)

def box11987_12_gram41 : Tree 12 := .split 16 0x90a4a983a3b7a0b780b5b375b054534054bab47053a8a8754071517087507130 0 5 (128958242258863) box11987_12_gram42 box11987_12_gram45
private theorem box11987_12_gram41_checked : box11987_12_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram41_run box11987_12_gram41_left_eq box11987_12_gram41_right_eq box11987_12_gram42_checked box11987_12_gram45_checked

def box11987_12_gram37 : Tree 12 := .split 0 0x0 0 7 (50663729557993) box11987_12_gram38 box11987_12_gram41
private theorem box11987_12_gram37_checked : box11987_12_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram37_run box11987_12_gram37_left_eq box11987_12_gram37_right_eq box11987_12_gram38_checked box11987_12_gram41_checked

private def box11987_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram36_right.bind (run row11987Orientation.signs 3 0x513053878750))).map Grid.toRows)
private def box11987_12_gram46_run0 : Option (Grid 12) := box11987_12_gram46_run0Rows.map Grid.ofRows
private theorem box11987_12_gram46_run0_eq : (box11987_12_gram36_right.bind (run row11987Orientation.signs 3 0x513053878750)) = box11987_12_gram46_run0 := by decide +kernel

private theorem box11987_12_gram46_run : box11987_12_gram36_right.bind (run row11987Orientation.signs 3 0x513053878750) = box11987_12_gram46_run0 :=
  box11987_12_gram46_run0_eq

def box11987_12_gram46 : Tree 12 := .close 3 0x513053878750
private theorem box11987_12_gram46_checked : box11987_12_gram46.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram46_run (by decide +kernel)

def box11987_12_gram36 : Tree 12 := .split 2 0x42102170 0 5 (144197499945275) box11987_12_gram37 box11987_12_gram46
private theorem box11987_12_gram36_checked : box11987_12_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram36_run box11987_12_gram36_left_eq box11987_12_gram36_right_eq box11987_12_gram37_checked box11987_12_gram46_checked

private def box11987_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram35_right.bind (run row11987Orientation.signs 32 0x84bab27690a48073407176b0a980b480713084ba70a590a480734071a980b470713050b8a0b770a5b07590a4807350b870a5b07595a853a850b7b875a8758750))).map Grid.toRows)
private def box11987_12_gram47_run0 : Option (Grid 12) := box11987_12_gram47_run0Rows.map Grid.ofRows
private theorem box11987_12_gram47_run0_eq : (box11987_12_gram35_right.bind (run row11987Orientation.signs 32 0x84bab27690a48073407176b0a980b480713084ba70a590a480734071a980b470713050b8a0b770a5b07590a4807350b870a5b07595a853a850b7b875a8758750)) = box11987_12_gram47_run0 := by decide +kernel

private theorem box11987_12_gram47_run : box11987_12_gram35_right.bind (run row11987Orientation.signs 32 0x84bab27690a48073407176b0a980b480713084ba70a590a480734071a980b470713050b8a0b770a5b07590a4807350b870a5b07595a853a850b7b875a8758750) = box11987_12_gram47_run0 :=
  box11987_12_gram47_run0_eq

private def box11987_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram47_run0 0 0 0 5 (128141026349989) false).map Grid.toRows)
private def box11987_12_gram47_left : Option (Grid 12) := box11987_12_gram47_leftRows.map Grid.ofRows
private theorem box11987_12_gram47_left_eq : splitChild? row11987Orientation.signs box11987_12_gram47_run0 0 0 0 5 (128141026349989) false = box11987_12_gram47_left := by decide +kernel

private def box11987_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram47_run0 0 0 0 5 (128141026349989) true).map Grid.toRows)
private def box11987_12_gram47_right : Option (Grid 12) := box11987_12_gram47_rightRows.map Grid.ofRows
private theorem box11987_12_gram47_right_eq : splitChild? row11987Orientation.signs box11987_12_gram47_run0 0 0 0 5 (128141026349989) true = box11987_12_gram47_right := by decide +kernel

private def box11987_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram47_left.bind (run row11987Orientation.signs 27 0xa092905292a0a94092b690b6b9859084807360b2607240719580b250a250713084ba74bab27670a5b075a075908476b2b4808450b250))).map Grid.toRows)
private def box11987_12_gram48_run0 : Option (Grid 12) := box11987_12_gram48_run0Rows.map Grid.ofRows
private theorem box11987_12_gram48_run0_eq : (box11987_12_gram47_left.bind (run row11987Orientation.signs 27 0xa092905292a0a94092b690b6b9859084807360b2607240719580b250a250713084ba74bab27670a5b075a075908476b2b4808450b250)) = box11987_12_gram48_run0 := by decide +kernel

private theorem box11987_12_gram48_run : box11987_12_gram47_left.bind (run row11987Orientation.signs 27 0xa092905292a0a94092b690b6b9859084807360b2607240719580b250a250713084ba74bab27670a5b075a075908476b2b4808450b250) = box11987_12_gram48_run0 :=
  box11987_12_gram48_run0_eq

def box11987_12_gram48 : Tree 12 := .close 27 0xa092905292a0a94092b690b6b9859084807360b2607240719580b250a250713084ba74bab27670a5b075a075908476b2b4808450b250
private theorem box11987_12_gram48_checked : box11987_12_gram48.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram48_run (by decide +kernel)

private def box11987_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram47_right.bind (run row11987Orientation.signs 1 0x7350))).map Grid.toRows)
private def box11987_12_gram49_run0 : Option (Grid 12) := box11987_12_gram49_run0Rows.map Grid.ofRows
private theorem box11987_12_gram49_run0_eq : (box11987_12_gram47_right.bind (run row11987Orientation.signs 1 0x7350)) = box11987_12_gram49_run0 := by decide +kernel

private theorem box11987_12_gram49_run : box11987_12_gram47_right.bind (run row11987Orientation.signs 1 0x7350) = box11987_12_gram49_run0 :=
  box11987_12_gram49_run0_eq

def box11987_12_gram49 : Tree 12 := .close 1 0x7350
private theorem box11987_12_gram49_checked : box11987_12_gram49.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram49_run (by decide +kernel)

def box11987_12_gram47 : Tree 12 := .split 32 0x84bab27690a48073407176b0a980b480713084ba70a590a480734071a980b470713050b8a0b770a5b07590a4807350b870a5b07595a853a850b7b875a8758750 0 5 (128141026349989) box11987_12_gram48 box11987_12_gram49
private theorem box11987_12_gram47_checked : box11987_12_gram47.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram47_run box11987_12_gram47_left_eq box11987_12_gram47_right_eq box11987_12_gram48_checked box11987_12_gram49_checked

def box11987_12_gram35 : Tree 12 := .split 9 0xb075548084704071b085a085b87560528750 0 7 (70674841610219) box11987_12_gram36 box11987_12_gram47
theorem box11987_12_gram35_checked : box11987_12_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram35_run box11987_12_gram35_left_eq box11987_12_gram35_right_eq box11987_12_gram36_checked box11987_12_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
