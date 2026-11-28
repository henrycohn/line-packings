module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box07.Bounds

/-! # Gram checks for row 11987 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram0_right.bind (run row11987Orientation.signs 6 0x407170a5b085a085b0756052))).map Grid.toRows)
private def box11987_7_gram28_run0 : Option (Grid 12) := box11987_7_gram28_run0Rows.map Grid.ofRows
private theorem box11987_7_gram28_run0_eq : (box11987_7_gram0_right.bind (run row11987Orientation.signs 6 0x407170a5b085a085b0756052)) = box11987_7_gram28_run0 := by decide +kernel

private theorem box11987_7_gram28_run : box11987_7_gram0_right.bind (run row11987Orientation.signs 6 0x407170a5b085a085b0756052) = box11987_7_gram28_run0 :=
  box11987_7_gram28_run0_eq

private def box11987_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram28_run0 0 0 0 7 (74868623212418) false).map Grid.toRows)
private def box11987_7_gram28_left : Option (Grid 12) := box11987_7_gram28_leftRows.map Grid.ofRows
private theorem box11987_7_gram28_left_eq : splitChild? row11987Orientation.signs box11987_7_gram28_run0 0 0 0 7 (74868623212418) false = box11987_7_gram28_left := by decide +kernel

private def box11987_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram28_run0 0 0 0 7 (74868623212418) true).map Grid.toRows)
private def box11987_7_gram28_right : Option (Grid 12) := box11987_7_gram28_rightRows.map Grid.ofRows
private theorem box11987_7_gram28_right_eq : splitChild? row11987Orientation.signs box11987_7_gram28_run0 0 0 0 7 (74868623212418) true = box11987_7_gram28_right := by decide +kernel

private def box11987_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram28_left.bind (run row11987Orientation.signs 18 0x50b8b05450b8b05454bab875b3758753b47053404310421054ba40715480b47084702170))).map Grid.toRows)
private def box11987_7_gram29_run0 : Option (Grid 12) := box11987_7_gram29_run0Rows.map Grid.ofRows
private theorem box11987_7_gram29_run0_eq : (box11987_7_gram28_left.bind (run row11987Orientation.signs 18 0x50b8b05450b8b05454bab875b3758753b47053404310421054ba40715480b47084702170)) = box11987_7_gram29_run0 := by decide +kernel

private theorem box11987_7_gram29_run : box11987_7_gram28_left.bind (run row11987Orientation.signs 18 0x50b8b05450b8b05454bab875b3758753b47053404310421054ba40715480b47084702170) = box11987_7_gram29_run0 :=
  box11987_7_gram29_run0_eq

private def box11987_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram29_run0 0 0 0 5 (150806105991575) false).map Grid.toRows)
private def box11987_7_gram29_left : Option (Grid 12) := box11987_7_gram29_leftRows.map Grid.ofRows
private theorem box11987_7_gram29_left_eq : splitChild? row11987Orientation.signs box11987_7_gram29_run0 0 0 0 5 (150806105991575) false = box11987_7_gram29_left := by decide +kernel

private def box11987_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram29_run0 0 0 0 5 (150806105991575) true).map Grid.toRows)
private def box11987_7_gram29_right : Option (Grid 12) := box11987_7_gram29_rightRows.map Grid.ofRows
private theorem box11987_7_gram29_right_eq : splitChild? row11987Orientation.signs box11987_7_gram29_run0 0 0 0 5 (150806105991575) true = box11987_7_gram29_right := by decide +kernel

private theorem box11987_7_gram30_run : box11987_7_gram29_left.bind (run row11987Orientation.signs 0 0x0) = box11987_7_gram29_left :=
  run_from_zero row11987Orientation.signs 0 box11987_7_gram29_left

private def box11987_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram29_left 0 0 0 7 (50202419288215) false).map Grid.toRows)
private def box11987_7_gram30_left : Option (Grid 12) := box11987_7_gram30_leftRows.map Grid.ofRows
private theorem box11987_7_gram30_left_eq : splitChild? row11987Orientation.signs box11987_7_gram29_left 0 0 0 7 (50202419288215) false = box11987_7_gram30_left := by decide +kernel

private def box11987_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram29_left 0 0 0 7 (50202419288215) true).map Grid.toRows)
private def box11987_7_gram30_right : Option (Grid 12) := box11987_7_gram30_rightRows.map Grid.ofRows
private theorem box11987_7_gram30_right_eq : splitChild? row11987Orientation.signs box11987_7_gram29_left 0 0 0 7 (50202419288215) true = box11987_7_gram30_right := by decide +kernel

private def box11987_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram30_left.bind (run row11987Orientation.signs 4 0x514054ba4071b470))).map Grid.toRows)
private def box11987_7_gram31_run0 : Option (Grid 12) := box11987_7_gram31_run0Rows.map Grid.ofRows
private theorem box11987_7_gram31_run0_eq : (box11987_7_gram30_left.bind (run row11987Orientation.signs 4 0x514054ba4071b470)) = box11987_7_gram31_run0 := by decide +kernel

private theorem box11987_7_gram31_run : box11987_7_gram30_left.bind (run row11987Orientation.signs 4 0x514054ba4071b470) = box11987_7_gram31_run0 :=
  box11987_7_gram31_run0_eq

private def box11987_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram31_run0 0 0 0 5 (131997195287002) false).map Grid.toRows)
private def box11987_7_gram31_left : Option (Grid 12) := box11987_7_gram31_leftRows.map Grid.ofRows
private theorem box11987_7_gram31_left_eq : splitChild? row11987Orientation.signs box11987_7_gram31_run0 0 0 0 5 (131997195287002) false = box11987_7_gram31_left := by decide +kernel

private def box11987_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram31_run0 0 0 0 5 (131997195287002) true).map Grid.toRows)
private def box11987_7_gram31_right : Option (Grid 12) := box11987_7_gram31_rightRows.map Grid.ofRows
private theorem box11987_7_gram31_right_eq : splitChild? row11987Orientation.signs box11987_7_gram31_run0 0 0 0 5 (131997195287002) true = box11987_7_gram31_right := by decide +kernel

private def box11987_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram31_left.bind (run row11987Orientation.signs 2 0x54707450))).map Grid.toRows)
private def box11987_7_gram32_run0 : Option (Grid 12) := box11987_7_gram32_run0Rows.map Grid.ofRows
private theorem box11987_7_gram32_run0_eq : (box11987_7_gram31_left.bind (run row11987Orientation.signs 2 0x54707450)) = box11987_7_gram32_run0 := by decide +kernel

private theorem box11987_7_gram32_run : box11987_7_gram31_left.bind (run row11987Orientation.signs 2 0x54707450) = box11987_7_gram32_run0 :=
  box11987_7_gram32_run0_eq

def box11987_7_gram32 : Tree 12 := .close 2 0x54707450
private theorem box11987_7_gram32_checked : box11987_7_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram32_run (by decide +kernel)

private def box11987_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram31_right.bind (run row11987Orientation.signs 32 0x6540652060b86498869460b2b25186b05480847064702170b8508450b13051b8b27681b580b5b3756074b154b054518376b0b480548084708170b850845053408730b13053a880b5b085a8755174b054607260525480b47084708750))).map Grid.toRows)
private def box11987_7_gram33_run0 : Option (Grid 12) := box11987_7_gram33_run0Rows.map Grid.ofRows
private theorem box11987_7_gram33_run0_eq : (box11987_7_gram31_right.bind (run row11987Orientation.signs 32 0x6540652060b86498869460b2b25186b05480847064702170b8508450b13051b8b27681b580b5b3756074b154b054518376b0b480548084708170b850845053408730b13053a880b5b085a8755174b054607260525480b47084708750)) = box11987_7_gram33_run0 := by decide +kernel

private def box11987_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram33_run0.bind (run row11987Orientation.signs 14 0x6540652060b86498869460b2b25186b05480847064702170b8508450))).map Grid.toRows)
private def box11987_7_gram33_run32 : Option (Grid 12) := box11987_7_gram33_run32Rows.map Grid.ofRows
private theorem box11987_7_gram33_run32_eq : (box11987_7_gram33_run0.bind (run row11987Orientation.signs 14 0x6540652060b86498869460b2b25186b05480847064702170b8508450)) = box11987_7_gram33_run32 := by decide +kernel

private theorem box11987_7_gram33_run : box11987_7_gram31_right.bind (run row11987Orientation.signs 46 0x6540652060b86498869460b2b25186b05480847064702170b8508450b13051b8b27681b580b5b3756074b154b054518376b0b480548084708170b850845053408730b13053a880b5b085a8755174b054607260525480b47084708750) = box11987_7_gram33_run32 :=
  run_from_eq row11987Orientation.signs 32 14 0x6540652060b86498869460b2b25186b05480847064702170b8508450b13051b8b27681b580b5b3756074b154b054518376b0b480548084708170b850845053408730b13053a880b5b085a8755174b054607260525480b47084708750 box11987_7_gram33_run0_eq (box11987_7_gram33_run32_eq)

def box11987_7_gram33 : Tree 12 := .close 46 0x6540652060b86498869460b2b25186b05480847064702170b8508450b13051b8b27681b580b5b3756074b154b054518376b0b480548084708170b850845053408730b13053a880b5b085a8755174b054607260525480b47084708750
private theorem box11987_7_gram33_checked : box11987_7_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram33_run (by decide +kernel)

def box11987_7_gram31 : Tree 12 := .split 4 0x514054ba4071b470 0 5 (131997195287002) box11987_7_gram32 box11987_7_gram33
private theorem box11987_7_gram31_checked : box11987_7_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram31_run box11987_7_gram31_left_eq box11987_7_gram31_right_eq box11987_7_gram32_checked box11987_7_gram33_checked

private def box11987_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram30_right.bind (run row11987Orientation.signs 5 0x90a4a074607240717130))).map Grid.toRows)
private def box11987_7_gram34_run0 : Option (Grid 12) := box11987_7_gram34_run0Rows.map Grid.ofRows
private theorem box11987_7_gram34_run0_eq : (box11987_7_gram30_right.bind (run row11987Orientation.signs 5 0x90a4a074607240717130)) = box11987_7_gram34_run0 := by decide +kernel

private theorem box11987_7_gram34_run : box11987_7_gram30_right.bind (run row11987Orientation.signs 5 0x90a4a074607240717130) = box11987_7_gram34_run0 :=
  box11987_7_gram34_run0_eq

private def box11987_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram34_run0 0 0 0 5 (131997195287002) false).map Grid.toRows)
private def box11987_7_gram34_left : Option (Grid 12) := box11987_7_gram34_leftRows.map Grid.ofRows
private theorem box11987_7_gram34_left_eq : splitChild? row11987Orientation.signs box11987_7_gram34_run0 0 0 0 5 (131997195287002) false = box11987_7_gram34_left := by decide +kernel

private def box11987_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram34_run0 0 0 0 5 (131997195287002) true).map Grid.toRows)
private def box11987_7_gram34_right : Option (Grid 12) := box11987_7_gram34_rightRows.map Grid.ofRows
private theorem box11987_7_gram34_right_eq : splitChild? row11987Orientation.signs box11987_7_gram34_run0 0 0 0 5 (131997195287002) true = box11987_7_gram34_right := by decide +kernel

private def box11987_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram34_left.bind (run row11987Orientation.signs 17 0xb85054ba87b5b05476b2b850b45054bab276b05476b2b45054bab2a7b276b450a250))).map Grid.toRows)
private def box11987_7_gram35_run0 : Option (Grid 12) := box11987_7_gram35_run0Rows.map Grid.ofRows
private theorem box11987_7_gram35_run0_eq : (box11987_7_gram34_left.bind (run row11987Orientation.signs 17 0xb85054ba87b5b05476b2b850b45054bab276b05476b2b45054bab2a7b276b450a250)) = box11987_7_gram35_run0 := by decide +kernel

private theorem box11987_7_gram35_run : box11987_7_gram34_left.bind (run row11987Orientation.signs 17 0xb85054ba87b5b05476b2b850b45054bab276b05476b2b45054bab2a7b276b450a250) = box11987_7_gram35_run0 :=
  box11987_7_gram35_run0_eq

private def box11987_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram35_run0 0 0 0 7 (62535521250316) false).map Grid.toRows)
private def box11987_7_gram35_left : Option (Grid 12) := box11987_7_gram35_leftRows.map Grid.ofRows
private theorem box11987_7_gram35_left_eq : splitChild? row11987Orientation.signs box11987_7_gram35_run0 0 0 0 7 (62535521250316) false = box11987_7_gram35_left := by decide +kernel

private def box11987_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram35_run0 0 0 0 7 (62535521250316) true).map Grid.toRows)
private def box11987_7_gram35_right : Option (Grid 12) := box11987_7_gram35_rightRows.map Grid.ofRows
private theorem box11987_7_gram35_right_eq : splitChild? row11987Orientation.signs box11987_7_gram35_run0 0 0 0 7 (62535521250316) true = box11987_7_gram35_right := by decide +kernel

private def box11987_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram35_left.bind (run row11987Orientation.signs 18 0x542042b6b4a5b28540755074825442714071823184706470547081702170745072507130))).map Grid.toRows)
private def box11987_7_gram36_run0 : Option (Grid 12) := box11987_7_gram36_run0Rows.map Grid.ofRows
private theorem box11987_7_gram36_run0_eq : (box11987_7_gram35_left.bind (run row11987Orientation.signs 18 0x542042b6b4a5b28540755074825442714071823184706470547081702170745072507130)) = box11987_7_gram36_run0 := by decide +kernel

private theorem box11987_7_gram36_run : box11987_7_gram35_left.bind (run row11987Orientation.signs 18 0x542042b6b4a5b28540755074825442714071823184706470547081702170745072507130) = box11987_7_gram36_run0 :=
  box11987_7_gram36_run0_eq

def box11987_7_gram36 : Tree 12 := .close 18 0x542042b6b4a5b28540755074825442714071823184706470547081702170745072507130
private theorem box11987_7_gram36_checked : box11987_7_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram36_run (by decide +kernel)

private def box11987_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram35_right.bind (run row11987Orientation.signs 32 0xb296b985b285825482a392439580b850a25095a8a3b7a0b742b6a875b37593849084b05480735480b470847064708450534043104271407143703270217087507130))).map Grid.toRows)
private def box11987_7_gram37_run0 : Option (Grid 12) := box11987_7_gram37_run0Rows.map Grid.ofRows
private theorem box11987_7_gram37_run0_eq : (box11987_7_gram35_right.bind (run row11987Orientation.signs 32 0xb296b985b285825482a392439580b850a25095a8a3b7a0b742b6a875b37593849084b05480735480b470847064708450534043104271407143703270217087507130)) = box11987_7_gram37_run0 := by decide +kernel

private def box11987_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram37_run0.bind (run row11987Orientation.signs 1 0xb296))).map Grid.toRows)
private def box11987_7_gram37_run32 : Option (Grid 12) := box11987_7_gram37_run32Rows.map Grid.ofRows
private theorem box11987_7_gram37_run32_eq : (box11987_7_gram37_run0.bind (run row11987Orientation.signs 1 0xb296)) = box11987_7_gram37_run32 := by decide +kernel

private theorem box11987_7_gram37_run : box11987_7_gram35_right.bind (run row11987Orientation.signs 33 0xb296b985b285825482a392439580b850a25095a8a3b7a0b742b6a875b37593849084b05480735480b470847064708450534043104271407143703270217087507130) = box11987_7_gram37_run32 :=
  run_from_eq row11987Orientation.signs 32 1 0xb296b985b285825482a392439580b850a25095a8a3b7a0b742b6a875b37593849084b05480735480b470847064708450534043104271407143703270217087507130 box11987_7_gram37_run0_eq (box11987_7_gram37_run32_eq)

def box11987_7_gram37 : Tree 12 := .close 33 0xb296b985b285825482a392439580b850a25095a8a3b7a0b742b6a875b37593849084b05480735480b470847064708450534043104271407143703270217087507130
private theorem box11987_7_gram37_checked : box11987_7_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram37_run (by decide +kernel)

def box11987_7_gram35 : Tree 12 := .split 17 0xb85054ba87b5b05476b2b850b45054bab276b05476b2b45054bab2a7b276b450a250 0 7 (62535521250316) box11987_7_gram36 box11987_7_gram37
private theorem box11987_7_gram35_checked : box11987_7_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram35_run box11987_7_gram35_left_eq box11987_7_gram35_right_eq box11987_7_gram36_checked box11987_7_gram37_checked

private def box11987_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram34_right.bind (run row11987Orientation.signs 21 0xb096b9859084607460b276b095808450b25090a8b27680b5b085a085b875a875b0759084847087508450))).map Grid.toRows)
private def box11987_7_gram38_run0 : Option (Grid 12) := box11987_7_gram38_run0Rows.map Grid.ofRows
private theorem box11987_7_gram38_run0_eq : (box11987_7_gram34_right.bind (run row11987Orientation.signs 21 0xb096b9859084607460b276b095808450b25090a8b27680b5b085a085b875a875b0759084847087508450)) = box11987_7_gram38_run0 := by decide +kernel

private theorem box11987_7_gram38_run : box11987_7_gram34_right.bind (run row11987Orientation.signs 21 0xb096b9859084607460b276b095808450b25090a8b27680b5b085a085b875a875b0759084847087508450) = box11987_7_gram38_run0 :=
  box11987_7_gram38_run0_eq

def box11987_7_gram38 : Tree 12 := .close 21 0xb096b9859084607460b276b095808450b25090a8b27680b5b085a085b875a875b0759084847087508450
private theorem box11987_7_gram38_checked : box11987_7_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram38_run (by decide +kernel)

def box11987_7_gram34 : Tree 12 := .split 5 0x90a4a074607240717130 0 5 (131997195287002) box11987_7_gram35 box11987_7_gram38
private theorem box11987_7_gram34_checked : box11987_7_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram34_run box11987_7_gram34_left_eq box11987_7_gram34_right_eq box11987_7_gram35_checked box11987_7_gram38_checked

def box11987_7_gram30 : Tree 12 := .split 0 0x0 0 7 (50202419288215) box11987_7_gram31 box11987_7_gram34
private theorem box11987_7_gram30_checked : box11987_7_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram30_run box11987_7_gram30_left_eq box11987_7_gram30_right_eq box11987_7_gram31_checked box11987_7_gram34_checked

private def box11987_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram29_right.bind (run row11987Orientation.signs 15 0x431043baa3b740a770b5b385b085a085b375b075b4534351548053405130))).map Grid.toRows)
private def box11987_7_gram39_run0 : Option (Grid 12) := box11987_7_gram39_run0Rows.map Grid.ofRows
private theorem box11987_7_gram39_run0_eq : (box11987_7_gram29_right.bind (run row11987Orientation.signs 15 0x431043baa3b740a770b5b385b085a085b375b075b4534351548053405130)) = box11987_7_gram39_run0 := by decide +kernel

private theorem box11987_7_gram39_run : box11987_7_gram29_right.bind (run row11987Orientation.signs 15 0x431043baa3b740a770b5b385b085a085b375b075b4534351548053405130) = box11987_7_gram39_run0 :=
  box11987_7_gram39_run0_eq

def box11987_7_gram39 : Tree 12 := .close 15 0x431043baa3b740a770b5b385b085a085b375b075b4534351548053405130
private theorem box11987_7_gram39_checked : box11987_7_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram39_run (by decide +kernel)

def box11987_7_gram29 : Tree 12 := .split 18 0x50b8b05450b8b05454bab875b3758753b47053404310421054ba40715480b47084702170 0 5 (150806105991575) box11987_7_gram30 box11987_7_gram39
private theorem box11987_7_gram29_checked : box11987_7_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram29_run box11987_7_gram29_left_eq box11987_7_gram29_right_eq box11987_7_gram30_checked box11987_7_gram39_checked

private def box11987_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram28_right.bind (run row11987Orientation.signs 31 0x90a44071a9807130a0b770a5b07590a4807350b8a0b770a5b075407182a042a0a980a25050b895a8a0b770a5b875a875b07590a4a0748073507287507130))).map Grid.toRows)
private def box11987_7_gram40_run0 : Option (Grid 12) := box11987_7_gram40_run0Rows.map Grid.ofRows
private theorem box11987_7_gram40_run0_eq : (box11987_7_gram28_right.bind (run row11987Orientation.signs 31 0x90a44071a9807130a0b770a5b07590a4807350b8a0b770a5b075407182a042a0a980a25050b895a8a0b770a5b875a875b07590a4a0748073507287507130)) = box11987_7_gram40_run0 := by decide +kernel

private theorem box11987_7_gram40_run : box11987_7_gram28_right.bind (run row11987Orientation.signs 31 0x90a44071a9807130a0b770a5b07590a4807350b8a0b770a5b075407182a042a0a980a25050b895a8a0b770a5b875a875b07590a4a0748073507287507130) = box11987_7_gram40_run0 :=
  box11987_7_gram40_run0_eq

private def box11987_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram40_run0 0 0 0 5 (129643192576418) false).map Grid.toRows)
private def box11987_7_gram40_left : Option (Grid 12) := box11987_7_gram40_leftRows.map Grid.ofRows
private theorem box11987_7_gram40_left_eq : splitChild? row11987Orientation.signs box11987_7_gram40_run0 0 0 0 5 (129643192576418) false = box11987_7_gram40_left := by decide +kernel

private def box11987_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram40_run0 0 0 0 5 (129643192576418) true).map Grid.toRows)
private def box11987_7_gram40_right : Option (Grid 12) := box11987_7_gram40_rightRows.map Grid.ofRows
private theorem box11987_7_gram40_right_eq : splitChild? row11987Orientation.signs box11987_7_gram40_run0 0 0 0 5 (129643192576418) true = box11987_7_gram40_right := by decide +kernel

private def box11987_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram40_left.bind (run row11987Orientation.signs 23 0x429892b6b985b2859285958084708450825042509084807340718470713074ba54ba70a590a454a0a980b4808450))).map Grid.toRows)
private def box11987_7_gram41_run0 : Option (Grid 12) := box11987_7_gram41_run0Rows.map Grid.ofRows
private theorem box11987_7_gram41_run0_eq : (box11987_7_gram40_left.bind (run row11987Orientation.signs 23 0x429892b6b985b2859285958084708450825042509084807340718470713074ba54ba70a590a454a0a980b4808450)) = box11987_7_gram41_run0 := by decide +kernel

private theorem box11987_7_gram41_run : box11987_7_gram40_left.bind (run row11987Orientation.signs 23 0x429892b6b985b2859285958084708450825042509084807340718470713074ba54ba70a590a454a0a980b4808450) = box11987_7_gram41_run0 :=
  box11987_7_gram41_run0_eq

def box11987_7_gram41 : Tree 12 := .close 23 0x429892b6b985b2859285958084708450825042509084807340718470713074ba54ba70a590a454a0a980b4808450
private theorem box11987_7_gram41_checked : box11987_7_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram41_run (by decide +kernel)

private def box11987_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram40_right.bind (run row11987Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11987_7_gram42_run0 : Option (Grid 12) := box11987_7_gram42_run0Rows.map Grid.ofRows
private theorem box11987_7_gram42_run0_eq : (box11987_7_gram40_right.bind (run row11987Orientation.signs 1 0x7150)) = box11987_7_gram42_run0 := by decide +kernel

private theorem box11987_7_gram42_run : box11987_7_gram40_right.bind (run row11987Orientation.signs 1 0x7150) = box11987_7_gram42_run0 :=
  box11987_7_gram42_run0_eq

def box11987_7_gram42 : Tree 12 := .close 1 0x7150
private theorem box11987_7_gram42_checked : box11987_7_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram42_run (by decide +kernel)

def box11987_7_gram40 : Tree 12 := .split 31 0x90a44071a9807130a0b770a5b07590a4807350b8a0b770a5b075407182a042a0a980a25050b895a8a0b770a5b875a875b07590a4a0748073507287507130 0 5 (129643192576418) box11987_7_gram41 box11987_7_gram42
private theorem box11987_7_gram40_checked : box11987_7_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram40_run box11987_7_gram40_left_eq box11987_7_gram40_right_eq box11987_7_gram41_checked box11987_7_gram42_checked

def box11987_7_gram28 : Tree 12 := .split 6 0x407170a5b085a085b0756052 0 7 (74868623212418) box11987_7_gram29 box11987_7_gram40
theorem box11987_7_gram28_checked : box11987_7_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram28_run box11987_7_gram28_left_eq box11987_7_gram28_right_eq box11987_7_gram29_checked box11987_7_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
