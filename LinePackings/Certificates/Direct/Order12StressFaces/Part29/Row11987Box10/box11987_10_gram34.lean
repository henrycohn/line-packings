module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box10.Bounds

/-! # Gram checks for row 11987 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram0_right.bind (run row11987Orientation.signs 6 0xb075407170a5b085a0856052))).map Grid.toRows)
private def box11987_10_gram34_run0 : Option (Grid 12) := box11987_10_gram34_run0Rows.map Grid.ofRows
private theorem box11987_10_gram34_run0_eq : (box11987_10_gram0_right.bind (run row11987Orientation.signs 6 0xb075407170a5b085a0856052)) = box11987_10_gram34_run0 := by decide +kernel

private theorem box11987_10_gram34_run : box11987_10_gram0_right.bind (run row11987Orientation.signs 6 0xb075407170a5b085a0856052) = box11987_10_gram34_run0 :=
  box11987_10_gram34_run0_eq

private def box11987_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram34_run0 0 0 0 7 (72663780347011) false).map Grid.toRows)
private def box11987_10_gram34_left : Option (Grid 12) := box11987_10_gram34_leftRows.map Grid.ofRows
private theorem box11987_10_gram34_left_eq : splitChild? row11987Orientation.signs box11987_10_gram34_run0 0 0 0 7 (72663780347011) false = box11987_10_gram34_left := by decide +kernel

private def box11987_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram34_run0 0 0 0 7 (72663780347011) true).map Grid.toRows)
private def box11987_10_gram34_right : Option (Grid 12) := box11987_10_gram34_rightRows.map Grid.ofRows
private theorem box11987_10_gram34_right_eq : splitChild? row11987Orientation.signs box11987_10_gram34_run0 0 0 0 7 (72663780347011) true = box11987_10_gram34_right := by decide +kernel

private def box11987_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram34_left.bind (run row11987Orientation.signs 4 0x4210548084702170))).map Grid.toRows)
private def box11987_10_gram35_run0 : Option (Grid 12) := box11987_10_gram35_run0Rows.map Grid.ofRows
private theorem box11987_10_gram35_run0_eq : (box11987_10_gram34_left.bind (run row11987Orientation.signs 4 0x4210548084702170)) = box11987_10_gram35_run0 := by decide +kernel

private theorem box11987_10_gram35_run : box11987_10_gram34_left.bind (run row11987Orientation.signs 4 0x4210548084702170) = box11987_10_gram35_run0 :=
  box11987_10_gram35_run0_eq

private def box11987_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram35_run0 0 0 0 5 (147245376584856) false).map Grid.toRows)
private def box11987_10_gram35_left : Option (Grid 12) := box11987_10_gram35_leftRows.map Grid.ofRows
private theorem box11987_10_gram35_left_eq : splitChild? row11987Orientation.signs box11987_10_gram35_run0 0 0 0 5 (147245376584856) false = box11987_10_gram35_left := by decide +kernel

private def box11987_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram35_run0 0 0 0 5 (147245376584856) true).map Grid.toRows)
private def box11987_10_gram35_right : Option (Grid 12) := box11987_10_gram35_rightRows.map Grid.ofRows
private theorem box11987_10_gram35_right_eq : splitChild? row11987Orientation.signs box11987_10_gram35_run0 0 0 0 5 (147245376584856) true = box11987_10_gram35_right := by decide +kernel

private theorem box11987_10_gram36_run : box11987_10_gram35_left.bind (run row11987Orientation.signs 0 0x0) = box11987_10_gram35_left :=
  run_from_zero row11987Orientation.signs 0 box11987_10_gram35_left

private def box11987_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram35_left 0 0 0 7 (50630980373676) false).map Grid.toRows)
private def box11987_10_gram36_left : Option (Grid 12) := box11987_10_gram36_leftRows.map Grid.ofRows
private theorem box11987_10_gram36_left_eq : splitChild? row11987Orientation.signs box11987_10_gram35_left 0 0 0 7 (50630980373676) false = box11987_10_gram36_left := by decide +kernel

private def box11987_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram35_left 0 0 0 7 (50630980373676) true).map Grid.toRows)
private def box11987_10_gram36_right : Option (Grid 12) := box11987_10_gram36_rightRows.map Grid.ofRows
private theorem box11987_10_gram36_right_eq : splitChild? row11987Orientation.signs box11987_10_gram35_left 0 0 0 7 (50630980373676) true = box11987_10_gram36_right := by decide +kernel

private def box11987_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram36_left.bind (run row11987Orientation.signs 7 0x514054ba53a8a8754071b4708730))).map Grid.toRows)
private def box11987_10_gram37_run0 : Option (Grid 12) := box11987_10_gram37_run0Rows.map Grid.ofRows
private theorem box11987_10_gram37_run0_eq : (box11987_10_gram36_left.bind (run row11987Orientation.signs 7 0x514054ba53a8a8754071b4708730)) = box11987_10_gram37_run0 := by decide +kernel

private theorem box11987_10_gram37_run : box11987_10_gram36_left.bind (run row11987Orientation.signs 7 0x514054ba53a8a8754071b4708730) = box11987_10_gram37_run0 :=
  box11987_10_gram37_run0_eq

private def box11987_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram37_run0 0 0 0 5 (130384414454039) false).map Grid.toRows)
private def box11987_10_gram37_left : Option (Grid 12) := box11987_10_gram37_leftRows.map Grid.ofRows
private theorem box11987_10_gram37_left_eq : splitChild? row11987Orientation.signs box11987_10_gram37_run0 0 0 0 5 (130384414454039) false = box11987_10_gram37_left := by decide +kernel

private def box11987_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram37_run0 0 0 0 5 (130384414454039) true).map Grid.toRows)
private def box11987_10_gram37_right : Option (Grid 12) := box11987_10_gram37_rightRows.map Grid.ofRows
private theorem box11987_10_gram37_right_eq : splitChild? row11987Orientation.signs box11987_10_gram37_run0 0 0 0 5 (130384414454039) true = box11987_10_gram37_right := by decide +kernel

private def box11987_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram37_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450))).map Grid.toRows)
private def box11987_10_gram38_run0 : Option (Grid 12) := box11987_10_gram38_run0Rows.map Grid.ofRows
private theorem box11987_10_gram38_run0_eq : (box11987_10_gram37_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450)) = box11987_10_gram38_run0 := by decide +kernel

private theorem box11987_10_gram38_run : box11987_10_gram37_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450) = box11987_10_gram38_run0 :=
  box11987_10_gram38_run0_eq

def box11987_10_gram38 : Tree 12 := .close 7 0x4310437540755374547043707450
private theorem box11987_10_gram38_checked : box11987_10_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram38_run (by decide +kernel)

private def box11987_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram37_right.bind (run row11987Orientation.signs 32 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b480548084706470217084508730b13051b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b064704270817021708730b13054ba51b853a8b27681b580b5b875a875b37551746074b154b0547183518376b0548084708170b450825053408730b130813053a880b5b085a8755174b05460525480b47084708750))).map Grid.toRows)
private def box11987_10_gram39_run0 : Option (Grid 12) := box11987_10_gram39_run0Rows.map Grid.ofRows
private theorem box11987_10_gram39_run0_eq : (box11987_10_gram37_right.bind (run row11987Orientation.signs 32 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b480548084706470217084508730b13051b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b064704270817021708730b13054ba51b853a8b27681b580b5b875a875b37551746074b154b0547183518376b0548084708170b450825053408730b130813053a880b5b085a8755174b05460525480b47084708750)) = box11987_10_gram39_run0 := by decide +kernel

private def box11987_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram39_run0.bind (run row11987Orientation.signs 32 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b480548084706470217084508730b13051b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b064704270817021708730b13054ba51b853a8b276))).map Grid.toRows)
private def box11987_10_gram39_run32 : Option (Grid 12) := box11987_10_gram39_run32Rows.map Grid.ofRows
private theorem box11987_10_gram39_run32_eq : (box11987_10_gram39_run0.bind (run row11987Orientation.signs 32 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b480548084706470217084508730b13051b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b064704270817021708730b13054ba51b853a8b276)) = box11987_10_gram39_run32 := by decide +kernel

private def box11987_10_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram39_run32.bind (run row11987Orientation.signs 19 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b48054808470))).map Grid.toRows)
private def box11987_10_gram39_run64 : Option (Grid 12) := box11987_10_gram39_run64Rows.map Grid.ofRows
private theorem box11987_10_gram39_run64_eq : (box11987_10_gram39_run32.bind (run row11987Orientation.signs 19 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b48054808470)) = box11987_10_gram39_run64 := by decide +kernel

private theorem box11987_10_gram39_run : box11987_10_gram37_right.bind (run row11987Orientation.signs 83 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b480548084706470217084508730b13051b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b064704270817021708730b13054ba51b853a8b27681b580b5b875a875b37551746074b154b0547183518376b0548084708170b450825053408730b130813053a880b5b085a8755174b05460525480b47084708750) = box11987_10_gram39_run64 :=
  run_from_eq row11987Orientation.signs 32 51 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b480548084706470217084508730b13051b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b064704270817021708730b13054ba51b853a8b27681b580b5b875a875b37551746074b154b0547183518376b0548084708170b450825053408730b130813053a880b5b085a8755174b05460525480b47084708750 box11987_10_gram39_run0_eq (run_from_eq row11987Orientation.signs 32 19 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b480548084706470217084508730b13051b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b064704270817021708730b13054ba51b853a8b276 box11987_10_gram39_run32_eq (box11987_10_gram39_run64_eq))

def box11987_10_gram39 : Tree 12 := .close 83 0x6540652054ba60b86498b08680b5b87586946074b05460b24071b25186b076b0b480548084706470217084508730b13051b8b27681b580b57285b875b375517460748254b154b054718360b24071b25176b064704270817021708730b13054ba51b853a8b27681b580b5b875a875b37551746074b154b0547183518376b0548084708170b450825053408730b130813053a880b5b085a8755174b05460525480b47084708750
private theorem box11987_10_gram39_checked : box11987_10_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram39_run (by decide +kernel)

def box11987_10_gram37 : Tree 12 := .split 7 0x514054ba53a8a8754071b4708730 0 5 (130384414454039) box11987_10_gram38 box11987_10_gram39
private theorem box11987_10_gram37_checked : box11987_10_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram37_run box11987_10_gram37_left_eq box11987_10_gram37_right_eq box11987_10_gram38_checked box11987_10_gram39_checked

private def box11987_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram36_right.bind (run row11987Orientation.signs 5 0xa0746072407171307620))).map Grid.toRows)
private def box11987_10_gram40_run0 : Option (Grid 12) := box11987_10_gram40_run0Rows.map Grid.ofRows
private theorem box11987_10_gram40_run0_eq : (box11987_10_gram36_right.bind (run row11987Orientation.signs 5 0xa0746072407171307620)) = box11987_10_gram40_run0 := by decide +kernel

private theorem box11987_10_gram40_run : box11987_10_gram36_right.bind (run row11987Orientation.signs 5 0xa0746072407171307620) = box11987_10_gram40_run0 :=
  box11987_10_gram40_run0_eq

private def box11987_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram40_run0 0 0 0 5 (130384414454039) false).map Grid.toRows)
private def box11987_10_gram40_left : Option (Grid 12) := box11987_10_gram40_leftRows.map Grid.ofRows
private theorem box11987_10_gram40_left_eq : splitChild? row11987Orientation.signs box11987_10_gram40_run0 0 0 0 5 (130384414454039) false = box11987_10_gram40_left := by decide +kernel

private def box11987_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram40_run0 0 0 0 5 (130384414454039) true).map Grid.toRows)
private def box11987_10_gram40_right : Option (Grid 12) := box11987_10_gram40_rightRows.map Grid.ofRows
private theorem box11987_10_gram40_right_eq : splitChild? row11987Orientation.signs box11987_10_gram40_run0 0 0 0 5 (130384414454039) true = box11987_10_gram40_right := by decide +kernel

private def box11987_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram40_left.bind (run row11987Orientation.signs 30 0x90a4a98376b2a3b7a875b375b25053a8a0b7b27687b5a875b850845087b580b5b054b850b450534054bab054b45054bab45054bab0548753b4505340))).map Grid.toRows)
private def box11987_10_gram41_run0 : Option (Grid 12) := box11987_10_gram41_run0Rows.map Grid.ofRows
private theorem box11987_10_gram41_run0_eq : (box11987_10_gram40_left.bind (run row11987Orientation.signs 30 0x90a4a98376b2a3b7a875b375b25053a8a0b7b27687b5a875b850845087b580b5b054b850b450534054bab054b45054bab45054bab0548753b4505340)) = box11987_10_gram41_run0 := by decide +kernel

private theorem box11987_10_gram41_run : box11987_10_gram40_left.bind (run row11987Orientation.signs 30 0x90a4a98376b2a3b7a875b375b25053a8a0b7b27687b5a875b850845087b580b5b054b850b450534054bab054b45054bab45054bab0548753b4505340) = box11987_10_gram41_run0 :=
  box11987_10_gram41_run0_eq

private def box11987_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram41_run0 0 0 0 7 (61647380360343) false).map Grid.toRows)
private def box11987_10_gram41_left : Option (Grid 12) := box11987_10_gram41_leftRows.map Grid.ofRows
private theorem box11987_10_gram41_left_eq : splitChild? row11987Orientation.signs box11987_10_gram41_run0 0 0 0 7 (61647380360343) false = box11987_10_gram41_left := by decide +kernel

private def box11987_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram41_run0 0 0 0 7 (61647380360343) true).map Grid.toRows)
private def box11987_10_gram41_right : Option (Grid 12) := box11987_10_gram41_rightRows.map Grid.ofRows
private theorem box11987_10_gram41_right_eq : splitChild? row11987Orientation.signs box11987_10_gram41_run0 0 0 0 7 (61647380360343) true = box11987_10_gram41_right := by decide +kernel

private def box11987_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram41_left.bind (run row11987Orientation.signs 32 0x706464b260b2647276426432b25176b063b042703270b17051702170b4507250431051b863b742b6b276b475b0754075b1a4a17451745074b054a1835183407164705470b370817074507130))).map Grid.toRows)
private def box11987_10_gram42_run0 : Option (Grid 12) := box11987_10_gram42_run0Rows.map Grid.ofRows
private theorem box11987_10_gram42_run0_eq : (box11987_10_gram41_left.bind (run row11987Orientation.signs 32 0x706464b260b2647276426432b25176b063b042703270b17051702170b4507250431051b863b742b6b276b475b0754075b1a4a17451745074b054a1835183407164705470b370817074507130)) = box11987_10_gram42_run0 := by decide +kernel

private def box11987_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram42_run0.bind (run row11987Orientation.signs 6 0x706464b260b2647276426432))).map Grid.toRows)
private def box11987_10_gram42_run32 : Option (Grid 12) := box11987_10_gram42_run32Rows.map Grid.ofRows
private theorem box11987_10_gram42_run32_eq : (box11987_10_gram42_run0.bind (run row11987Orientation.signs 6 0x706464b260b2647276426432)) = box11987_10_gram42_run32 := by decide +kernel

private theorem box11987_10_gram42_run : box11987_10_gram41_left.bind (run row11987Orientation.signs 38 0x706464b260b2647276426432b25176b063b042703270b17051702170b4507250431051b863b742b6b276b475b0754075b1a4a17451745074b054a1835183407164705470b370817074507130) = box11987_10_gram42_run32 :=
  run_from_eq row11987Orientation.signs 32 6 0x706464b260b2647276426432b25176b063b042703270b17051702170b4507250431051b863b742b6b276b475b0754075b1a4a17451745074b054a1835183407164705470b370817074507130 box11987_10_gram42_run0_eq (box11987_10_gram42_run32_eq)

def box11987_10_gram42 : Tree 12 := .close 38 0x706464b260b2647276426432b25176b063b042703270b17051702170b4507250431051b863b742b6b276b475b0754075b1a4a17451745074b054a1835183407164705470b370817074507130
private theorem box11987_10_gram42_checked : box11987_10_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram42_run (by decide +kernel)

private def box11987_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram41_right.bind (run row11987Orientation.signs 21 0x429892b6b985b2859285825495808470b8508450825095a89084b0548073427140718470217087507130))).map Grid.toRows)
private def box11987_10_gram43_run0 : Option (Grid 12) := box11987_10_gram43_run0Rows.map Grid.ofRows
private theorem box11987_10_gram43_run0_eq : (box11987_10_gram41_right.bind (run row11987Orientation.signs 21 0x429892b6b985b2859285825495808470b8508450825095a89084b0548073427140718470217087507130)) = box11987_10_gram43_run0 := by decide +kernel

private theorem box11987_10_gram43_run : box11987_10_gram41_right.bind (run row11987Orientation.signs 21 0x429892b6b985b2859285825495808470b8508450825095a89084b0548073427140718470217087507130) = box11987_10_gram43_run0 :=
  box11987_10_gram43_run0_eq

def box11987_10_gram43 : Tree 12 := .close 21 0x429892b6b985b2859285825495808470b8508450825095a89084b0548073427140718470217087507130
private theorem box11987_10_gram43_checked : box11987_10_gram43.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram43_run (by decide +kernel)

def box11987_10_gram41 : Tree 12 := .split 30 0x90a4a98376b2a3b7a875b375b25053a8a0b7b27687b5a875b850845087b580b5b054b850b450534054bab054b45054bab45054bab0548753b4505340 0 7 (61647380360343) box11987_10_gram42 box11987_10_gram43
private theorem box11987_10_gram41_checked : box11987_10_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram41_run box11987_10_gram41_left_eq box11987_10_gram41_right_eq box11987_10_gram42_checked box11987_10_gram43_checked

private def box11987_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram40_right.bind (run row11987Orientation.signs 29 0x6540652054ba6498609890b6b9a49084607460b2407186b076b074a0b48084708450b2507130b27680b570a5b085a085b875b07590a460528750))).map Grid.toRows)
private def box11987_10_gram44_run0 : Option (Grid 12) := box11987_10_gram44_run0Rows.map Grid.ofRows
private theorem box11987_10_gram44_run0_eq : (box11987_10_gram40_right.bind (run row11987Orientation.signs 29 0x6540652054ba6498609890b6b9a49084607460b2407186b076b074a0b48084708450b2507130b27680b570a5b085a085b875b07590a460528750)) = box11987_10_gram44_run0 := by decide +kernel

private theorem box11987_10_gram44_run : box11987_10_gram40_right.bind (run row11987Orientation.signs 29 0x6540652054ba6498609890b6b9a49084607460b2407186b076b074a0b48084708450b2507130b27680b570a5b085a085b875b07590a460528750) = box11987_10_gram44_run0 :=
  box11987_10_gram44_run0_eq

def box11987_10_gram44 : Tree 12 := .close 29 0x6540652054ba6498609890b6b9a49084607460b2407186b076b074a0b48084708450b2507130b27680b570a5b085a085b875b07590a460528750
private theorem box11987_10_gram44_checked : box11987_10_gram44.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram44_run (by decide +kernel)

def box11987_10_gram40 : Tree 12 := .split 5 0xa0746072407171307620 0 5 (130384414454039) box11987_10_gram41 box11987_10_gram44
private theorem box11987_10_gram40_checked : box11987_10_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram40_run box11987_10_gram40_left_eq box11987_10_gram40_right_eq box11987_10_gram41_checked box11987_10_gram44_checked

def box11987_10_gram36 : Tree 12 := .split 0 0x0 0 7 (50630980373676) box11987_10_gram37 box11987_10_gram40
private theorem box11987_10_gram36_checked : box11987_10_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram36_run box11987_10_gram36_left_eq box11987_10_gram36_right_eq box11987_10_gram37_checked box11987_10_gram40_checked

private def box11987_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram35_right.bind (run row11987Orientation.signs 3 0x513053878750))).map Grid.toRows)
private def box11987_10_gram45_run0 : Option (Grid 12) := box11987_10_gram45_run0Rows.map Grid.ofRows
private theorem box11987_10_gram45_run0_eq : (box11987_10_gram35_right.bind (run row11987Orientation.signs 3 0x513053878750)) = box11987_10_gram45_run0 := by decide +kernel

private theorem box11987_10_gram45_run : box11987_10_gram35_right.bind (run row11987Orientation.signs 3 0x513053878750) = box11987_10_gram45_run0 :=
  box11987_10_gram45_run0_eq

def box11987_10_gram45 : Tree 12 := .close 3 0x513053878750
private theorem box11987_10_gram45_checked : box11987_10_gram45.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram45_run (by decide +kernel)

def box11987_10_gram35 : Tree 12 := .split 4 0x4210548084702170 0 5 (147245376584856) box11987_10_gram36 box11987_10_gram45
private theorem box11987_10_gram35_checked : box11987_10_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram35_run box11987_10_gram35_left_eq box11987_10_gram35_right_eq box11987_10_gram36_checked box11987_10_gram45_checked

private def box11987_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram34_right.bind (run row11987Orientation.signs 32 0x90a4a980847082a38073407176b03270a2507130a0b770a5b07590a44071a980713050b8a0b770a5b07590a48073407150b895a853a8a0b7b875a875b07587507130))).map Grid.toRows)
private def box11987_10_gram46_run0 : Option (Grid 12) := box11987_10_gram46_run0Rows.map Grid.ofRows
private theorem box11987_10_gram46_run0_eq : (box11987_10_gram34_right.bind (run row11987Orientation.signs 32 0x90a4a980847082a38073407176b03270a2507130a0b770a5b07590a44071a980713050b8a0b770a5b07590a48073407150b895a853a8a0b7b875a875b07587507130)) = box11987_10_gram46_run0 := by decide +kernel

private def box11987_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram46_run0.bind (run row11987Orientation.signs 1 0x90a4))).map Grid.toRows)
private def box11987_10_gram46_run32 : Option (Grid 12) := box11987_10_gram46_run32Rows.map Grid.ofRows
private theorem box11987_10_gram46_run32_eq : (box11987_10_gram46_run0.bind (run row11987Orientation.signs 1 0x90a4)) = box11987_10_gram46_run32 := by decide +kernel

private theorem box11987_10_gram46_run : box11987_10_gram34_right.bind (run row11987Orientation.signs 33 0x90a4a980847082a38073407176b03270a2507130a0b770a5b07590a44071a980713050b8a0b770a5b07590a48073407150b895a853a8a0b7b875a875b07587507130) = box11987_10_gram46_run32 :=
  run_from_eq row11987Orientation.signs 32 1 0x90a4a980847082a38073407176b03270a2507130a0b770a5b07590a44071a980713050b8a0b770a5b07590a48073407150b895a853a8a0b7b875a875b07587507130 box11987_10_gram46_run0_eq (box11987_10_gram46_run32_eq)

private def box11987_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram46_run32 0 0 0 5 (128553052217617) false).map Grid.toRows)
private def box11987_10_gram46_left : Option (Grid 12) := box11987_10_gram46_leftRows.map Grid.ofRows
private theorem box11987_10_gram46_left_eq : splitChild? row11987Orientation.signs box11987_10_gram46_run32 0 0 0 5 (128553052217617) false = box11987_10_gram46_left := by decide +kernel

private def box11987_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram46_run32 0 0 0 5 (128553052217617) true).map Grid.toRows)
private def box11987_10_gram46_right : Option (Grid 12) := box11987_10_gram46_rightRows.map Grid.ofRows
private theorem box11987_10_gram46_right_eq : splitChild? row11987Orientation.signs box11987_10_gram46_run32 0 0 0 5 (128553052217617) true = box11987_10_gram46_right := by decide +kernel

private def box11987_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram46_left.bind (run row11987Orientation.signs 24 0xa940a92092b690b6b9859084807360b2607240719580a250713084ba74bab27670a5b285b075a0759084b48084508250))).map Grid.toRows)
private def box11987_10_gram47_run0 : Option (Grid 12) := box11987_10_gram47_run0Rows.map Grid.ofRows
private theorem box11987_10_gram47_run0_eq : (box11987_10_gram46_left.bind (run row11987Orientation.signs 24 0xa940a92092b690b6b9859084807360b2607240719580a250713084ba74bab27670a5b285b075a0759084b48084508250)) = box11987_10_gram47_run0 := by decide +kernel

private theorem box11987_10_gram47_run : box11987_10_gram46_left.bind (run row11987Orientation.signs 24 0xa940a92092b690b6b9859084807360b2607240719580a250713084ba74bab27670a5b285b075a0759084b48084508250) = box11987_10_gram47_run0 :=
  box11987_10_gram47_run0_eq

def box11987_10_gram47 : Tree 12 := .close 24 0xa940a92092b690b6b9859084807360b2607240719580a250713084ba74bab27670a5b285b075a0759084b48084508250
private theorem box11987_10_gram47_checked : box11987_10_gram47.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram47_run (by decide +kernel)

private def box11987_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram46_right.bind (run row11987Orientation.signs 1 0x7350))).map Grid.toRows)
private def box11987_10_gram48_run0 : Option (Grid 12) := box11987_10_gram48_run0Rows.map Grid.ofRows
private theorem box11987_10_gram48_run0_eq : (box11987_10_gram46_right.bind (run row11987Orientation.signs 1 0x7350)) = box11987_10_gram48_run0 := by decide +kernel

private theorem box11987_10_gram48_run : box11987_10_gram46_right.bind (run row11987Orientation.signs 1 0x7350) = box11987_10_gram48_run0 :=
  box11987_10_gram48_run0_eq

def box11987_10_gram48 : Tree 12 := .close 1 0x7350
private theorem box11987_10_gram48_checked : box11987_10_gram48.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram48_run (by decide +kernel)

def box11987_10_gram46 : Tree 12 := .split 33 0x90a4a980847082a38073407176b03270a2507130a0b770a5b07590a44071a980713050b8a0b770a5b07590a48073407150b895a853a8a0b7b875a875b07587507130 0 5 (128553052217617) box11987_10_gram47 box11987_10_gram48
private theorem box11987_10_gram46_checked : box11987_10_gram46.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram46_run box11987_10_gram46_left_eq box11987_10_gram46_right_eq box11987_10_gram47_checked box11987_10_gram48_checked

def box11987_10_gram34 : Tree 12 := .split 6 0xb075407170a5b085a0856052 0 7 (72663780347011) box11987_10_gram35 box11987_10_gram46
theorem box11987_10_gram34_checked : box11987_10_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram34_run box11987_10_gram34_left_eq box11987_10_gram34_right_eq box11987_10_gram35_checked box11987_10_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
