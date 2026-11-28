module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram684_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_10_gram685_run0 : Option (Grid 12) := box27686_10_gram685_run0Rows.map Grid.ofRows
private theorem box27686_10_gram685_run0_eq : (box27686_10_gram684_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_10_gram685_run0 := by decide +kernel

private theorem box27686_10_gram685_run : box27686_10_gram684_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_10_gram685_run0 :=
  box27686_10_gram685_run0_eq

private def box27686_10_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram685_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram685_left : Option (Grid 12) := box27686_10_gram685_leftRows.map Grid.ofRows
private theorem box27686_10_gram685_left_eq : splitChild? row27686Orientation.signs box27686_10_gram685_run0 0 0 3 7 (97624688250760) false = box27686_10_gram685_left := by decide +kernel

private def box27686_10_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram685_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram685_right : Option (Grid 12) := box27686_10_gram685_rightRows.map Grid.ofRows
private theorem box27686_10_gram685_right_eq : splitChild? row27686Orientation.signs box27686_10_gram685_run0 0 0 3 7 (97624688250760) true = box27686_10_gram685_right := by decide +kernel

private theorem box27686_10_gram686_run : box27686_10_gram685_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram685_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram685_left

private def box27686_10_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram685_left 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram686_left : Option (Grid 12) := box27686_10_gram686_leftRows.map Grid.ofRows
private theorem box27686_10_gram686_left_eq : splitChild? row27686Orientation.signs box27686_10_gram685_left 0 0 1 7 (-30660818386996) false = box27686_10_gram686_left := by decide +kernel

private def box27686_10_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram685_left 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram686_right : Option (Grid 12) := box27686_10_gram686_rightRows.map Grid.ofRows
private theorem box27686_10_gram686_right_eq : splitChild? row27686Orientation.signs box27686_10_gram685_left 0 0 1 7 (-30660818386996) true = box27686_10_gram686_right := by decide +kernel

private def box27686_10_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram686_left.bind (run row27686Orientation.signs 32 0x918481939183817387a1847184909840719491748193978391838173807387a14081847187319031917481939783918391738173807387a1984091748493819397839843914387a184a1437184a08490983043a784a58173a073807387a1a4715471a3717031))).map Grid.toRows)
private def box27686_10_gram687_run0 : Option (Grid 12) := box27686_10_gram687_run0Rows.map Grid.ofRows
private theorem box27686_10_gram687_run0_eq : (box27686_10_gram686_left.bind (run row27686Orientation.signs 32 0x918481939183817387a1847184909840719491748193978391838173807387a14081847187319031917481939783918391738173807387a1984091748493819397839843914387a184a1437184a08490983043a784a58173a073807387a1a4715471a3717031)) = box27686_10_gram687_run0 := by decide +kernel

private def box27686_10_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram687_run0.bind (run row27686Orientation.signs 19 0x918481939183817387a1847184909840719491748193978391838173807387a1408184718731))).map Grid.toRows)
private def box27686_10_gram687_run32 : Option (Grid 12) := box27686_10_gram687_run32Rows.map Grid.ofRows
private theorem box27686_10_gram687_run32_eq : (box27686_10_gram687_run0.bind (run row27686Orientation.signs 19 0x918481939183817387a1847184909840719491748193978391838173807387a1408184718731)) = box27686_10_gram687_run32 := by decide +kernel

private theorem box27686_10_gram687_run : box27686_10_gram686_left.bind (run row27686Orientation.signs 51 0x918481939183817387a1847184909840719491748193978391838173807387a14081847187319031917481939783918391738173807387a1984091748493819397839843914387a184a1437184a08490983043a784a58173a073807387a1a4715471a3717031) = box27686_10_gram687_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x918481939183817387a1847184909840719491748193978391838173807387a14081847187319031917481939783918391738173807387a1984091748493819397839843914387a184a1437184a08490983043a784a58173a073807387a1a4715471a3717031 box27686_10_gram687_run0_eq (box27686_10_gram687_run32_eq)

def box27686_10_gram687 : Tree 12 := .close 51 0x918481939183817387a1847184909840719491748193978391838173807387a14081847187319031917481939783918391738173807387a1984091748493819397839843914387a184a1437184a08490983043a784a58173a073807387a1a4715471a3717031
private theorem box27686_10_gram687_checked : box27686_10_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram686_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram687_run (by decide +kernel)

private def box27686_10_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram686_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_10_gram688_run0 : Option (Grid 12) := box27686_10_gram688_run0Rows.map Grid.ofRows
private theorem box27686_10_gram688_run0_eq : (box27686_10_gram686_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram688_run0 := by decide +kernel

private theorem box27686_10_gram688_run : box27686_10_gram686_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram688_run0 :=
  box27686_10_gram688_run0_eq

private def box27686_10_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram688_run0 0 0 1 10 (77369874984234) false).map Grid.toRows)
private def box27686_10_gram688_left : Option (Grid 12) := box27686_10_gram688_leftRows.map Grid.ofRows
private theorem box27686_10_gram688_left_eq : splitChild? row27686Orientation.signs box27686_10_gram688_run0 0 0 1 10 (77369874984234) false = box27686_10_gram688_left := by decide +kernel

private def box27686_10_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram688_run0 0 0 1 10 (77369874984234) true).map Grid.toRows)
private def box27686_10_gram688_right : Option (Grid 12) := box27686_10_gram688_rightRows.map Grid.ofRows
private theorem box27686_10_gram688_right_eq : splitChild? row27686Orientation.signs box27686_10_gram688_run0 0 0 1 10 (77369874984234) true = box27686_10_gram688_right := by decide +kernel

private def box27686_10_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram688_left.bind (run row27686Orientation.signs 4 0x76536320607275a1))).map Grid.toRows)
private def box27686_10_gram689_run0 : Option (Grid 12) := box27686_10_gram689_run0Rows.map Grid.ofRows
private theorem box27686_10_gram689_run0_eq : (box27686_10_gram688_left.bind (run row27686Orientation.signs 4 0x76536320607275a1)) = box27686_10_gram689_run0 := by decide +kernel

private theorem box27686_10_gram689_run : box27686_10_gram688_left.bind (run row27686Orientation.signs 4 0x76536320607275a1) = box27686_10_gram689_run0 :=
  box27686_10_gram689_run0_eq

private def box27686_10_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram689_run0 0 0 3 7 (91613849785433) false).map Grid.toRows)
private def box27686_10_gram689_left : Option (Grid 12) := box27686_10_gram689_leftRows.map Grid.ofRows
private theorem box27686_10_gram689_left_eq : splitChild? row27686Orientation.signs box27686_10_gram689_run0 0 0 3 7 (91613849785433) false = box27686_10_gram689_left := by decide +kernel

private def box27686_10_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram689_run0 0 0 3 7 (91613849785433) true).map Grid.toRows)
private def box27686_10_gram689_right : Option (Grid 12) := box27686_10_gram689_rightRows.map Grid.ofRows
private theorem box27686_10_gram689_right_eq : splitChild? row27686Orientation.signs box27686_10_gram689_run0 0 0 3 7 (91613849785433) true = box27686_10_gram689_right := by decide +kernel

private def box27686_10_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram689_left.bind (run row27686Orientation.signs 32 0x2186817686756175826586738273763287a1857163a886a561a5a685857381732173a6537653635287a185a18571327063205273817387a1a371537170313270))).map Grid.toRows)
private def box27686_10_gram690_run0 : Option (Grid 12) := box27686_10_gram690_run0Rows.map Grid.ofRows
private theorem box27686_10_gram690_run0_eq : (box27686_10_gram689_left.bind (run row27686Orientation.signs 32 0x2186817686756175826586738273763287a1857163a886a561a5a685857381732173a6537653635287a185a18571327063205273817387a1a371537170313270)) = box27686_10_gram690_run0 := by decide +kernel

private theorem box27686_10_gram690_run : box27686_10_gram689_left.bind (run row27686Orientation.signs 32 0x2186817686756175826586738273763287a1857163a886a561a5a685857381732173a6537653635287a185a18571327063205273817387a1a371537170313270) = box27686_10_gram690_run0 :=
  box27686_10_gram690_run0_eq

def box27686_10_gram690 : Tree 12 := .close 32 0x2186817686756175826586738273763287a1857163a886a561a5a685857381732173a6537653635287a185a18571327063205273817387a1a371537170313270
private theorem box27686_10_gram690_checked : box27686_10_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram690_run (by decide +kernel)

private def box27686_10_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram689_right.bind (run row27686Orientation.signs 32 0x76838673875385626352763286716371762163a85286a6858675617582658573827387a186718571762161a581732173a6537653635287a13270632052738173607287a1a371537170313270))).map Grid.toRows)
private def box27686_10_gram691_run0 : Option (Grid 12) := box27686_10_gram691_run0Rows.map Grid.ofRows
private theorem box27686_10_gram691_run0_eq : (box27686_10_gram689_right.bind (run row27686Orientation.signs 32 0x76838673875385626352763286716371762163a85286a6858675617582658573827387a186718571762161a581732173a6537653635287a13270632052738173607287a1a371537170313270)) = box27686_10_gram691_run0 := by decide +kernel

private def box27686_10_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram691_run0.bind (run row27686Orientation.signs 6 0x768386738753856263527632))).map Grid.toRows)
private def box27686_10_gram691_run32 : Option (Grid 12) := box27686_10_gram691_run32Rows.map Grid.ofRows
private theorem box27686_10_gram691_run32_eq : (box27686_10_gram691_run0.bind (run row27686Orientation.signs 6 0x768386738753856263527632)) = box27686_10_gram691_run32 := by decide +kernel

private theorem box27686_10_gram691_run : box27686_10_gram689_right.bind (run row27686Orientation.signs 38 0x76838673875385626352763286716371762163a85286a6858675617582658573827387a186718571762161a581732173a6537653635287a13270632052738173607287a1a371537170313270) = box27686_10_gram691_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x76838673875385626352763286716371762163a85286a6858675617582658573827387a186718571762161a581732173a6537653635287a13270632052738173607287a1a371537170313270 box27686_10_gram691_run0_eq (box27686_10_gram691_run32_eq)

def box27686_10_gram691 : Tree 12 := .close 38 0x76838673875385626352763286716371762163a85286a6858675617582658573827387a186718571762161a581732173a6537653635287a13270632052738173607287a1a371537170313270
private theorem box27686_10_gram691_checked : box27686_10_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram691_run (by decide +kernel)

def box27686_10_gram689 : Tree 12 := .split 4 0x76536320607275a1 3 7 (91613849785433) box27686_10_gram690 box27686_10_gram691
private theorem box27686_10_gram689_checked : box27686_10_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram689_run box27686_10_gram689_left_eq box27686_10_gram689_right_eq box27686_10_gram690_checked box27686_10_gram691_checked

private def box27686_10_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram688_right.bind (run row27686Orientation.signs 8 0x765387a163208173607287a1537175a1))).map Grid.toRows)
private def box27686_10_gram692_run0 : Option (Grid 12) := box27686_10_gram692_run0Rows.map Grid.ofRows
private theorem box27686_10_gram692_run0_eq : (box27686_10_gram688_right.bind (run row27686Orientation.signs 8 0x765387a163208173607287a1537175a1)) = box27686_10_gram692_run0 := by decide +kernel

private theorem box27686_10_gram692_run : box27686_10_gram688_right.bind (run row27686Orientation.signs 8 0x765387a163208173607287a1537175a1) = box27686_10_gram692_run0 :=
  box27686_10_gram692_run0_eq

private def box27686_10_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram692_run0 0 0 3 7 (91613849785433) false).map Grid.toRows)
private def box27686_10_gram692_left : Option (Grid 12) := box27686_10_gram692_leftRows.map Grid.ofRows
private theorem box27686_10_gram692_left_eq : splitChild? row27686Orientation.signs box27686_10_gram692_run0 0 0 3 7 (91613849785433) false = box27686_10_gram692_left := by decide +kernel

private def box27686_10_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram692_run0 0 0 3 7 (91613849785433) true).map Grid.toRows)
private def box27686_10_gram692_right : Option (Grid 12) := box27686_10_gram692_rightRows.map Grid.ofRows
private theorem box27686_10_gram692_right_eq : splitChild? row27686Orientation.signs box27686_10_gram692_run0 0 0 3 7 (91613849785433) true = box27686_10_gram692_right := by decide +kernel

private def box27686_10_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram692_left.bind (run row27686Orientation.signs 24 0x5286867582658273763287a163a886a5a685857352738173a6537653635287a13270632052738173a371537170313270))).map Grid.toRows)
private def box27686_10_gram693_run0 : Option (Grid 12) := box27686_10_gram693_run0Rows.map Grid.ofRows
private theorem box27686_10_gram693_run0_eq : (box27686_10_gram692_left.bind (run row27686Orientation.signs 24 0x5286867582658273763287a163a886a5a685857352738173a6537653635287a13270632052738173a371537170313270)) = box27686_10_gram693_run0 := by decide +kernel

private theorem box27686_10_gram693_run : box27686_10_gram692_left.bind (run row27686Orientation.signs 24 0x5286867582658273763287a163a886a5a685857352738173a6537653635287a13270632052738173a371537170313270) = box27686_10_gram693_run0 :=
  box27686_10_gram693_run0_eq

def box27686_10_gram693 : Tree 12 := .close 24 0x5286867582658273763287a163a886a5a685857352738173a6537653635287a13270632052738173a371537170313270
private theorem box27686_10_gram693_checked : box27686_10_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram693_run (by decide +kernel)

private def box27686_10_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram692_right.bind (run row27686Orientation.signs 32 0x106363726172607270627632768160816371762163a8a6858675617585738173807387a1a671762186a561a581732173a6537653635287a1327063208573527381736072a371537170313270))).map Grid.toRows)
private def box27686_10_gram694_run0 : Option (Grid 12) := box27686_10_gram694_run0Rows.map Grid.ofRows
private theorem box27686_10_gram694_run0_eq : (box27686_10_gram692_right.bind (run row27686Orientation.signs 32 0x106363726172607270627632768160816371762163a8a6858675617585738173807387a1a671762186a561a581732173a6537653635287a1327063208573527381736072a371537170313270)) = box27686_10_gram694_run0 := by decide +kernel

private def box27686_10_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram694_run0.bind (run row27686Orientation.signs 6 0x106363726172607270627632))).map Grid.toRows)
private def box27686_10_gram694_run32 : Option (Grid 12) := box27686_10_gram694_run32Rows.map Grid.ofRows
private theorem box27686_10_gram694_run32_eq : (box27686_10_gram694_run0.bind (run row27686Orientation.signs 6 0x106363726172607270627632)) = box27686_10_gram694_run32 := by decide +kernel

private theorem box27686_10_gram694_run : box27686_10_gram692_right.bind (run row27686Orientation.signs 38 0x106363726172607270627632768160816371762163a8a6858675617585738173807387a1a671762186a561a581732173a6537653635287a1327063208573527381736072a371537170313270) = box27686_10_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x106363726172607270627632768160816371762163a8a6858675617585738173807387a1a671762186a561a581732173a6537653635287a1327063208573527381736072a371537170313270 box27686_10_gram694_run0_eq (box27686_10_gram694_run32_eq)

def box27686_10_gram694 : Tree 12 := .close 38 0x106363726172607270627632768160816371762163a8a6858675617585738173807387a1a671762186a561a581732173a6537653635287a1327063208573527381736072a371537170313270
private theorem box27686_10_gram694_checked : box27686_10_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram694_run (by decide +kernel)

def box27686_10_gram692 : Tree 12 := .split 8 0x765387a163208173607287a1537175a1 3 7 (91613849785433) box27686_10_gram693 box27686_10_gram694
private theorem box27686_10_gram692_checked : box27686_10_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram688_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram692_run box27686_10_gram692_left_eq box27686_10_gram692_right_eq box27686_10_gram693_checked box27686_10_gram694_checked

def box27686_10_gram688 : Tree 12 := .split 1 0x7031 1 10 (77369874984234) box27686_10_gram689 box27686_10_gram692
private theorem box27686_10_gram688_checked : box27686_10_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram686_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram688_run box27686_10_gram688_left_eq box27686_10_gram688_right_eq box27686_10_gram689_checked box27686_10_gram692_checked

def box27686_10_gram686 : Tree 12 := .split 0 0x0 1 7 (-30660818386996) box27686_10_gram687 box27686_10_gram688
private theorem box27686_10_gram686_checked : box27686_10_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram685_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram686_run box27686_10_gram686_left_eq box27686_10_gram686_right_eq box27686_10_gram687_checked box27686_10_gram688_checked

private def box27686_10_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram685_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_10_gram695_run0 : Option (Grid 12) := box27686_10_gram695_run0Rows.map Grid.ofRows
private theorem box27686_10_gram695_run0_eq : (box27686_10_gram685_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_10_gram695_run0 := by decide +kernel

private theorem box27686_10_gram695_run : box27686_10_gram685_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_10_gram695_run0 :=
  box27686_10_gram695_run0_eq

private def box27686_10_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram695_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram695_left : Option (Grid 12) := box27686_10_gram695_leftRows.map Grid.ofRows
private theorem box27686_10_gram695_left_eq : splitChild? row27686Orientation.signs box27686_10_gram695_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram695_left := by decide +kernel

private def box27686_10_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram695_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram695_right : Option (Grid 12) := box27686_10_gram695_rightRows.map Grid.ofRows
private theorem box27686_10_gram695_right_eq : splitChild? row27686Orientation.signs box27686_10_gram695_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram695_right := by decide +kernel

private def box27686_10_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram695_left.bind (run row27686Orientation.signs 32 0xb0988073b07287a1b2a1ba81b781708198719741874190318490b198b19791748193978391838173807387a1b7814081973187319031b1809840b098b18491748193b7839783984387a140818471a271874184909840b0a8917497839183817321738073984387a184a1a0814081437184a08490918032709830b3a843a784a5a2738173a073807387a1a4715471a3717031))).map Grid.toRows)
private def box27686_10_gram696_run0 : Option (Grid 12) := box27686_10_gram696_run0Rows.map Grid.ofRows
private theorem box27686_10_gram696_run0_eq : (box27686_10_gram695_left.bind (run row27686Orientation.signs 32 0xb0988073b07287a1b2a1ba81b781708198719741874190318490b198b19791748193978391838173807387a1b7814081973187319031b1809840b098b18491748193b7839783984387a140818471a271874184909840b0a8917497839183817321738073984387a184a1a0814081437184a08490918032709830b3a843a784a5a2738173a073807387a1a4715471a3717031)) = box27686_10_gram696_run0 := by decide +kernel

private def box27686_10_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram696_run0.bind (run row27686Orientation.signs 32 0xb0988073b07287a1b2a1ba81b781708198719741874190318490b198b19791748193978391838173807387a1b7814081973187319031b1809840b098b18491748193b7839783984387a140818471a2718741))).map Grid.toRows)
private def box27686_10_gram696_run32 : Option (Grid 12) := box27686_10_gram696_run32Rows.map Grid.ofRows
private theorem box27686_10_gram696_run32_eq : (box27686_10_gram696_run0.bind (run row27686Orientation.signs 32 0xb0988073b07287a1b2a1ba81b781708198719741874190318490b198b19791748193978391838173807387a1b7814081973187319031b1809840b098b18491748193b7839783984387a140818471a2718741)) = box27686_10_gram696_run32 := by decide +kernel

private def box27686_10_gram696_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram696_run32.bind (run row27686Orientation.signs 9 0xb0988073b07287a1b2a1ba81b78170819871))).map Grid.toRows)
private def box27686_10_gram696_run64 : Option (Grid 12) := box27686_10_gram696_run64Rows.map Grid.ofRows
private theorem box27686_10_gram696_run64_eq : (box27686_10_gram696_run32.bind (run row27686Orientation.signs 9 0xb0988073b07287a1b2a1ba81b78170819871)) = box27686_10_gram696_run64 := by decide +kernel

private theorem box27686_10_gram696_run : box27686_10_gram695_left.bind (run row27686Orientation.signs 73 0xb0988073b07287a1b2a1ba81b781708198719741874190318490b198b19791748193978391838173807387a1b7814081973187319031b1809840b098b18491748193b7839783984387a140818471a271874184909840b0a8917497839183817321738073984387a184a1a0814081437184a08490918032709830b3a843a784a5a2738173a073807387a1a4715471a3717031) = box27686_10_gram696_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb0988073b07287a1b2a1ba81b781708198719741874190318490b198b19791748193978391838173807387a1b7814081973187319031b1809840b098b18491748193b7839783984387a140818471a271874184909840b0a8917497839183817321738073984387a184a1a0814081437184a08490918032709830b3a843a784a5a2738173a073807387a1a4715471a3717031 box27686_10_gram696_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb0988073b07287a1b2a1ba81b781708198719741874190318490b198b19791748193978391838173807387a1b7814081973187319031b1809840b098b18491748193b7839783984387a140818471a2718741 box27686_10_gram696_run32_eq (box27686_10_gram696_run64_eq))

def box27686_10_gram696 : Tree 12 := .close 73 0xb0988073b07287a1b2a1ba81b781708198719741874190318490b198b19791748193978391838173807387a1b7814081973187319031b1809840b098b18491748193b7839783984387a140818471a271874184909840b0a8917497839183817321738073984387a184a1a0814081437184a08490918032709830b3a843a784a5a2738173a073807387a1a4715471a3717031
private theorem box27686_10_gram696_checked : box27686_10_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram695_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram696_run (by decide +kernel)

private def box27686_10_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram695_right.bind (run row27686Orientation.signs 7 0x4390217391434031327043717031))).map Grid.toRows)
private def box27686_10_gram697_run0 : Option (Grid 12) := box27686_10_gram697_run0Rows.map Grid.ofRows
private theorem box27686_10_gram697_run0_eq : (box27686_10_gram695_right.bind (run row27686Orientation.signs 7 0x4390217391434031327043717031)) = box27686_10_gram697_run0 := by decide +kernel

private theorem box27686_10_gram697_run : box27686_10_gram695_right.bind (run row27686Orientation.signs 7 0x4390217391434031327043717031) = box27686_10_gram697_run0 :=
  box27686_10_gram697_run0_eq

private def box27686_10_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram697_run0 0 0 1 10 (77369874984234) false).map Grid.toRows)
private def box27686_10_gram697_left : Option (Grid 12) := box27686_10_gram697_leftRows.map Grid.ofRows
private theorem box27686_10_gram697_left_eq : splitChild? row27686Orientation.signs box27686_10_gram697_run0 0 0 1 10 (77369874984234) false = box27686_10_gram697_left := by decide +kernel

private def box27686_10_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram697_run0 0 0 1 10 (77369874984234) true).map Grid.toRows)
private def box27686_10_gram697_right : Option (Grid 12) := box27686_10_gram697_rightRows.map Grid.ofRows
private theorem box27686_10_gram697_right_eq : splitChild? row27686Orientation.signs box27686_10_gram697_run0 0 0 1 10 (77369874984234) true = box27686_10_gram697_right := by decide +kernel

private def box27686_10_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram697_left.bind (run row27686Orientation.signs 32 0x76536072632076536072632076536072632076536072632076536072857143909840632087a184a1405150318173807350737653607287a1547153718473817387a175a1a471a2716320))).map Grid.toRows)
private def box27686_10_gram698_run0 : Option (Grid 12) := box27686_10_gram698_run0Rows.map Grid.ofRows
private theorem box27686_10_gram698_run0_eq : (box27686_10_gram697_left.bind (run row27686Orientation.signs 32 0x76536072632076536072632076536072632076536072632076536072857143909840632087a184a1405150318173807350737653607287a1547153718473817387a175a1a471a2716320)) = box27686_10_gram698_run0 := by decide +kernel

private def box27686_10_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram698_run0.bind (run row27686Orientation.signs 5 0x76536072632076536072))).map Grid.toRows)
private def box27686_10_gram698_run32 : Option (Grid 12) := box27686_10_gram698_run32Rows.map Grid.ofRows
private theorem box27686_10_gram698_run32_eq : (box27686_10_gram698_run0.bind (run row27686Orientation.signs 5 0x76536072632076536072)) = box27686_10_gram698_run32 := by decide +kernel

private theorem box27686_10_gram698_run : box27686_10_gram697_left.bind (run row27686Orientation.signs 37 0x76536072632076536072632076536072632076536072632076536072857143909840632087a184a1405150318173807350737653607287a1547153718473817387a175a1a471a2716320) = box27686_10_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x76536072632076536072632076536072632076536072632076536072857143909840632087a184a1405150318173807350737653607287a1547153718473817387a175a1a471a2716320 box27686_10_gram698_run0_eq (box27686_10_gram698_run32_eq)

private def box27686_10_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram698_run32 0 0 3 7 (103635526716087) false).map Grid.toRows)
private def box27686_10_gram698_left : Option (Grid 12) := box27686_10_gram698_leftRows.map Grid.ofRows
private theorem box27686_10_gram698_left_eq : splitChild? row27686Orientation.signs box27686_10_gram698_run32 0 0 3 7 (103635526716087) false = box27686_10_gram698_left := by decide +kernel

private def box27686_10_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram698_run32 0 0 3 7 (103635526716087) true).map Grid.toRows)
private def box27686_10_gram698_right : Option (Grid 12) := box27686_10_gram698_rightRows.map Grid.ofRows
private theorem box27686_10_gram698_right_eq : splitChild? row27686Orientation.signs box27686_10_gram698_run32 0 0 3 7 (103635526716087) true = box27686_10_gram698_right := by decide +kernel

private def box27686_10_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram698_left.bind (run row27686Orientation.signs 26 0x98b6967586719541762196b8867561758671762161a5a65376536352632097839183857352732173327098308073a37153717031))).map Grid.toRows)
private def box27686_10_gram699_run0 : Option (Grid 12) := box27686_10_gram699_run0Rows.map Grid.ofRows
private theorem box27686_10_gram699_run0_eq : (box27686_10_gram698_left.bind (run row27686Orientation.signs 26 0x98b6967586719541762196b8867561758671762161a5a65376536352632097839183857352732173327098308073a37153717031)) = box27686_10_gram699_run0 := by decide +kernel

private theorem box27686_10_gram699_run : box27686_10_gram698_left.bind (run row27686Orientation.signs 26 0x98b6967586719541762196b8867561758671762161a5a65376536352632097839183857352732173327098308073a37153717031) = box27686_10_gram699_run0 :=
  box27686_10_gram699_run0_eq

def box27686_10_gram699 : Tree 12 := .close 26 0x98b6967586719541762196b8867561758671762161a5a65376536352632097839183857352732173327098308073a37153717031
private theorem box27686_10_gram699_checked : box27686_10_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram698_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram699_run (by decide +kernel)

private def box27686_10_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram698_right.bind (run row27686Orientation.signs 32 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a185a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b783978391838573817321738073765364536072b06287a185a184a1a0816371a271405198319031503121a08490637032709830b3a8b0a861a5a685a983918385738173a073807350737653a0726072a3715371437170316320))).map Grid.toRows)
private def box27686_10_gram700_run0 : Option (Grid 12) := box27686_10_gram700_run0Rows.map Grid.ofRows
private theorem box27686_10_gram700_run0_eq : (box27686_10_gram698_right.bind (run row27686Orientation.signs 32 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a185a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b783978391838573817321738073765364536072b06287a185a184a1a0816371a271405198319031503121a08490637032709830b3a8b0a861a5a685a983918385738173a073807350737653a0726072a3715371437170316320)) = box27686_10_gram700_run0 := by decide +kernel

private def box27686_10_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram700_run0.bind (run row27686Orientation.signs 32 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a185a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b783978391838573817321738073765364536072b06287a185a1))).map Grid.toRows)
private def box27686_10_gram700_run32 : Option (Grid 12) := box27686_10_gram700_run32Rows.map Grid.ofRows
private theorem box27686_10_gram700_run32_eq : (box27686_10_gram700_run0.bind (run row27686Orientation.signs 32 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a185a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b783978391838573817321738073765364536072b06287a185a1)) = box27686_10_gram700_run32 := by decide +kernel

private def box27686_10_gram700_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram700_run32.bind (run row27686Orientation.signs 32 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a1))).map Grid.toRows)
private def box27686_10_gram700_run64 : Option (Grid 12) := box27686_10_gram700_run64Rows.map Grid.ofRows
private theorem box27686_10_gram700_run64_eq : (box27686_10_gram700_run32.bind (run row27686Orientation.signs 32 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a1)) = box27686_10_gram700_run64 := by decide +kernel

private def box27686_10_gram700_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram700_run64.bind (run row27686Orientation.signs 7 0x92b8b29898b682b6967586757632))).map Grid.toRows)
private def box27686_10_gram700_run96 : Option (Grid 12) := box27686_10_gram700_run96Rows.map Grid.ofRows
private theorem box27686_10_gram700_run96_eq : (box27686_10_gram700_run64.bind (run row27686Orientation.signs 7 0x92b8b29898b682b6967586757632)) = box27686_10_gram700_run96 := by decide +kernel

private theorem box27686_10_gram700_run : box27686_10_gram698_right.bind (run row27686Orientation.signs 103 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a185a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b783978391838573817321738073765364536072b06287a185a184a1a0816371a271405198319031503121a08490637032709830b3a8b0a861a5a685a983918385738173a073807350737653a0726072a3715371437170316320) = box27686_10_gram700_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a185a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b783978391838573817321738073765364536072b06287a185a184a1a0816371a271405198319031503121a08490637032709830b3a8b0a861a5a685a983918385738173a073807350737653a0726072a3715371437170316320 box27686_10_gram700_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a185a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b783978391838573817321738073765364536072b06287a185a1 box27686_10_gram700_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a1 box27686_10_gram700_run64_eq (box27686_10_gram700_run96_eq)))

def box27686_10_gram700 : Tree 12 := .close 103 0x92b8b29898b682b696758675763295419831637086b960a996b863a8b297a685b792769296726072b78192a0a690864086b996b8b297b197a97497838573827381738073765364539672607287a185a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b783978391838573817321738073765364536072b06287a185a184a1a0816371a271405198319031503121a08490637032709830b3a8b0a861a5a685a983918385738173a073807350737653a0726072a3715371437170316320
private theorem box27686_10_gram700_checked : box27686_10_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram698_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram700_run (by decide +kernel)

def box27686_10_gram698 : Tree 12 := .split 37 0x76536072632076536072632076536072632076536072632076536072857143909840632087a184a1405150318173807350737653607287a1547153718473817387a175a1a471a2716320 3 7 (103635526716087) box27686_10_gram699 box27686_10_gram700
private theorem box27686_10_gram698_checked : box27686_10_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram697_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram698_run box27686_10_gram698_left_eq box27686_10_gram698_right_eq box27686_10_gram699_checked box27686_10_gram700_checked

private def box27686_10_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram697_right.bind (run row27686Orientation.signs 9 0x60724051547198308073507387a175a1a471))).map Grid.toRows)
private def box27686_10_gram701_run0 : Option (Grid 12) := box27686_10_gram701_run0Rows.map Grid.ofRows
private theorem box27686_10_gram701_run0_eq : (box27686_10_gram697_right.bind (run row27686Orientation.signs 9 0x60724051547198308073507387a175a1a471)) = box27686_10_gram701_run0 := by decide +kernel

private theorem box27686_10_gram701_run : box27686_10_gram697_right.bind (run row27686Orientation.signs 9 0x60724051547198308073507387a175a1a471) = box27686_10_gram701_run0 :=
  box27686_10_gram701_run0_eq

private def box27686_10_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram701_run0 0 0 3 7 (103635526716087) false).map Grid.toRows)
private def box27686_10_gram701_left : Option (Grid 12) := box27686_10_gram701_leftRows.map Grid.ofRows
private theorem box27686_10_gram701_left_eq : splitChild? row27686Orientation.signs box27686_10_gram701_run0 0 0 3 7 (103635526716087) false = box27686_10_gram701_left := by decide +kernel

private def box27686_10_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram701_run0 0 0 3 7 (103635526716087) true).map Grid.toRows)
private def box27686_10_gram701_right : Option (Grid 12) := box27686_10_gram701_rightRows.map Grid.ofRows
private theorem box27686_10_gram701_right_eq : splitChild? row27686Orientation.signs box27686_10_gram701_run0 0 0 3 7 (103635526716087) true = box27686_10_gram701_right := by decide +kernel

private def box27686_10_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram701_left.bind (run row27686Orientation.signs 25 0x98b696718671762196b8617597838671762161a5a6537653635298306320527321736072327080737653a371537170316320))).map Grid.toRows)
private def box27686_10_gram702_run0 : Option (Grid 12) := box27686_10_gram702_run0Rows.map Grid.ofRows
private theorem box27686_10_gram702_run0_eq : (box27686_10_gram701_left.bind (run row27686Orientation.signs 25 0x98b696718671762196b8617597838671762161a5a6537653635298306320527321736072327080737653a371537170316320)) = box27686_10_gram702_run0 := by decide +kernel

private theorem box27686_10_gram702_run : box27686_10_gram701_left.bind (run row27686Orientation.signs 25 0x98b696718671762196b8617597838671762161a5a6537653635298306320527321736072327080737653a371537170316320) = box27686_10_gram702_run0 :=
  box27686_10_gram702_run0_eq

def box27686_10_gram702 : Tree 12 := .close 25 0x98b696718671762196b8617597838671762161a5a6537653635298306320527321736072327080737653a371537170316320
private theorem box27686_10_gram702_checked : box27686_10_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram701_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram702_run (by decide +kernel)

private def box27686_10_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram701_right.bind (run row27686Orientation.signs 32 0x63707692607296b87692864096b8607264537692967243908640632096b86072405192a086409830a9749783807376536453a07287a184a150a1a271405184904390983063205273817321738073a072607287a1503184a08490327043a7a983a2738173a07350737653a3716371537170316320))).map Grid.toRows)
private def box27686_10_gram703_run0 : Option (Grid 12) := box27686_10_gram703_run0Rows.map Grid.ofRows
private theorem box27686_10_gram703_run0_eq : (box27686_10_gram701_right.bind (run row27686Orientation.signs 32 0x63707692607296b87692864096b8607264537692967243908640632096b86072405192a086409830a9749783807376536453a07287a184a150a1a271405184904390983063205273817321738073a072607287a1503184a08490327043a7a983a2738173a07350737653a3716371537170316320)) = box27686_10_gram703_run0 := by decide +kernel

private def box27686_10_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram703_run0.bind (run row27686Orientation.signs 26 0x63707692607296b87692864096b8607264537692967243908640632096b86072405192a086409830a9749783807376536453a072))).map Grid.toRows)
private def box27686_10_gram703_run32 : Option (Grid 12) := box27686_10_gram703_run32Rows.map Grid.ofRows
private theorem box27686_10_gram703_run32_eq : (box27686_10_gram703_run0.bind (run row27686Orientation.signs 26 0x63707692607296b87692864096b8607264537692967243908640632096b86072405192a086409830a9749783807376536453a072)) = box27686_10_gram703_run32 := by decide +kernel

private theorem box27686_10_gram703_run : box27686_10_gram701_right.bind (run row27686Orientation.signs 58 0x63707692607296b87692864096b8607264537692967243908640632096b86072405192a086409830a9749783807376536453a07287a184a150a1a271405184904390983063205273817321738073a072607287a1503184a08490327043a7a983a2738173a07350737653a3716371537170316320) = box27686_10_gram703_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63707692607296b87692864096b8607264537692967243908640632096b86072405192a086409830a9749783807376536453a07287a184a150a1a271405184904390983063205273817321738073a072607287a1503184a08490327043a7a983a2738173a07350737653a3716371537170316320 box27686_10_gram703_run0_eq (box27686_10_gram703_run32_eq)

private def box27686_10_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram703_run32 0 0 1 7 (-24822186312341) false).map Grid.toRows)
private def box27686_10_gram703_left : Option (Grid 12) := box27686_10_gram703_leftRows.map Grid.ofRows
private theorem box27686_10_gram703_left_eq : splitChild? row27686Orientation.signs box27686_10_gram703_run32 0 0 1 7 (-24822186312341) false = box27686_10_gram703_left := by decide +kernel

private def box27686_10_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram703_run32 0 0 1 7 (-24822186312341) true).map Grid.toRows)
private def box27686_10_gram703_right : Option (Grid 12) := box27686_10_gram703_rightRows.map Grid.ofRows
private theorem box27686_10_gram703_right_eq : splitChild? row27686Orientation.signs box27686_10_gram703_run32 0 0 1 7 (-24822186312341) true = box27686_10_gram703_right := by decide +kernel

private def box27686_10_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram703_left.bind (run row27686Orientation.signs 23 0x98b69675867597539843437195418541762184a043a761a59174918381732173a65363528571a4715471a3715371))).map Grid.toRows)
private def box27686_10_gram704_run0 : Option (Grid 12) := box27686_10_gram704_run0Rows.map Grid.ofRows
private theorem box27686_10_gram704_run0_eq : (box27686_10_gram703_left.bind (run row27686Orientation.signs 23 0x98b69675867597539843437195418541762184a043a761a59174918381732173a65363528571a4715471a3715371)) = box27686_10_gram704_run0 := by decide +kernel

private theorem box27686_10_gram704_run : box27686_10_gram703_left.bind (run row27686Orientation.signs 23 0x98b69675867597539843437195418541762184a043a761a59174918381732173a65363528571a4715471a3715371) = box27686_10_gram704_run0 :=
  box27686_10_gram704_run0_eq

def box27686_10_gram704 : Tree 12 := .close 23 0x98b69675867597539843437195418541762184a043a761a59174918381732173a65363528571a4715471a3715371
private theorem box27686_10_gram704_checked : box27686_10_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram704_run (by decide +kernel)

private def box27686_10_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram703_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b696758675637585739541762121a0983021a761a5a0738073a653635287a175a15471a3715371a2717031))).map Grid.toRows)
private def box27686_10_gram705_run0 : Option (Grid 12) := box27686_10_gram705_run0Rows.map Grid.ofRows
private theorem box27686_10_gram705_run0_eq : (box27686_10_gram703_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b696758675637585739541762121a0983021a761a5a0738073a653635287a175a15471a3715371a2717031)) = box27686_10_gram705_run0 := by decide +kernel

private theorem box27686_10_gram705_run : box27686_10_gram703_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b696758675637585739541762121a0983021a761a5a0738073a653635287a175a15471a3715371a2717031) = box27686_10_gram705_run0 :=
  box27686_10_gram705_run0_eq

def box27686_10_gram705 : Tree 12 := .close 25 0x63b996b8b39898b696758675637585739541762121a0983021a761a5a0738073a653635287a175a15471a3715371a2717031
private theorem box27686_10_gram705_checked : box27686_10_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram705_run (by decide +kernel)

def box27686_10_gram703 : Tree 12 := .split 58 0x63707692607296b87692864096b8607264537692967243908640632096b86072405192a086409830a9749783807376536453a07287a184a150a1a271405184904390983063205273817321738073a072607287a1503184a08490327043a7a983a2738173a07350737653a3716371537170316320 1 7 (-24822186312341) box27686_10_gram704 box27686_10_gram705
private theorem box27686_10_gram703_checked : box27686_10_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram703_run box27686_10_gram703_left_eq box27686_10_gram703_right_eq box27686_10_gram704_checked box27686_10_gram705_checked

def box27686_10_gram701 : Tree 12 := .split 9 0x60724051547198308073507387a175a1a471 3 7 (103635526716087) box27686_10_gram702 box27686_10_gram703
private theorem box27686_10_gram701_checked : box27686_10_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram697_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram701_run box27686_10_gram701_left_eq box27686_10_gram701_right_eq box27686_10_gram702_checked box27686_10_gram703_checked

def box27686_10_gram697 : Tree 12 := .split 7 0x4390217391434031327043717031 1 10 (77369874984234) box27686_10_gram698 box27686_10_gram701
private theorem box27686_10_gram697_checked : box27686_10_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram695_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram697_run box27686_10_gram697_left_eq box27686_10_gram697_right_eq box27686_10_gram698_checked box27686_10_gram701_checked

def box27686_10_gram695 : Tree 12 := .split 1 0x9230 1 7 (-30660818386996) box27686_10_gram696 box27686_10_gram697
private theorem box27686_10_gram695_checked : box27686_10_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram685_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram695_run box27686_10_gram695_left_eq box27686_10_gram695_right_eq box27686_10_gram696_checked box27686_10_gram697_checked

def box27686_10_gram685 : Tree 12 := .split 1 0x75a1 3 7 (97624688250760) box27686_10_gram686 box27686_10_gram695
theorem box27686_10_gram685_checked : box27686_10_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram685_run box27686_10_gram685_left_eq box27686_10_gram685_right_eq box27686_10_gram686_checked box27686_10_gram695_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
