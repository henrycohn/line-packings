module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram678_run : box27686_13_gram677_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram677_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram677_left

private def box27686_13_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram677_left 0 0 1 7 (-43826215105810) false).map Grid.toRows)
private def box27686_13_gram678_left : Option (Grid 12) := box27686_13_gram678_leftRows.map Grid.ofRows
private theorem box27686_13_gram678_left_eq : splitChild? row27686Orientation.signs box27686_13_gram677_left 0 0 1 7 (-43826215105810) false = box27686_13_gram678_left := by decide +kernel

private def box27686_13_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram677_left 0 0 1 7 (-43826215105810) true).map Grid.toRows)
private def box27686_13_gram678_right : Option (Grid 12) := box27686_13_gram678_rightRows.map Grid.ofRows
private theorem box27686_13_gram678_right_eq : splitChild? row27686Orientation.signs box27686_13_gram677_left 0 0 1 7 (-43826215105810) true = box27686_13_gram678_right := by decide +kernel

private def box27686_13_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram678_left.bind (run row27686Orientation.signs 18 0x8174817387a181939173849098109174978340818490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_13_gram679_run0 : Option (Grid 12) := box27686_13_gram679_run0Rows.map Grid.ofRows
private theorem box27686_13_gram679_run0_eq : (box27686_13_gram678_left.bind (run row27686Orientation.signs 18 0x8174817387a181939173849098109174978340818490984084a7807387a1a47184717031)) = box27686_13_gram679_run0 := by decide +kernel

private theorem box27686_13_gram679_run : box27686_13_gram678_left.bind (run row27686Orientation.signs 18 0x8174817387a181939173849098109174978340818490984084a7807387a1a47184717031) = box27686_13_gram679_run0 :=
  box27686_13_gram679_run0_eq

def box27686_13_gram679 : Tree 12 := .close 18 0x8174817387a181939173849098109174978340818490984084a7807387a1a47184717031
private theorem box27686_13_gram679_checked : box27686_13_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram679_run (by decide +kernel)

private def box27686_13_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram678_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_13_gram680_run0 : Option (Grid 12) := box27686_13_gram680_run0Rows.map Grid.ofRows
private theorem box27686_13_gram680_run0_eq : (box27686_13_gram678_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_13_gram680_run0 := by decide +kernel

private theorem box27686_13_gram680_run : box27686_13_gram678_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_13_gram680_run0 :=
  box27686_13_gram680_run0_eq

private def box27686_13_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram680_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram680_left : Option (Grid 12) := box27686_13_gram680_leftRows.map Grid.ofRows
private theorem box27686_13_gram680_left_eq : splitChild? row27686Orientation.signs box27686_13_gram680_run0 0 0 1 10 (43826215105809) false = box27686_13_gram680_left := by decide +kernel

private def box27686_13_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram680_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram680_right : Option (Grid 12) := box27686_13_gram680_rightRows.map Grid.ofRows
private theorem box27686_13_gram680_right_eq : splitChild? row27686Orientation.signs box27686_13_gram680_run0 0 0 1 10 (43826215105809) true = box27686_13_gram680_right := by decide +kernel

private def box27686_13_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram680_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_13_gram681_run0 : Option (Grid 12) := box27686_13_gram681_run0Rows.map Grid.ofRows
private theorem box27686_13_gram681_run0_eq : (box27686_13_gram680_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_13_gram681_run0 := by decide +kernel

private theorem box27686_13_gram681_run : box27686_13_gram680_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_13_gram681_run0 :=
  box27686_13_gram681_run0_eq

private def box27686_13_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram681_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram681_left : Option (Grid 12) := box27686_13_gram681_leftRows.map Grid.ofRows
private theorem box27686_13_gram681_left_eq : splitChild? row27686Orientation.signs box27686_13_gram681_run0 0 0 3 7 (74595369451563) false = box27686_13_gram681_left := by decide +kernel

private def box27686_13_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram681_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram681_right : Option (Grid 12) := box27686_13_gram681_rightRows.map Grid.ofRows
private theorem box27686_13_gram681_right_eq : splitChild? row27686Orientation.signs box27686_13_gram681_run0 0 0 3 7 (74595369451563) true = box27686_13_gram681_right := by decide +kernel

private def box27686_13_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram681_left.bind (run row27686Orientation.signs 21 0x637284909830321080737653637287a12130321084a7817321737653637287a121303210217370313270))).map Grid.toRows)
private def box27686_13_gram682_run0 : Option (Grid 12) := box27686_13_gram682_run0Rows.map Grid.ofRows
private theorem box27686_13_gram682_run0_eq : (box27686_13_gram681_left.bind (run row27686Orientation.signs 21 0x637284909830321080737653637287a12130321084a7817321737653637287a121303210217370313270)) = box27686_13_gram682_run0 := by decide +kernel

private theorem box27686_13_gram682_run : box27686_13_gram681_left.bind (run row27686Orientation.signs 21 0x637284909830321080737653637287a12130321084a7817321737653637287a121303210217370313270) = box27686_13_gram682_run0 :=
  box27686_13_gram682_run0_eq

private def box27686_13_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram682_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram682_left : Option (Grid 12) := box27686_13_gram682_leftRows.map Grid.ofRows
private theorem box27686_13_gram682_left_eq : splitChild? row27686Orientation.signs box27686_13_gram682_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram682_left := by decide +kernel

private def box27686_13_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram682_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram682_right : Option (Grid 12) := box27686_13_gram682_rightRows.map Grid.ofRows
private theorem box27686_13_gram682_right_eq : splitChild? row27686Orientation.signs box27686_13_gram682_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram682_right := by decide +kernel

private def box27686_13_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram682_left.bind (run row27686Orientation.signs 8 0x91749783918391738173981091749783))).map Grid.toRows)
private def box27686_13_gram683_run0 : Option (Grid 12) := box27686_13_gram683_run0Rows.map Grid.ofRows
private theorem box27686_13_gram683_run0_eq : (box27686_13_gram682_left.bind (run row27686Orientation.signs 8 0x91749783918391738173981091749783)) = box27686_13_gram683_run0 := by decide +kernel

private theorem box27686_13_gram683_run : box27686_13_gram682_left.bind (run row27686Orientation.signs 8 0x91749783918391738173981091749783) = box27686_13_gram683_run0 :=
  box27686_13_gram683_run0_eq

def box27686_13_gram683 : Tree 12 := .close 8 0x91749783918391738173981091749783
private theorem box27686_13_gram683_checked : box27686_13_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram682_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram683_run (by decide +kernel)

private def box27686_13_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram682_right.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b78132106387b1846372763287a1849098402130321063a8b18381738073637287a184a140818490864021303210b3a864a5b783817321738073a6537653607287a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_13_gram684_run0 : Option (Grid 12) := box27686_13_gram684_run0Rows.map Grid.ofRows
private theorem box27686_13_gram684_run0_eq : (box27686_13_gram682_right.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b78132106387b1846372763287a1849098402130321063a8b18381738073637287a184a140818490864021303210b3a864a5b783817321738073a6537653607287a184a1a4715471a3715371407175417031)) = box27686_13_gram684_run0 := by decide +kernel

private def box27686_13_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram684_run0.bind (run row27686Orientation.signs 15 0x82b6b2768673827363727632b78132106387b1846372763287a184909840))).map Grid.toRows)
private def box27686_13_gram684_run32 : Option (Grid 12) := box27686_13_gram684_run32Rows.map Grid.ofRows
private theorem box27686_13_gram684_run32_eq : (box27686_13_gram684_run0.bind (run row27686Orientation.signs 15 0x82b6b2768673827363727632b78132106387b1846372763287a184909840)) = box27686_13_gram684_run32 := by decide +kernel

private theorem box27686_13_gram684_run : box27686_13_gram682_right.bind (run row27686Orientation.signs 47 0x82b6b2768673827363727632b78132106387b1846372763287a1849098402130321063a8b18381738073637287a184a140818490864021303210b3a864a5b783817321738073a6537653607287a184a1a4715471a3715371407175417031) = box27686_13_gram684_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x82b6b2768673827363727632b78132106387b1846372763287a1849098402130321063a8b18381738073637287a184a140818490864021303210b3a864a5b783817321738073a6537653607287a184a1a4715471a3715371407175417031 box27686_13_gram684_run0_eq (box27686_13_gram684_run32_eq)

def box27686_13_gram684 : Tree 12 := .close 47 0x82b6b2768673827363727632b78132106387b1846372763287a1849098402130321063a8b18381738073637287a184a140818490864021303210b3a864a5b783817321738073a6537653607287a184a1a4715471a3715371407175417031
private theorem box27686_13_gram684_checked : box27686_13_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram682_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram684_run (by decide +kernel)

def box27686_13_gram682 : Tree 12 := .split 21 0x637284909830321080737653637287a12130321084a7817321737653637287a121303210217370313270 1 7 (-32215663721436) box27686_13_gram683 box27686_13_gram684
private theorem box27686_13_gram682_checked : box27686_13_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram681_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram682_run box27686_13_gram682_left_eq box27686_13_gram682_right_eq box27686_13_gram683_checked box27686_13_gram684_checked

private def box27686_13_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram681_right.bind (run row27686Orientation.signs 6 0x213084a7637287a132707031))).map Grid.toRows)
private def box27686_13_gram685_run0 : Option (Grid 12) := box27686_13_gram685_run0Rows.map Grid.ofRows
private theorem box27686_13_gram685_run0_eq : (box27686_13_gram681_right.bind (run row27686Orientation.signs 6 0x213084a7637287a132707031)) = box27686_13_gram685_run0 := by decide +kernel

private theorem box27686_13_gram685_run : box27686_13_gram681_right.bind (run row27686Orientation.signs 6 0x213084a7637287a132707031) = box27686_13_gram685_run0 :=
  box27686_13_gram685_run0_eq

private def box27686_13_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram685_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram685_left : Option (Grid 12) := box27686_13_gram685_leftRows.map Grid.ofRows
private theorem box27686_13_gram685_left_eq : splitChild? row27686Orientation.signs box27686_13_gram685_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram685_left := by decide +kernel

private def box27686_13_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram685_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram685_right : Option (Grid 12) := box27686_13_gram685_rightRows.map Grid.ofRows
private theorem box27686_13_gram685_right_eq : splitChild? row27686Orientation.signs box27686_13_gram685_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram685_right := by decide +kernel

private def box27686_13_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram685_left.bind (run row27686Orientation.signs 15 0x917497839183817387a187418490918098408173807387a184a1a4717031))).map Grid.toRows)
private def box27686_13_gram686_run0 : Option (Grid 12) := box27686_13_gram686_run0Rows.map Grid.ofRows
private theorem box27686_13_gram686_run0_eq : (box27686_13_gram685_left.bind (run row27686Orientation.signs 15 0x917497839183817387a187418490918098408173807387a184a1a4717031)) = box27686_13_gram686_run0 := by decide +kernel

private theorem box27686_13_gram686_run : box27686_13_gram685_left.bind (run row27686Orientation.signs 15 0x917497839183817387a187418490918098408173807387a184a1a4717031) = box27686_13_gram686_run0 :=
  box27686_13_gram686_run0_eq

def box27686_13_gram686 : Tree 12 := .close 15 0x917497839183817387a187418490918098408173807387a184a1a4717031
private theorem box27686_13_gram686_checked : box27686_13_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram685_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram686_run (by decide +kernel)

private def box27686_13_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram685_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b25386403210b586528664a5857382738073a653607287a140818541849063709840864021303210608764a5527381738073a65376536372607287a184a1408153717541849021303210817380737653637287a184a15471537121303210b3a884a781732173765387a175a1a471a3715371407175417031))).map Grid.toRows)
private def box27686_13_gram687_run0 : Option (Grid 12) := box27686_13_gram687_run0Rows.map Grid.ofRows
private theorem box27686_13_gram687_run0_eq : (box27686_13_gram685_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b25386403210b586528664a5857382738073a653607287a140818541849063709840864021303210608764a5527381738073a65376536372607287a184a1408153717541849021303210817380737653637287a184a15471537121303210b3a884a781732173765387a175a1a471a3715371407175417031)) = box27686_13_gram687_run0 := by decide +kernel

private def box27686_13_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram687_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b25386403210b586528664a5857382738073a653607287a140818541849063709840864021303210608764a5527381738073a65376536372))).map Grid.toRows)
private def box27686_13_gram687_run32 : Option (Grid 12) := box27686_13_gram687_run32Rows.map Grid.ofRows
private theorem box27686_13_gram687_run32_eq : (box27686_13_gram687_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b25386403210b586528664a5857382738073a653607287a140818541849063709840864021303210608764a5527381738073a65376536372)) = box27686_13_gram687_run32 := by decide +kernel

private theorem box27686_13_gram687_run : box27686_13_gram685_right.bind (run row27686Orientation.signs 64 0x31203287218782b6b25386403210b586528664a5857382738073a653607287a140818541849063709840864021303210608764a5527381738073a65376536372607287a184a1408153717541849021303210817380737653637287a184a15471537121303210b3a884a781732173765387a175a1a471a3715371407175417031) = box27686_13_gram687_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x31203287218782b6b25386403210b586528664a5857382738073a653607287a140818541849063709840864021303210608764a5527381738073a65376536372607287a184a1408153717541849021303210817380737653637287a184a15471537121303210b3a884a781732173765387a175a1a471a3715371407175417031 box27686_13_gram687_run0_eq (box27686_13_gram687_run32_eq)

def box27686_13_gram687 : Tree 12 := .close 64 0x31203287218782b6b25386403210b586528664a5857382738073a653607287a140818541849063709840864021303210608764a5527381738073a65376536372607287a184a1408153717541849021303210817380737653637287a184a15471537121303210b3a884a781732173765387a175a1a471a3715371407175417031
private theorem box27686_13_gram687_checked : box27686_13_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram685_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram687_run (by decide +kernel)

def box27686_13_gram685 : Tree 12 := .split 6 0x213084a7637287a132707031 1 7 (-32215663721436) box27686_13_gram686 box27686_13_gram687
private theorem box27686_13_gram685_checked : box27686_13_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram681_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram685_run box27686_13_gram685_left_eq box27686_13_gram685_right_eq box27686_13_gram686_checked box27686_13_gram687_checked

def box27686_13_gram681 : Tree 12 := .split 2 0x75a1a471 3 7 (74595369451563) box27686_13_gram682 box27686_13_gram685
private theorem box27686_13_gram681_checked : box27686_13_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram680_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram681_run box27686_13_gram681_left_eq box27686_13_gram681_right_eq box27686_13_gram682_checked box27686_13_gram685_checked

private def box27686_13_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram680_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_13_gram688_run0 : Option (Grid 12) := box27686_13_gram688_run0Rows.map Grid.ofRows
private theorem box27686_13_gram688_run0_eq : (box27686_13_gram680_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_13_gram688_run0 := by decide +kernel

private theorem box27686_13_gram688_run : box27686_13_gram680_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_13_gram688_run0 :=
  box27686_13_gram688_run0_eq

private def box27686_13_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram688_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram688_left : Option (Grid 12) := box27686_13_gram688_leftRows.map Grid.ofRows
private theorem box27686_13_gram688_left_eq : splitChild? row27686Orientation.signs box27686_13_gram688_run0 0 0 3 7 (74595369451563) false = box27686_13_gram688_left := by decide +kernel

private def box27686_13_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram688_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram688_right : Option (Grid 12) := box27686_13_gram688_rightRows.map Grid.ofRows
private theorem box27686_13_gram688_right_eq : splitChild? row27686Orientation.signs box27686_13_gram688_run0 0 0 3 7 (74595369451563) true = box27686_13_gram688_right := by decide +kernel

private def box27686_13_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram688_left.bind (run row27686Orientation.signs 10 0x6372321097839830213081732173807370313270))).map Grid.toRows)
private def box27686_13_gram689_run0 : Option (Grid 12) := box27686_13_gram689_run0Rows.map Grid.ofRows
private theorem box27686_13_gram689_run0_eq : (box27686_13_gram688_left.bind (run row27686Orientation.signs 10 0x6372321097839830213081732173807370313270)) = box27686_13_gram689_run0 := by decide +kernel

private theorem box27686_13_gram689_run : box27686_13_gram688_left.bind (run row27686Orientation.signs 10 0x6372321097839830213081732173807370313270) = box27686_13_gram689_run0 :=
  box27686_13_gram689_run0_eq

private def box27686_13_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram689_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram689_left : Option (Grid 12) := box27686_13_gram689_leftRows.map Grid.ofRows
private theorem box27686_13_gram689_left_eq : splitChild? row27686Orientation.signs box27686_13_gram689_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram689_left := by decide +kernel

private def box27686_13_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram689_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram689_right : Option (Grid 12) := box27686_13_gram689_rightRows.map Grid.ofRows
private theorem box27686_13_gram689_right_eq : splitChild? row27686Orientation.signs box27686_13_gram689_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram689_right := by decide +kernel

private def box27686_13_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram689_left.bind (run row27686Orientation.signs 32 0x87418490984071948193978391838173807387a18091408198718471874197319031849091809810917481939783817384a140819871903184909180981084a79174807387a1a4717031))).map Grid.toRows)
private def box27686_13_gram690_run0 : Option (Grid 12) := box27686_13_gram690_run0Rows.map Grid.ofRows
private theorem box27686_13_gram690_run0_eq : (box27686_13_gram689_left.bind (run row27686Orientation.signs 32 0x87418490984071948193978391838173807387a18091408198718471874197319031849091809810917481939783817384a140819871903184909180981084a79174807387a1a4717031)) = box27686_13_gram690_run0 := by decide +kernel

private def box27686_13_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram690_run0.bind (run row27686Orientation.signs 5 0x87418490984071948193))).map Grid.toRows)
private def box27686_13_gram690_run32 : Option (Grid 12) := box27686_13_gram690_run32Rows.map Grid.ofRows
private theorem box27686_13_gram690_run32_eq : (box27686_13_gram690_run0.bind (run row27686Orientation.signs 5 0x87418490984071948193)) = box27686_13_gram690_run32 := by decide +kernel

private theorem box27686_13_gram690_run : box27686_13_gram689_left.bind (run row27686Orientation.signs 37 0x87418490984071948193978391838173807387a18091408198718471874197319031849091809810917481939783817384a140819871903184909180981084a79174807387a1a4717031) = box27686_13_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x87418490984071948193978391838173807387a18091408198718471874197319031849091809810917481939783817384a140819871903184909180981084a79174807387a1a4717031 box27686_13_gram690_run0_eq (box27686_13_gram690_run32_eq)

def box27686_13_gram690 : Tree 12 := .close 37 0x87418490984071948193978391838173807387a18091408198718471874197319031849091809810917481939783817384a140819871903184909180981084a79174807387a1a4717031
private theorem box27686_13_gram690_checked : box27686_13_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram690_run (by decide +kernel)

private def box27686_13_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram689_right.bind (run row27686Orientation.signs 18 0x635285715273632032106072213032107653637253712130321081732173765375a17031))).map Grid.toRows)
private def box27686_13_gram691_run0 : Option (Grid 12) := box27686_13_gram691_run0Rows.map Grid.ofRows
private theorem box27686_13_gram691_run0_eq : (box27686_13_gram689_right.bind (run row27686Orientation.signs 18 0x635285715273632032106072213032107653637253712130321081732173765375a17031)) = box27686_13_gram691_run0 := by decide +kernel

private theorem box27686_13_gram691_run : box27686_13_gram689_right.bind (run row27686Orientation.signs 18 0x635285715273632032106072213032107653637253712130321081732173765375a17031) = box27686_13_gram691_run0 :=
  box27686_13_gram691_run0_eq

private def box27686_13_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram691_run0 0 0 1 10 (55436766490183) false).map Grid.toRows)
private def box27686_13_gram691_left : Option (Grid 12) := box27686_13_gram691_leftRows.map Grid.ofRows
private theorem box27686_13_gram691_left_eq : splitChild? row27686Orientation.signs box27686_13_gram691_run0 0 0 1 10 (55436766490183) false = box27686_13_gram691_left := by decide +kernel

private def box27686_13_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram691_run0 0 0 1 10 (55436766490183) true).map Grid.toRows)
private def box27686_13_gram691_right : Option (Grid 12) := box27686_13_gram691_rightRows.map Grid.ofRows
private theorem box27686_13_gram691_right_eq : splitChild? row27686Orientation.signs box27686_13_gram691_run0 0 0 1 10 (55436766490183) true = box27686_13_gram691_right := by decide +kernel

private def box27686_13_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram691_left.bind (run row27686Orientation.signs 21 0x7632637176516387618761758173763287a163a886a5a68585738173a653635287a185a175a152a1a371))).map Grid.toRows)
private def box27686_13_gram692_run0 : Option (Grid 12) := box27686_13_gram692_run0Rows.map Grid.ofRows
private theorem box27686_13_gram692_run0_eq : (box27686_13_gram691_left.bind (run row27686Orientation.signs 21 0x7632637176516387618761758173763287a163a886a5a68585738173a653635287a185a175a152a1a371)) = box27686_13_gram692_run0 := by decide +kernel

private theorem box27686_13_gram692_run : box27686_13_gram691_left.bind (run row27686Orientation.signs 21 0x7632637176516387618761758173763287a163a886a5a68585738173a653635287a185a175a152a1a371) = box27686_13_gram692_run0 :=
  box27686_13_gram692_run0_eq

def box27686_13_gram692 : Tree 12 := .close 21 0x7632637176516387618761758173763287a163a886a5a68585738173a653635287a185a175a152a1a371
private theorem box27686_13_gram692_checked : box27686_13_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram691_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram692_run (by decide +kernel)

private def box27686_13_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram691_right.bind (run row27686Orientation.signs 24 0x8562867176216187528661758265867385738273763287a163a886a561a5a685857352738173a65387a185a175a1a371))).map Grid.toRows)
private def box27686_13_gram693_run0 : Option (Grid 12) := box27686_13_gram693_run0Rows.map Grid.ofRows
private theorem box27686_13_gram693_run0_eq : (box27686_13_gram691_right.bind (run row27686Orientation.signs 24 0x8562867176216187528661758265867385738273763287a163a886a561a5a685857352738173a65387a185a175a1a371)) = box27686_13_gram693_run0 := by decide +kernel

private theorem box27686_13_gram693_run : box27686_13_gram691_right.bind (run row27686Orientation.signs 24 0x8562867176216187528661758265867385738273763287a163a886a561a5a685857352738173a65387a185a175a1a371) = box27686_13_gram693_run0 :=
  box27686_13_gram693_run0_eq

def box27686_13_gram693 : Tree 12 := .close 24 0x8562867176216187528661758265867385738273763287a163a886a561a5a685857352738173a65387a185a175a1a371
private theorem box27686_13_gram693_checked : box27686_13_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram691_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram693_run (by decide +kernel)

def box27686_13_gram691 : Tree 12 := .split 18 0x635285715273632032106072213032107653637253712130321081732173765375a17031 1 10 (55436766490183) box27686_13_gram692 box27686_13_gram693
private theorem box27686_13_gram691_checked : box27686_13_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram689_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram691_run box27686_13_gram691_left_eq box27686_13_gram691_right_eq box27686_13_gram692_checked box27686_13_gram693_checked

def box27686_13_gram689 : Tree 12 := .split 10 0x6372321097839830213081732173807370313270 1 7 (-32215663721436) box27686_13_gram690 box27686_13_gram691
private theorem box27686_13_gram689_checked : box27686_13_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram689_run box27686_13_gram689_left_eq box27686_13_gram689_right_eq box27686_13_gram690_checked box27686_13_gram691_checked

private def box27686_13_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram688_right.bind (run row27686Orientation.signs 5 0x97833270983080737031))).map Grid.toRows)
private def box27686_13_gram694_run0 : Option (Grid 12) := box27686_13_gram694_run0Rows.map Grid.ofRows
private theorem box27686_13_gram694_run0_eq : (box27686_13_gram688_right.bind (run row27686Orientation.signs 5 0x97833270983080737031)) = box27686_13_gram694_run0 := by decide +kernel

private theorem box27686_13_gram694_run : box27686_13_gram688_right.bind (run row27686Orientation.signs 5 0x97833270983080737031) = box27686_13_gram694_run0 :=
  box27686_13_gram694_run0_eq

private def box27686_13_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram694_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram694_left : Option (Grid 12) := box27686_13_gram694_leftRows.map Grid.ofRows
private theorem box27686_13_gram694_left_eq : splitChild? row27686Orientation.signs box27686_13_gram694_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram694_left := by decide +kernel

private def box27686_13_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram694_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram694_right : Option (Grid 12) := box27686_13_gram694_rightRows.map Grid.ofRows
private theorem box27686_13_gram694_right_eq : splitChild? row27686Orientation.signs box27686_13_gram694_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram694_right := by decide +kernel

private def box27686_13_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram694_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1987181939183817387a198719731917491738173))).map Grid.toRows)
private def box27686_13_gram695_run0 : Option (Grid 12) := box27686_13_gram695_run0Rows.map Grid.ofRows
private theorem box27686_13_gram695_run0_eq : (box27686_13_gram694_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1987181939183817387a198719731917491738173)) = box27686_13_gram695_run0 := by decide +kernel

private theorem box27686_13_gram695_run : box27686_13_gram694_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1987181939183817387a198719731917491738173) = box27686_13_gram695_run0 :=
  box27686_13_gram695_run0_eq

def box27686_13_gram695 : Tree 12 := .close 15 0x917497839183817387a1987181939183817387a198719731917491738173
private theorem box27686_13_gram695_checked : box27686_13_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram695_run (by decide +kernel)

private def box27686_13_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram694_right.bind (run row27686Orientation.signs 19 0x765360726320321021303210213032102130817387a18571537132708173217375a140717031))).map Grid.toRows)
private def box27686_13_gram696_run0 : Option (Grid 12) := box27686_13_gram696_run0Rows.map Grid.ofRows
private theorem box27686_13_gram696_run0_eq : (box27686_13_gram694_right.bind (run row27686Orientation.signs 19 0x765360726320321021303210213032102130817387a18571537132708173217375a140717031)) = box27686_13_gram696_run0 := by decide +kernel

private theorem box27686_13_gram696_run : box27686_13_gram694_right.bind (run row27686Orientation.signs 19 0x765360726320321021303210213032102130817387a18571537132708173217375a140717031) = box27686_13_gram696_run0 :=
  box27686_13_gram696_run0_eq

private def box27686_13_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram696_run0 0 0 1 10 (55436766490183) false).map Grid.toRows)
private def box27686_13_gram696_left : Option (Grid 12) := box27686_13_gram696_leftRows.map Grid.ofRows
private theorem box27686_13_gram696_left_eq : splitChild? row27686Orientation.signs box27686_13_gram696_run0 0 0 1 10 (55436766490183) false = box27686_13_gram696_left := by decide +kernel

private def box27686_13_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram696_run0 0 0 1 10 (55436766490183) true).map Grid.toRows)
private def box27686_13_gram696_right : Option (Grid 12) := box27686_13_gram696_rightRows.map Grid.ofRows
private theorem box27686_13_gram696_right_eq : splitChild? row27686Orientation.signs box27686_13_gram696_run0 0 0 1 10 (55436766490183) true = box27686_13_gram696_right := by decide +kernel

private def box27686_13_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram696_left.bind (run row27686Orientation.signs 32 0x4086607286717651645184906490964096b86187608761758673645360726352763240816451984063a8528664a561a5a685857382738173a653635287a185a184a140818490864064a5527381738073a6536372607287a184a1547153716451849043a761a5a6858475857384738173765387a185a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_13_gram697_run0 : Option (Grid 12) := box27686_13_gram697_run0Rows.map Grid.ofRows
private theorem box27686_13_gram697_run0_eq : (box27686_13_gram696_left.bind (run row27686Orientation.signs 32 0x4086607286717651645184906490964096b86187608761758673645360726352763240816451984063a8528664a561a5a685857382738173a653635287a185a184a140818490864064a5527381738073a6536372607287a184a1547153716451849043a761a5a6858475857384738173765387a185a175a154a1a471a3716320)) = box27686_13_gram697_run0 := by decide +kernel

private def box27686_13_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram697_run0.bind (run row27686Orientation.signs 32 0x4086607286717651645184906490964096b86187608761758673645360726352763240816451984063a8528664a561a5a685857382738173a653635287a185a1))).map Grid.toRows)
private def box27686_13_gram697_run32 : Option (Grid 12) := box27686_13_gram697_run32Rows.map Grid.ofRows
private theorem box27686_13_gram697_run32_eq : (box27686_13_gram697_run0.bind (run row27686Orientation.signs 32 0x4086607286717651645184906490964096b86187608761758673645360726352763240816451984063a8528664a561a5a685857382738173a653635287a185a1)) = box27686_13_gram697_run32 := by decide +kernel

private theorem box27686_13_gram697_run : box27686_13_gram696_left.bind (run row27686Orientation.signs 64 0x4086607286717651645184906490964096b86187608761758673645360726352763240816451984063a8528664a561a5a685857382738173a653635287a185a184a140818490864064a5527381738073a6536372607287a184a1547153716451849043a761a5a6858475857384738173765387a185a175a154a1a471a3716320) = box27686_13_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x4086607286717651645184906490964096b86187608761758673645360726352763240816451984063a8528664a561a5a685857382738173a653635287a185a184a140818490864064a5527381738073a6536372607287a184a1547153716451849043a761a5a6858475857384738173765387a185a175a154a1a471a3716320 box27686_13_gram697_run0_eq (box27686_13_gram697_run32_eq)

def box27686_13_gram697 : Tree 12 := .close 64 0x4086607286717651645184906490964096b86187608761758673645360726352763240816451984063a8528664a561a5a685857382738173a653635287a185a184a140818490864064a5527381738073a6536372607287a184a1547153716451849043a761a5a6858475857384738173765387a185a175a154a1a471a3716320
private theorem box27686_13_gram697_checked : box27686_13_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram696_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram697_run (by decide +kernel)

private def box27686_13_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram696_right.bind (run row27686Orientation.signs 32 0x7152218021875286857681766175826586736352763287a185a163875286826586738573827381736352763287a185a163a886a5a6858573527381738073a6537653635287a185a15371632052738173607287a175a1a371))).map Grid.toRows)
private def box27686_13_gram698_run0 : Option (Grid 12) := box27686_13_gram698_run0Rows.map Grid.ofRows
private theorem box27686_13_gram698_run0_eq : (box27686_13_gram696_right.bind (run row27686Orientation.signs 32 0x7152218021875286857681766175826586736352763287a185a163875286826586738573827381736352763287a185a163a886a5a6858573527381738073a6537653635287a185a15371632052738173607287a175a1a371)) = box27686_13_gram698_run0 := by decide +kernel

private def box27686_13_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram698_run0.bind (run row27686Orientation.signs 12 0x7152218021875286857681766175826586736352763287a1))).map Grid.toRows)
private def box27686_13_gram698_run32 : Option (Grid 12) := box27686_13_gram698_run32Rows.map Grid.ofRows
private theorem box27686_13_gram698_run32_eq : (box27686_13_gram698_run0.bind (run row27686Orientation.signs 12 0x7152218021875286857681766175826586736352763287a1)) = box27686_13_gram698_run32 := by decide +kernel

private theorem box27686_13_gram698_run : box27686_13_gram696_right.bind (run row27686Orientation.signs 44 0x7152218021875286857681766175826586736352763287a185a163875286826586738573827381736352763287a185a163a886a5a6858573527381738073a6537653635287a185a15371632052738173607287a175a1a371) = box27686_13_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x7152218021875286857681766175826586736352763287a185a163875286826586738573827381736352763287a185a163a886a5a6858573527381738073a6537653635287a185a15371632052738173607287a175a1a371 box27686_13_gram698_run0_eq (box27686_13_gram698_run32_eq)

def box27686_13_gram698 : Tree 12 := .close 44 0x7152218021875286857681766175826586736352763287a185a163875286826586738573827381736352763287a185a163a886a5a6858573527381738073a6537653635287a185a15371632052738173607287a175a1a371
private theorem box27686_13_gram698_checked : box27686_13_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram696_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram698_run (by decide +kernel)

def box27686_13_gram696 : Tree 12 := .split 19 0x765360726320321021303210213032102130817387a18571537132708173217375a140717031 1 10 (55436766490183) box27686_13_gram697 box27686_13_gram698
private theorem box27686_13_gram696_checked : box27686_13_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram694_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram696_run box27686_13_gram696_left_eq box27686_13_gram696_right_eq box27686_13_gram697_checked box27686_13_gram698_checked

def box27686_13_gram694 : Tree 12 := .split 5 0x97833270983080737031 1 7 (-32215663721436) box27686_13_gram695 box27686_13_gram696
private theorem box27686_13_gram694_checked : box27686_13_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram688_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram694_run box27686_13_gram694_left_eq box27686_13_gram694_right_eq box27686_13_gram695_checked box27686_13_gram696_checked

def box27686_13_gram688 : Tree 12 := .split 1 0x87a1 3 7 (74595369451563) box27686_13_gram689 box27686_13_gram694
private theorem box27686_13_gram688_checked : box27686_13_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram680_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram688_run box27686_13_gram688_left_eq box27686_13_gram688_right_eq box27686_13_gram689_checked box27686_13_gram694_checked

def box27686_13_gram680 : Tree 12 := .split 1 0x7031 1 10 (43826215105809) box27686_13_gram681 box27686_13_gram688
private theorem box27686_13_gram680_checked : box27686_13_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram678_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram680_run box27686_13_gram680_left_eq box27686_13_gram680_right_eq box27686_13_gram681_checked box27686_13_gram688_checked

def box27686_13_gram678 : Tree 12 := .split 0 0x0 1 7 (-43826215105810) box27686_13_gram679 box27686_13_gram680
theorem box27686_13_gram678_checked : box27686_13_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram677_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram678_run box27686_13_gram678_left_eq box27686_13_gram678_right_eq box27686_13_gram679_checked box27686_13_gram680_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
