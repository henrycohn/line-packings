module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30314_12_start : Option (Grid 12) := box30314_12_startRows.map Grid.ofRows
private theorem box30314_12_start_eq : (some (angleStart row30314Pattern row30314Cuts (208221114021707, 208590549928640))) = box30314_12_start := by decide +kernel

private def box30314_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_start.bind (run row30314Orientation.signs 3 0x86b5659254a1))).map Grid.toRows)
private def box30314_12_gram0_run0 : Option (Grid 12) := box30314_12_gram0_run0Rows.map Grid.ofRows
private theorem box30314_12_gram0_run0_eq : (box30314_12_start.bind (run row30314Orientation.signs 3 0x86b5659254a1)) = box30314_12_gram0_run0 := by decide +kernel

private theorem box30314_12_gram0_run : box30314_12_start.bind (run row30314Orientation.signs 3 0x86b5659254a1) = box30314_12_gram0_run0 :=
  box30314_12_gram0_run0_eq

private def box30314_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram0_run0 0 0 8 9 (113718984572452) false).map Grid.toRows)
private def box30314_12_gram0_left : Option (Grid 12) := box30314_12_gram0_leftRows.map Grid.ofRows
private theorem box30314_12_gram0_left_eq : splitChild? row30314Orientation.signs box30314_12_gram0_run0 0 0 8 9 (113718984572452) false = box30314_12_gram0_left := by decide +kernel

private def box30314_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram0_run0 0 0 8 9 (113718984572452) true).map Grid.toRows)
private def box30314_12_gram0_right : Option (Grid 12) := box30314_12_gram0_rightRows.map Grid.ofRows
private theorem box30314_12_gram0_right_eq : splitChild? row30314Orientation.signs box30314_12_gram0_run0 0 0 8 9 (113718984572452) true = box30314_12_gram0_right := by decide +kernel

private def box30314_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram0_left.bind (run row30314Orientation.signs 2 0x64b8b498))).map Grid.toRows)
private def box30314_12_gram1_run0 : Option (Grid 12) := box30314_12_gram1_run0Rows.map Grid.ofRows
private theorem box30314_12_gram1_run0_eq : (box30314_12_gram0_left.bind (run row30314Orientation.signs 2 0x64b8b498)) = box30314_12_gram1_run0 := by decide +kernel

private theorem box30314_12_gram1_run : box30314_12_gram0_left.bind (run row30314Orientation.signs 2 0x64b8b498) = box30314_12_gram1_run0 :=
  box30314_12_gram1_run0_eq

private def box30314_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram1_run0 0 0 9 10 (115751212583107) false).map Grid.toRows)
private def box30314_12_gram1_left : Option (Grid 12) := box30314_12_gram1_leftRows.map Grid.ofRows
private theorem box30314_12_gram1_left_eq : splitChild? row30314Orientation.signs box30314_12_gram1_run0 0 0 9 10 (115751212583107) false = box30314_12_gram1_left := by decide +kernel

private def box30314_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram1_run0 0 0 9 10 (115751212583107) true).map Grid.toRows)
private def box30314_12_gram1_right : Option (Grid 12) := box30314_12_gram1_rightRows.map Grid.ofRows
private theorem box30314_12_gram1_right_eq : splitChild? row30314Orientation.signs box30314_12_gram1_run0 0 0 9 10 (115751212583107) true = box30314_12_gram1_right := by decide +kernel

private def box30314_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295))).map Grid.toRows)
private def box30314_12_gram2_run0 : Option (Grid 12) := box30314_12_gram2_run0Rows.map Grid.ofRows
private theorem box30314_12_gram2_run0_eq : (box30314_12_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295)) = box30314_12_gram2_run0 := by decide +kernel

private theorem box30314_12_gram2_run : box30314_12_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295) = box30314_12_gram2_run0 :=
  box30314_12_gram2_run0_eq

private def box30314_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram2_run0 0 0 8 9 (70153573028455) false).map Grid.toRows)
private def box30314_12_gram2_left : Option (Grid 12) := box30314_12_gram2_leftRows.map Grid.ofRows
private theorem box30314_12_gram2_left_eq : splitChild? row30314Orientation.signs box30314_12_gram2_run0 0 0 8 9 (70153573028455) false = box30314_12_gram2_left := by decide +kernel

private def box30314_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram2_run0 0 0 8 9 (70153573028455) true).map Grid.toRows)
private def box30314_12_gram2_right : Option (Grid 12) := box30314_12_gram2_rightRows.map Grid.ofRows
private theorem box30314_12_gram2_right_eq : splitChild? row30314Orientation.signs box30314_12_gram2_run0 0 0 8 9 (70153573028455) true = box30314_12_gram2_right := by decide +kernel

private def box30314_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram2_left.bind (run row30314Orientation.signs 3 0xb49898b4b498))).map Grid.toRows)
private def box30314_12_gram3_run0 : Option (Grid 12) := box30314_12_gram3_run0Rows.map Grid.ofRows
private theorem box30314_12_gram3_run0_eq : (box30314_12_gram2_left.bind (run row30314Orientation.signs 3 0xb49898b4b498)) = box30314_12_gram3_run0 := by decide +kernel

private theorem box30314_12_gram3_run : box30314_12_gram2_left.bind (run row30314Orientation.signs 3 0xb49898b4b498) = box30314_12_gram3_run0 :=
  box30314_12_gram3_run0_eq

def box30314_12_gram3 : Tree 12 := .close 3 0xb49898b4b498
private theorem box30314_12_gram3_checked : box30314_12_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_12_gram3_run (by decide +kernel)

private def box30314_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram2_right.bind (run row30314Orientation.signs 1 0x8194))).map Grid.toRows)
private def box30314_12_gram4_run0 : Option (Grid 12) := box30314_12_gram4_run0Rows.map Grid.ofRows
private theorem box30314_12_gram4_run0_eq : (box30314_12_gram2_right.bind (run row30314Orientation.signs 1 0x8194)) = box30314_12_gram4_run0 := by decide +kernel

private theorem box30314_12_gram4_run : box30314_12_gram2_right.bind (run row30314Orientation.signs 1 0x8194) = box30314_12_gram4_run0 :=
  box30314_12_gram4_run0_eq

private def box30314_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram4_run0 0 0 9 10 (73201915044437) false).map Grid.toRows)
private def box30314_12_gram4_left : Option (Grid 12) := box30314_12_gram4_leftRows.map Grid.ofRows
private theorem box30314_12_gram4_left_eq : splitChild? row30314Orientation.signs box30314_12_gram4_run0 0 0 9 10 (73201915044437) false = box30314_12_gram4_left := by decide +kernel

private def box30314_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram4_run0 0 0 9 10 (73201915044437) true).map Grid.toRows)
private def box30314_12_gram4_right : Option (Grid 12) := box30314_12_gram4_rightRows.map Grid.ofRows
private theorem box30314_12_gram4_right_eq : splitChild? row30314Orientation.signs box30314_12_gram4_run0 0 0 9 10 (73201915044437) true = box30314_12_gram4_right := by decide +kernel

private def box30314_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram4_left.bind (run row30314Orientation.signs 11 0xa981984181a991a8a195a975819475a981a991a591a4))).map Grid.toRows)
private def box30314_12_gram5_run0 : Option (Grid 12) := box30314_12_gram5_run0Rows.map Grid.ofRows
private theorem box30314_12_gram5_run0_eq : (box30314_12_gram4_left.bind (run row30314Orientation.signs 11 0xa981984181a991a8a195a975819475a981a991a591a4)) = box30314_12_gram5_run0 := by decide +kernel

private theorem box30314_12_gram5_run : box30314_12_gram4_left.bind (run row30314Orientation.signs 11 0xa981984181a991a8a195a975819475a981a991a591a4) = box30314_12_gram5_run0 :=
  box30314_12_gram5_run0_eq

def box30314_12_gram5 : Tree 12 := .close 11 0xa981984181a991a8a195a975819475a981a991a591a4
private theorem box30314_12_gram5_checked : box30314_12_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_12_gram5_run (by decide +kernel)

private def box30314_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram4_right.bind (run row30314Orientation.signs 10 0x42a664b853a782a642b986a975a964a9a398b296))).map Grid.toRows)
private def box30314_12_gram6_run0 : Option (Grid 12) := box30314_12_gram6_run0Rows.map Grid.ofRows
private theorem box30314_12_gram6_run0_eq : (box30314_12_gram4_right.bind (run row30314Orientation.signs 10 0x42a664b853a782a642b986a975a964a9a398b296)) = box30314_12_gram6_run0 := by decide +kernel

private theorem box30314_12_gram6_run : box30314_12_gram4_right.bind (run row30314Orientation.signs 10 0x42a664b853a782a642b986a975a964a9a398b296) = box30314_12_gram6_run0 :=
  box30314_12_gram6_run0_eq

private def box30314_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram6_run0 0 0 8 9 (91936278800453) false).map Grid.toRows)
private def box30314_12_gram6_left : Option (Grid 12) := box30314_12_gram6_leftRows.map Grid.ofRows
private theorem box30314_12_gram6_left_eq : splitChild? row30314Orientation.signs box30314_12_gram6_run0 0 0 8 9 (91936278800453) false = box30314_12_gram6_left := by decide +kernel

private def box30314_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram6_run0 0 0 8 9 (91936278800453) true).map Grid.toRows)
private def box30314_12_gram6_right : Option (Grid 12) := box30314_12_gram6_rightRows.map Grid.ofRows
private theorem box30314_12_gram6_right_eq : splitChild? row30314Orientation.signs box30314_12_gram6_run0 0 0 8 9 (91936278800453) true = box30314_12_gram6_right := by decide +kernel

private def box30314_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram6_left.bind (run row30314Orientation.signs 4 0x54b8b49853982198))).map Grid.toRows)
private def box30314_12_gram7_run0 : Option (Grid 12) := box30314_12_gram7_run0Rows.map Grid.ofRows
private theorem box30314_12_gram7_run0_eq : (box30314_12_gram6_left.bind (run row30314Orientation.signs 4 0x54b8b49853982198)) = box30314_12_gram7_run0 := by decide +kernel

private theorem box30314_12_gram7_run : box30314_12_gram6_left.bind (run row30314Orientation.signs 4 0x54b8b49853982198) = box30314_12_gram7_run0 :=
  box30314_12_gram7_run0_eq

private def box30314_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram7_run0 0 0 9 10 (94476563813772) false).map Grid.toRows)
private def box30314_12_gram7_left : Option (Grid 12) := box30314_12_gram7_leftRows.map Grid.ofRows
private theorem box30314_12_gram7_left_eq : splitChild? row30314Orientation.signs box30314_12_gram7_run0 0 0 9 10 (94476563813772) false = box30314_12_gram7_left := by decide +kernel

private def box30314_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram7_run0 0 0 9 10 (94476563813772) true).map Grid.toRows)
private def box30314_12_gram7_right : Option (Grid 12) := box30314_12_gram7_rightRows.map Grid.ofRows
private theorem box30314_12_gram7_right_eq : splitChild? row30314Orientation.signs box30314_12_gram7_run0 0 0 9 10 (94476563813772) true = box30314_12_gram7_right := by decide +kernel

private def box30314_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram7_left.bind (run row30314Orientation.signs 23 0x82b6b29696a4b2948294425154a954b842a621946472425185a954a972a9a498219882a642a672a591a5a29591a4))).map Grid.toRows)
private def box30314_12_gram8_run0 : Option (Grid 12) := box30314_12_gram8_run0Rows.map Grid.ofRows
private theorem box30314_12_gram8_run0_eq : (box30314_12_gram7_left.bind (run row30314Orientation.signs 23 0x82b6b29696a4b2948294425154a954b842a621946472425185a954a972a9a498219882a642a672a591a5a29591a4)) = box30314_12_gram8_run0 := by decide +kernel

private theorem box30314_12_gram8_run : box30314_12_gram7_left.bind (run row30314Orientation.signs 23 0x82b6b29696a4b2948294425154a954b842a621946472425185a954a972a9a498219882a642a672a591a5a29591a4) = box30314_12_gram8_run0 :=
  box30314_12_gram8_run0_eq

def box30314_12_gram8 : Tree 12 := .close 23 0x82b6b29696a4b2948294425154a954b842a621946472425185a954a972a9a498219882a642a672a591a5a29591a4
private theorem box30314_12_gram8_checked : box30314_12_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_12_gram8_run (by decide +kernel)

private def box30314_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram7_right.bind (run row30314Orientation.signs 32 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b13254914251312032104298219882b6a19571a4b2948294b194918465b37263639281524251312032104298219882b63195b29482946194918453828152425132104298619882b63195b2948294219491848152615242513120321082b6b29482942194425142a6b29696a4219465b3425143b964b863a893a753a742a672a52194425186a975a964a954a9a398))).map Grid.toRows)
private def box30314_12_gram9_run0 : Option (Grid 12) := box30314_12_gram9_run0Rows.map Grid.ofRows
private theorem box30314_12_gram9_run0_eq : (box30314_12_gram7_right.bind (run row30314Orientation.signs 32 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b13254914251312032104298219882b6a19571a4b2948294b194918465b37263639281524251312032104298219882b63195b29482946194918453828152425132104298619882b63195b2948294219491848152615242513120321082b6b29482942194425142a6b29696a4219465b3425143b964b863a893a753a742a672a52194425186a975a964a954a9a398)) = box30314_12_gram9_run0 := by decide +kernel

private def box30314_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram9_run0.bind (run row30314Orientation.signs 32 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b13254914251312032104298219882b6a19571a4b2948294b194918465b37263639281524251312032104298219882b63195b29482946194918453828152425132104298619882b63195b2948294))).map Grid.toRows)
private def box30314_12_gram9_run32 : Option (Grid 12) := box30314_12_gram9_run32Rows.map Grid.ofRows
private theorem box30314_12_gram9_run32_eq : (box30314_12_gram9_run0.bind (run row30314Orientation.signs 32 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b13254914251312032104298219882b6a19571a4b2948294b194918465b37263639281524251312032104298219882b63195b29482946194918453828152425132104298619882b63195b2948294)) = box30314_12_gram9_run32 := by decide +kernel

private def box30314_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram9_run32.bind (run row30314Orientation.signs 32 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b132549142513120321042982198))).map Grid.toRows)
private def box30314_12_gram9_run64 : Option (Grid 12) := box30314_12_gram9_run64Rows.map Grid.ofRows
private theorem box30314_12_gram9_run64_eq : (box30314_12_gram9_run32.bind (run row30314Orientation.signs 32 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b132549142513120321042982198)) = box30314_12_gram9_run64 := by decide +kernel

private def box30314_12_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram9_run64.bind (run row30314Orientation.signs 14 0x432121303120321042b8219882b631b6b2948294b194916496b3b263))).map Grid.toRows)
private def box30314_12_gram9_run96 : Option (Grid 12) := box30314_12_gram9_run96Rows.map Grid.ofRows
private theorem box30314_12_gram9_run96_eq : (box30314_12_gram9_run64.bind (run row30314Orientation.signs 14 0x432121303120321042b8219882b631b6b2948294b194916496b3b263)) = box30314_12_gram9_run96 := by decide +kernel

private theorem box30314_12_gram9_run : box30314_12_gram7_right.bind (run row30314Orientation.signs 110 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b13254914251312032104298219882b6a19571a4b2948294b194918465b37263639281524251312032104298219882b63195b29482946194918453828152425132104298619882b63195b2948294219491848152615242513120321082b6b29482942194425142a6b29696a4219465b3425143b964b863a893a753a742a672a52194425186a975a964a954a9a398) = box30314_12_gram9_run96 :=
  run_from_eq row30314Orientation.signs 32 78 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b13254914251312032104298219882b6a19571a4b2948294b194918465b37263639281524251312032104298219882b63195b29482946194918453828152425132104298619882b63195b2948294219491848152615242513120321082b6b29482942194425142a6b29696a4219465b3425143b964b863a893a753a742a672a52194425186a975a964a954a9a398 box30314_12_gram9_run0_eq (run_from_eq row30314Orientation.signs 32 46 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b13254914251312032104298219882b6a19571a4b2948294b194918465b37263639281524251312032104298219882b63195b29482946194918453828152425132104298619882b63195b2948294 box30314_12_gram9_run32_eq (run_from_eq row30314Orientation.signs 32 14 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b132549142513120321042982198 box30314_12_gram9_run64_eq (box30314_12_gram9_run96_eq)))

def box30314_12_gram9 : Tree 12 := .close 110 0x432121303120321042b8219882b631b6b2948294b194916496b3b263438264726152653263b1425131203210219882b642a63176719561a4b294b194918465b3a293726371636392647281526152b13254914251312032104298219882b6a19571a4b2948294b194918465b37263639281524251312032104298219882b63195b29482946194918453828152425132104298619882b63195b2948294219491848152615242513120321082b6b29482942194425142a6b29696a4219465b3425143b964b863a893a753a742a672a52194425186a975a964a954a9a398
private theorem box30314_12_gram9_checked : box30314_12_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30314_12_gram9_run (by decide +kernel)

def box30314_12_gram7 : Tree 12 := .split 4 0x54b8b49853982198 9 10 (94476563813772) box30314_12_gram8 box30314_12_gram9
private theorem box30314_12_gram7_checked : box30314_12_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_12_gram7_run box30314_12_gram7_left_eq box30314_12_gram7_right_eq box30314_12_gram8_checked box30314_12_gram9_checked

private def box30314_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram6_right.bind (run row30314Orientation.signs 32 0x6152653232b165a132913120321061b831a82185b19491848152b13282513120321031a8b298619882b6b185b2949184815261528251425131203210218582942194425142a6b2962194425196b864b863a893a782a642a686a964b854b831a8b498a398219882958194))).map Grid.toRows)
private def box30314_12_gram10_run0 : Option (Grid 12) := box30314_12_gram10_run0Rows.map Grid.ofRows
private theorem box30314_12_gram10_run0_eq : (box30314_12_gram6_right.bind (run row30314Orientation.signs 32 0x6152653232b165a132913120321061b831a82185b19491848152b13282513120321031a8b298619882b6b185b2949184815261528251425131203210218582942194425142a6b2962194425196b864b863a893a782a642a686a964b854b831a8b498a398219882958194)) = box30314_12_gram10_run0 := by decide +kernel

private def box30314_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram10_run0.bind (run row30314Orientation.signs 21 0x6152653232b165a132913120321061b831a82185b19491848152b13282513120321031a8b298619882b6))).map Grid.toRows)
private def box30314_12_gram10_run32 : Option (Grid 12) := box30314_12_gram10_run32Rows.map Grid.ofRows
private theorem box30314_12_gram10_run32_eq : (box30314_12_gram10_run0.bind (run row30314Orientation.signs 21 0x6152653232b165a132913120321061b831a82185b19491848152b13282513120321031a8b298619882b6)) = box30314_12_gram10_run32 := by decide +kernel

private theorem box30314_12_gram10_run : box30314_12_gram6_right.bind (run row30314Orientation.signs 53 0x6152653232b165a132913120321061b831a82185b19491848152b13282513120321031a8b298619882b6b185b2949184815261528251425131203210218582942194425142a6b2962194425196b864b863a893a782a642a686a964b854b831a8b498a398219882958194) = box30314_12_gram10_run32 :=
  run_from_eq row30314Orientation.signs 32 21 0x6152653232b165a132913120321061b831a82185b19491848152b13282513120321031a8b298619882b6b185b2949184815261528251425131203210218582942194425142a6b2962194425196b864b863a893a782a642a686a964b854b831a8b498a398219882958194 box30314_12_gram10_run0_eq (box30314_12_gram10_run32_eq)

def box30314_12_gram10 : Tree 12 := .close 53 0x6152653232b165a132913120321061b831a82185b19491848152b13282513120321031a8b298619882b6b185b2949184815261528251425131203210218582942194425142a6b2962194425196b864b863a893a782a642a686a964b854b831a8b498a398219882958194
private theorem box30314_12_gram10_checked : box30314_12_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_12_gram10_run (by decide +kernel)

def box30314_12_gram6 : Tree 12 := .split 10 0x42a664b853a782a642b986a975a964a9a398b296 8 9 (91936278800453) box30314_12_gram7 box30314_12_gram10
private theorem box30314_12_gram6_checked : box30314_12_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_12_gram6_run box30314_12_gram6_left_eq box30314_12_gram6_right_eq box30314_12_gram7_checked box30314_12_gram10_checked

def box30314_12_gram4 : Tree 12 := .split 1 0x8194 9 10 (73201915044437) box30314_12_gram5 box30314_12_gram6
private theorem box30314_12_gram4_checked : box30314_12_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_12_gram4_run box30314_12_gram4_left_eq box30314_12_gram4_right_eq box30314_12_gram5_checked box30314_12_gram6_checked

def box30314_12_gram2 : Tree 12 := .split 2 0x91a5a295 8 9 (70153573028455) box30314_12_gram3 box30314_12_gram4
private theorem box30314_12_gram2_checked : box30314_12_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_12_gram2_run box30314_12_gram2_left_eq box30314_12_gram2_right_eq box30314_12_gram3_checked box30314_12_gram4_checked

private def box30314_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram1_right.bind (run row30314Orientation.signs 15 0x549275a942a6a29696a4a96464b882a642b986a964a9a397a29696a491a4))).map Grid.toRows)
private def box30314_12_gram11_run0 : Option (Grid 12) := box30314_12_gram11_run0Rows.map Grid.ofRows
private theorem box30314_12_gram11_run0_eq : (box30314_12_gram1_right.bind (run row30314Orientation.signs 15 0x549275a942a6a29696a4a96464b882a642b986a964a9a397a29696a491a4)) = box30314_12_gram11_run0 := by decide +kernel

private theorem box30314_12_gram11_run : box30314_12_gram1_right.bind (run row30314Orientation.signs 15 0x549275a942a6a29696a4a96464b882a642b986a964a9a397a29696a491a4) = box30314_12_gram11_run0 :=
  box30314_12_gram11_run0_eq

private def box30314_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram11_run0 0 0 8 9 (70153573028455) false).map Grid.toRows)
private def box30314_12_gram11_left : Option (Grid 12) := box30314_12_gram11_leftRows.map Grid.ofRows
private theorem box30314_12_gram11_left_eq : splitChild? row30314Orientation.signs box30314_12_gram11_run0 0 0 8 9 (70153573028455) false = box30314_12_gram11_left := by decide +kernel

private def box30314_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram11_run0 0 0 8 9 (70153573028455) true).map Grid.toRows)
private def box30314_12_gram11_right : Option (Grid 12) := box30314_12_gram11_rightRows.map Grid.ofRows
private theorem box30314_12_gram11_right_eq : splitChild? row30314Orientation.signs box30314_12_gram11_run0 0 0 8 9 (70153573028455) true = box30314_12_gram11_right := by decide +kernel

private def box30314_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram11_left.bind (run row30314Orientation.signs 3 0xb49898b4b498))).map Grid.toRows)
private def box30314_12_gram12_run0 : Option (Grid 12) := box30314_12_gram12_run0Rows.map Grid.ofRows
private theorem box30314_12_gram12_run0_eq : (box30314_12_gram11_left.bind (run row30314Orientation.signs 3 0xb49898b4b498)) = box30314_12_gram12_run0 := by decide +kernel

private theorem box30314_12_gram12_run : box30314_12_gram11_left.bind (run row30314Orientation.signs 3 0xb49898b4b498) = box30314_12_gram12_run0 :=
  box30314_12_gram12_run0_eq

def box30314_12_gram12 : Tree 12 := .close 3 0xb49898b4b498
private theorem box30314_12_gram12_checked : box30314_12_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_12_gram12_run (by decide +kernel)

private def box30314_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram11_right.bind (run row30314Orientation.signs 23 0x213021a6a2963296319596a46194615253a965b864b863a893a753a72194425186a9a39853982198829682958194))).map Grid.toRows)
private def box30314_12_gram13_run0 : Option (Grid 12) := box30314_12_gram13_run0Rows.map Grid.ofRows
private theorem box30314_12_gram13_run0_eq : (box30314_12_gram11_right.bind (run row30314Orientation.signs 23 0x213021a6a2963296319596a46194615253a965b864b863a893a753a72194425186a9a39853982198829682958194)) = box30314_12_gram13_run0 := by decide +kernel

private theorem box30314_12_gram13_run : box30314_12_gram11_right.bind (run row30314Orientation.signs 23 0x213021a6a2963296319596a46194615253a965b864b863a893a753a72194425186a9a39853982198829682958194) = box30314_12_gram13_run0 :=
  box30314_12_gram13_run0_eq

def box30314_12_gram13 : Tree 12 := .close 23 0x213021a6a2963296319596a46194615253a965b864b863a893a753a72194425186a9a39853982198829682958194
private theorem box30314_12_gram13_checked : box30314_12_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_12_gram13_run (by decide +kernel)

def box30314_12_gram11 : Tree 12 := .split 15 0x549275a942a6a29696a4a96464b882a642b986a964a9a397a29696a491a4 8 9 (70153573028455) box30314_12_gram12 box30314_12_gram13
private theorem box30314_12_gram11_checked : box30314_12_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_12_gram11_run box30314_12_gram11_left_eq box30314_12_gram11_right_eq box30314_12_gram12_checked box30314_12_gram13_checked

def box30314_12_gram1 : Tree 12 := .split 2 0x64b8b498 9 10 (115751212583107) box30314_12_gram2 box30314_12_gram11
private theorem box30314_12_gram1_checked : box30314_12_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_12_gram1_run box30314_12_gram1_left_eq box30314_12_gram1_right_eq box30314_12_gram2_checked box30314_12_gram11_checked

private def box30314_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram0_right.bind (run row30314Orientation.signs 15 0x829364b831a8b49893858194985353a7719586a97598a398539882959185))).map Grid.toRows)
private def box30314_12_gram14_run0 : Option (Grid 12) := box30314_12_gram14_run0Rows.map Grid.ofRows
private theorem box30314_12_gram14_run0_eq : (box30314_12_gram0_right.bind (run row30314Orientation.signs 15 0x829364b831a8b49893858194985353a7719586a97598a398539882959185)) = box30314_12_gram14_run0 := by decide +kernel

private theorem box30314_12_gram14_run : box30314_12_gram0_right.bind (run row30314Orientation.signs 15 0x829364b831a8b49893858194985353a7719586a97598a398539882959185) = box30314_12_gram14_run0 :=
  box30314_12_gram14_run0_eq

private def box30314_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram14_run0 0 0 9 10 (81995220788383) false).map Grid.toRows)
private def box30314_12_gram14_left : Option (Grid 12) := box30314_12_gram14_leftRows.map Grid.ofRows
private theorem box30314_12_gram14_left_eq : splitChild? row30314Orientation.signs box30314_12_gram14_run0 0 0 9 10 (81995220788383) false = box30314_12_gram14_left := by decide +kernel

private def box30314_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_12_gram14_run0 0 0 9 10 (81995220788383) true).map Grid.toRows)
private def box30314_12_gram14_right : Option (Grid 12) := box30314_12_gram14_rightRows.map Grid.ofRows
private theorem box30314_12_gram14_right_eq : splitChild? row30314Orientation.signs box30314_12_gram14_run0 0 0 9 10 (81995220788383) true = box30314_12_gram14_right := by decide +kernel

private def box30314_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram14_left.bind (run row30314Orientation.signs 6 0x91848152825121a991a591a4))).map Grid.toRows)
private def box30314_12_gram15_run0 : Option (Grid 12) := box30314_12_gram15_run0Rows.map Grid.ofRows
private theorem box30314_12_gram15_run0_eq : (box30314_12_gram14_left.bind (run row30314Orientation.signs 6 0x91848152825121a991a591a4)) = box30314_12_gram15_run0 := by decide +kernel

private theorem box30314_12_gram15_run : box30314_12_gram14_left.bind (run row30314Orientation.signs 6 0x91848152825121a991a591a4) = box30314_12_gram15_run0 :=
  box30314_12_gram15_run0_eq

def box30314_12_gram15 : Tree 12 := .close 6 0x91848152825121a991a591a4
private theorem box30314_12_gram15_checked : box30314_12_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_12_gram15_run (by decide +kernel)

private def box30314_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_12_gram14_right.bind (run row30314Orientation.signs 23 0x61526532321053a963a861a893a7a987658761872187827672a5a295319571857184618487a375a3a98386a9a398))).map Grid.toRows)
private def box30314_12_gram16_run0 : Option (Grid 12) := box30314_12_gram16_run0Rows.map Grid.ofRows
private theorem box30314_12_gram16_run0_eq : (box30314_12_gram14_right.bind (run row30314Orientation.signs 23 0x61526532321053a963a861a893a7a987658761872187827672a5a295319571857184618487a375a3a98386a9a398)) = box30314_12_gram16_run0 := by decide +kernel

private theorem box30314_12_gram16_run : box30314_12_gram14_right.bind (run row30314Orientation.signs 23 0x61526532321053a963a861a893a7a987658761872187827672a5a295319571857184618487a375a3a98386a9a398) = box30314_12_gram16_run0 :=
  box30314_12_gram16_run0_eq

def box30314_12_gram16 : Tree 12 := .close 23 0x61526532321053a963a861a893a7a987658761872187827672a5a295319571857184618487a375a3a98386a9a398
private theorem box30314_12_gram16_checked : box30314_12_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_12_gram16_run (by decide +kernel)

def box30314_12_gram14 : Tree 12 := .split 15 0x829364b831a8b49893858194985353a7719586a97598a398539882959185 9 10 (81995220788383) box30314_12_gram15 box30314_12_gram16
private theorem box30314_12_gram14_checked : box30314_12_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_12_gram14_run box30314_12_gram14_left_eq box30314_12_gram14_right_eq box30314_12_gram15_checked box30314_12_gram16_checked

def box30314_12_gram0 : Tree 12 := .split 3 0x86b5659254a1 8 9 (113718984572452) box30314_12_gram1 box30314_12_gram14
private theorem box30314_12_gram0_checked : box30314_12_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_12_start = true :=
  Tree.checkToFrom_split_eq box30314_12_gram0_run box30314_12_gram0_left_eq box30314_12_gram0_right_eq box30314_12_gram1_checked box30314_12_gram14_checked

def box30314_12 : CoherenceTree 12 := .box box30314_12_gram0

theorem box30314_12_checked : box30314_12.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30314_12_gram0)
    box30314_12_start_eq box30314_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
