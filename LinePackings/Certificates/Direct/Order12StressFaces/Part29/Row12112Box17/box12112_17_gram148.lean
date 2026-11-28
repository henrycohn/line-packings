module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_17_gram148_run : box12112_17_gram147_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram147_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram147_left

private def box12112_17_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram147_left 0 0 2 3 (47652106818755) false).map Grid.toRows)
private def box12112_17_gram148_left : Option (Grid 12) := box12112_17_gram148_leftRows.map Grid.ofRows
private theorem box12112_17_gram148_left_eq : splitChild? row12112Orientation.signs box12112_17_gram147_left 0 0 2 3 (47652106818755) false = box12112_17_gram148_left := by decide +kernel

private def box12112_17_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram147_left 0 0 2 3 (47652106818755) true).map Grid.toRows)
private def box12112_17_gram148_right : Option (Grid 12) := box12112_17_gram148_rightRows.map Grid.ofRows
private theorem box12112_17_gram148_right_eq : splitChild? row12112Orientation.signs box12112_17_gram147_left 0 0 2 3 (47652106818755) true = box12112_17_gram148_right := by decide +kernel

private def box12112_17_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram148_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_17_gram149_run0 : Option (Grid 12) := box12112_17_gram149_run0Rows.map Grid.ofRows
private theorem box12112_17_gram149_run0_eq : (box12112_17_gram148_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_17_gram149_run0 := by decide +kernel

private theorem box12112_17_gram149_run : box12112_17_gram148_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_17_gram149_run0 :=
  box12112_17_gram149_run0_eq

private def box12112_17_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram149_run0 0 0 3 6 (-7504690975634) false).map Grid.toRows)
private def box12112_17_gram149_left : Option (Grid 12) := box12112_17_gram149_leftRows.map Grid.ofRows
private theorem box12112_17_gram149_left_eq : splitChild? row12112Orientation.signs box12112_17_gram149_run0 0 0 3 6 (-7504690975634) false = box12112_17_gram149_left := by decide +kernel

private def box12112_17_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram149_run0 0 0 3 6 (-7504690975634) true).map Grid.toRows)
private def box12112_17_gram149_right : Option (Grid 12) := box12112_17_gram149_rightRows.map Grid.ofRows
private theorem box12112_17_gram149_right_eq : splitChild? row12112Orientation.signs box12112_17_gram149_run0 0 0 3 6 (-7504690975634) true = box12112_17_gram149_right := by decide +kernel

private def box12112_17_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram149_left.bind (run row12112Orientation.signs 6 0x867375635162763265326132))).map Grid.toRows)
private def box12112_17_gram150_run0 : Option (Grid 12) := box12112_17_gram150_run0Rows.map Grid.ofRows
private theorem box12112_17_gram150_run0_eq : (box12112_17_gram149_left.bind (run row12112Orientation.signs 6 0x867375635162763265326132)) = box12112_17_gram150_run0 := by decide +kernel

private theorem box12112_17_gram150_run : box12112_17_gram149_left.bind (run row12112Orientation.signs 6 0x867375635162763265326132) = box12112_17_gram150_run0 :=
  box12112_17_gram150_run0_eq

private def box12112_17_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram150_run0 0 0 2 8 (-184070452786756) false).map Grid.toRows)
private def box12112_17_gram150_left : Option (Grid 12) := box12112_17_gram150_leftRows.map Grid.ofRows
private theorem box12112_17_gram150_left_eq : splitChild? row12112Orientation.signs box12112_17_gram150_run0 0 0 2 8 (-184070452786756) false = box12112_17_gram150_left := by decide +kernel

private def box12112_17_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram150_run0 0 0 2 8 (-184070452786756) true).map Grid.toRows)
private def box12112_17_gram150_right : Option (Grid 12) := box12112_17_gram150_rightRows.map Grid.ofRows
private theorem box12112_17_gram150_right_eq : splitChild? row12112Orientation.signs box12112_17_gram150_run0 0 0 2 8 (-184070452786756) true = box12112_17_gram150_right := by decide +kernel

private def box12112_17_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram150_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_17_gram151_run0 : Option (Grid 12) := box12112_17_gram151_run0Rows.map Grid.ofRows
private theorem box12112_17_gram151_run0_eq : (box12112_17_gram150_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_17_gram151_run0 := by decide +kernel

private theorem box12112_17_gram151_run : box12112_17_gram150_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_17_gram151_run0 :=
  box12112_17_gram151_run0_eq

def box12112_17_gram151 : Tree 12 := .close 1 0x8120
private theorem box12112_17_gram151_checked : box12112_17_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram150_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram151_run (by decide +kernel)

private def box12112_17_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram150_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_17_gram152_run0 : Option (Grid 12) := box12112_17_gram152_run0Rows.map Grid.ofRows
private theorem box12112_17_gram152_run0_eq : (box12112_17_gram150_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_17_gram152_run0 := by decide +kernel

private theorem box12112_17_gram152_run : box12112_17_gram150_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_17_gram152_run0 :=
  box12112_17_gram152_run0_eq

private def box12112_17_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram152_run0 0 0 2 3 (35213042503222) false).map Grid.toRows)
private def box12112_17_gram152_left : Option (Grid 12) := box12112_17_gram152_leftRows.map Grid.ofRows
private theorem box12112_17_gram152_left_eq : splitChild? row12112Orientation.signs box12112_17_gram152_run0 0 0 2 3 (35213042503222) false = box12112_17_gram152_left := by decide +kernel

private def box12112_17_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram152_run0 0 0 2 3 (35213042503222) true).map Grid.toRows)
private def box12112_17_gram152_right : Option (Grid 12) := box12112_17_gram152_rightRows.map Grid.ofRows
private theorem box12112_17_gram152_right_eq : splitChild? row12112Orientation.signs box12112_17_gram152_run0 0 0 2 3 (35213042503222) true = box12112_17_gram152_right := by decide +kernel

private def box12112_17_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram152_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_17_gram153_run0 : Option (Grid 12) := box12112_17_gram153_run0Rows.map Grid.ofRows
private theorem box12112_17_gram153_run0_eq : (box12112_17_gram152_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_17_gram153_run0 := by decide +kernel

private theorem box12112_17_gram153_run : box12112_17_gram152_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_17_gram153_run0 :=
  box12112_17_gram153_run0_eq

private def box12112_17_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram153_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram153_left : Option (Grid 12) := box12112_17_gram153_leftRows.map Grid.ofRows
private theorem box12112_17_gram153_left_eq : splitChild? row12112Orientation.signs box12112_17_gram153_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram153_left := by decide +kernel

private def box12112_17_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram153_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram153_right : Option (Grid 12) := box12112_17_gram153_rightRows.map Grid.ofRows
private theorem box12112_17_gram153_right_eq : splitChild? row12112Orientation.signs box12112_17_gram153_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram153_right := by decide +kernel

private def box12112_17_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram153_left.bind (run row12112Orientation.signs 2 0x86326132))).map Grid.toRows)
private def box12112_17_gram154_run0 : Option (Grid 12) := box12112_17_gram154_run0Rows.map Grid.ofRows
private theorem box12112_17_gram154_run0_eq : (box12112_17_gram153_left.bind (run row12112Orientation.signs 2 0x86326132)) = box12112_17_gram154_run0 := by decide +kernel

private theorem box12112_17_gram154_run : box12112_17_gram153_left.bind (run row12112Orientation.signs 2 0x86326132) = box12112_17_gram154_run0 :=
  box12112_17_gram154_run0_eq

private def box12112_17_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram154_run0 0 0 2 8 (-172549276029680) false).map Grid.toRows)
private def box12112_17_gram154_left : Option (Grid 12) := box12112_17_gram154_leftRows.map Grid.ofRows
private theorem box12112_17_gram154_left_eq : splitChild? row12112Orientation.signs box12112_17_gram154_run0 0 0 2 8 (-172549276029680) false = box12112_17_gram154_left := by decide +kernel

private def box12112_17_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram154_run0 0 0 2 8 (-172549276029680) true).map Grid.toRows)
private def box12112_17_gram154_right : Option (Grid 12) := box12112_17_gram154_rightRows.map Grid.ofRows
private theorem box12112_17_gram154_right_eq : splitChild? row12112Orientation.signs box12112_17_gram154_run0 0 0 2 8 (-172549276029680) true = box12112_17_gram154_right := by decide +kernel

private def box12112_17_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram154_left.bind (run row12112Orientation.signs 32 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321849071802130421032104398a3b761978196928691767695a785a2857285a8759365a1947283516321638653958253827082b372a17290627532653281327132703260328491439192719071976190316031328061972197719692769176a785a28592857285a875936576837583728371837083958253829172863281328032))).map Grid.toRows)
private def box12112_17_gram155_run0 : Option (Grid 12) := box12112_17_gram155_run0Rows.map Grid.ofRows
private theorem box12112_17_gram155_run0_eq : (box12112_17_gram154_left.bind (run row12112Orientation.signs 32 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321849071802130421032104398a3b761978196928691767695a785a2857285a8759365a1947283516321638653958253827082b372a17290627532653281327132703260328491439192719071976190316031328061972197719692769176a785a28592857285a875936576837583728371837083958253829172863281328032)) = box12112_17_gram155_run0 := by decide +kernel

private def box12112_17_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram155_run0.bind (run row12112Orientation.signs 32 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321849071802130421032104398a3b761978196928691767695a785a2857285a8759365a1947283516321638653958253827082b372a17290627532653281327132))).map Grid.toRows)
private def box12112_17_gram155_run32 : Option (Grid 12) := box12112_17_gram155_run32Rows.map Grid.ofRows
private theorem box12112_17_gram155_run32_eq : (box12112_17_gram155_run0.bind (run row12112Orientation.signs 32 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321849071802130421032104398a3b761978196928691767695a785a2857285a8759365a1947283516321638653958253827082b372a17290627532653281327132)) = box12112_17_gram155_run32 := by decide +kernel

private def box12112_17_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram155_run32.bind (run row12112Orientation.signs 20 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321))).map Grid.toRows)
private def box12112_17_gram155_run64 : Option (Grid 12) := box12112_17_gram155_run64Rows.map Grid.ofRows
private theorem box12112_17_gram155_run64_eq : (box12112_17_gram155_run32.bind (run row12112Orientation.signs 20 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321)) = box12112_17_gram155_run64 := by decide +kernel

private theorem box12112_17_gram155_run : box12112_17_gram154_left.bind (run row12112Orientation.signs 84 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321849071802130421032104398a3b761978196928691767695a785a2857285a8759365a1947283516321638653958253827082b372a17290627532653281327132703260328491439192719071976190316031328061972197719692769176a785a28592857285a875936576837583728371837083958253829172863281328032) = box12112_17_gram155_run64 :=
  run_from_eq row12112Orientation.signs 32 52 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321849071802130421032104398a3b761978196928691767695a785a2857285a8759365a1947283516321638653958253827082b372a17290627532653281327132703260328491439192719071976190316031328061972197719692769176a785a28592857285a875936576837583728371837083958253829172863281328032 box12112_17_gram155_run0_eq (run_from_eq row12112Orientation.signs 32 20 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321849071802130421032104398a3b761978196928691767695a785a2857285a8759365a1947283516321638653958253827082b372a17290627532653281327132 box12112_17_gram155_run32_eq (box12112_17_gram155_run64_eq))

def box12112_17_gram155 : Tree 12 := .close 84 0xa1949184a9649183a6535382a972a372a1726532813271328491648192719761a251a341a7214321849071802130421032104398a3b761978196928691767695a785a2857285a8759365a1947283516321638653958253827082b372a17290627532653281327132703260328491439192719071976190316031328061972197719692769176a785a28592857285a875936576837583728371837083958253829172863281328032
private theorem box12112_17_gram155_checked : box12112_17_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram154_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram155_run (by decide +kernel)

private def box12112_17_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram154_right.bind (run row12112Orientation.signs 3 0x917292865082))).map Grid.toRows)
private def box12112_17_gram156_run0 : Option (Grid 12) := box12112_17_gram156_run0Rows.map Grid.ofRows
private theorem box12112_17_gram156_run0_eq : (box12112_17_gram154_right.bind (run row12112Orientation.signs 3 0x917292865082)) = box12112_17_gram156_run0 := by decide +kernel

private theorem box12112_17_gram156_run : box12112_17_gram154_right.bind (run row12112Orientation.signs 3 0x917292865082) = box12112_17_gram156_run0 :=
  box12112_17_gram156_run0_eq

private def box12112_17_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram156_run0 0 0 2 3 (28993510345456) false).map Grid.toRows)
private def box12112_17_gram156_left : Option (Grid 12) := box12112_17_gram156_leftRows.map Grid.ofRows
private theorem box12112_17_gram156_left_eq : splitChild? row12112Orientation.signs box12112_17_gram156_run0 0 0 2 3 (28993510345456) false = box12112_17_gram156_left := by decide +kernel

private def box12112_17_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram156_run0 0 0 2 3 (28993510345456) true).map Grid.toRows)
private def box12112_17_gram156_right : Option (Grid 12) := box12112_17_gram156_rightRows.map Grid.ofRows
private theorem box12112_17_gram156_right_eq : splitChild? row12112Orientation.signs box12112_17_gram156_run0 0 0 2 3 (28993510345456) true = box12112_17_gram156_right := by decide +kernel

private def box12112_17_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram156_left.bind (run row12112Orientation.signs 17 0xb3769582763292717285753271327032928672857283538286527532653280322130))).map Grid.toRows)
private def box12112_17_gram157_run0 : Option (Grid 12) := box12112_17_gram157_run0Rows.map Grid.ofRows
private theorem box12112_17_gram157_run0_eq : (box12112_17_gram156_left.bind (run row12112Orientation.signs 17 0xb3769582763292717285753271327032928672857283538286527532653280322130)) = box12112_17_gram157_run0 := by decide +kernel

private theorem box12112_17_gram157_run : box12112_17_gram156_left.bind (run row12112Orientation.signs 17 0xb3769582763292717285753271327032928672857283538286527532653280322130) = box12112_17_gram157_run0 :=
  box12112_17_gram157_run0_eq

private def box12112_17_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram157_run0 0 0 3 6 (-25389482415346) false).map Grid.toRows)
private def box12112_17_gram157_left : Option (Grid 12) := box12112_17_gram157_leftRows.map Grid.ofRows
private theorem box12112_17_gram157_left_eq : splitChild? row12112Orientation.signs box12112_17_gram157_run0 0 0 3 6 (-25389482415346) false = box12112_17_gram157_left := by decide +kernel

private def box12112_17_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram157_run0 0 0 3 6 (-25389482415346) true).map Grid.toRows)
private def box12112_17_gram157_right : Option (Grid 12) := box12112_17_gram157_rightRows.map Grid.ofRows
private theorem box12112_17_gram157_right_eq : splitChild? row12112Orientation.signs box12112_17_gram157_run0 0 0 3 6 (-25389482415346) true = box12112_17_gram157_right := by decide +kernel

private def box12112_17_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram157_left.bind (run row12112Orientation.signs 32 0xb4a5b5a4b5635463b372b4324231432143985496b2634263b3726481436184904310421061979783b263b37240819365b26381639582b3729062849192719071403143986197917693659783b2638163958261979286b37691769365906576838632653261326032))).map Grid.toRows)
private def box12112_17_gram158_run0 : Option (Grid 12) := box12112_17_gram158_run0Rows.map Grid.ofRows
private theorem box12112_17_gram158_run0_eq : (box12112_17_gram157_left.bind (run row12112Orientation.signs 32 0xb4a5b5a4b5635463b372b4324231432143985496b2634263b3726481436184904310421061979783b263b37240819365b26381639582b3729062849192719071403143986197917693659783b2638163958261979286b37691769365906576838632653261326032)) = box12112_17_gram158_run0 := by decide +kernel

private def box12112_17_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram158_run0.bind (run row12112Orientation.signs 20 0xb4a5b5a4b5635463b372b4324231432143985496b2634263b3726481436184904310421061979783))).map Grid.toRows)
private def box12112_17_gram158_run32 : Option (Grid 12) := box12112_17_gram158_run32Rows.map Grid.ofRows
private theorem box12112_17_gram158_run32_eq : (box12112_17_gram158_run0.bind (run row12112Orientation.signs 20 0xb4a5b5a4b5635463b372b4324231432143985496b2634263b3726481436184904310421061979783)) = box12112_17_gram158_run32 := by decide +kernel

private theorem box12112_17_gram158_run : box12112_17_gram157_left.bind (run row12112Orientation.signs 52 0xb4a5b5a4b5635463b372b4324231432143985496b2634263b3726481436184904310421061979783b263b37240819365b26381639582b3729062849192719071403143986197917693659783b2638163958261979286b37691769365906576838632653261326032) = box12112_17_gram158_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb4a5b5a4b5635463b372b4324231432143985496b2634263b3726481436184904310421061979783b263b37240819365b26381639582b3729062849192719071403143986197917693659783b2638163958261979286b37691769365906576838632653261326032 box12112_17_gram158_run0_eq (box12112_17_gram158_run32_eq)

def box12112_17_gram158 : Tree 12 := .close 52 0xb4a5b5a4b5635463b372b4324231432143985496b2634263b3726481436184904310421061979783b263b37240819365b26381639582b3729062849192719071403143986197917693659783b2638163958261979286b37691769365906576838632653261326032
private theorem box12112_17_gram158_checked : box12112_17_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram158_run (by decide +kernel)

private def box12112_17_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram157_right.bind (run row12112Orientation.signs 32 0xa2b3a253b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285b863b563b263b16381635163b372b132a8b5b863b563b263b163b372b263b372713261977285a19497837563b263b37291767285936576837563b263506286527632653261326032))).map Grid.toRows)
private def box12112_17_gram159_run0 : Option (Grid 12) := box12112_17_gram159_run0Rows.map Grid.ofRows
private theorem box12112_17_gram159_run0_eq : (box12112_17_gram157_right.bind (run row12112Orientation.signs 32 0xa2b3a253b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285b863b563b263b16381635163b372b132a8b5b863b563b263b163b372b263b372713261977285a19497837563b263b37291767285936576837563b263506286527632653261326032)) = box12112_17_gram159_run0 := by decide +kernel

private def box12112_17_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram159_run0.bind (run row12112Orientation.signs 30 0xa2b3a253b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285b863b563b263b163))).map Grid.toRows)
private def box12112_17_gram159_run32 : Option (Grid 12) := box12112_17_gram159_run32Rows.map Grid.ofRows
private theorem box12112_17_gram159_run32_eq : (box12112_17_gram159_run0.bind (run row12112Orientation.signs 30 0xa2b3a253b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285b863b563b263b163)) = box12112_17_gram159_run32 := by decide +kernel

private theorem box12112_17_gram159_run : box12112_17_gram157_right.bind (run row12112Orientation.signs 62 0xa2b3a253b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285b863b563b263b16381635163b372b132a8b5b863b563b263b163b372b263b372713261977285a19497837563b263b37291767285936576837563b263506286527632653261326032) = box12112_17_gram159_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xa2b3a253b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285b863b563b263b16381635163b372b132a8b5b863b563b263b163b372b263b372713261977285a19497837563b263b37291767285936576837563b263506286527632653261326032 box12112_17_gram159_run0_eq (box12112_17_gram159_run32_eq)

def box12112_17_gram159 : Tree 12 := .close 62 0xa2b3a253b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285b863b563b263b16381635163b372b132a8b5b863b563b263b163b372b263b372713261977285a19497837563b263b37291767285936576837563b263506286527632653261326032
private theorem box12112_17_gram159_checked : box12112_17_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram159_run (by decide +kernel)

def box12112_17_gram157 : Tree 12 := .split 17 0xb3769582763292717285753271327032928672857283538286527532653280322130 3 6 (-25389482415346) box12112_17_gram158 box12112_17_gram159
private theorem box12112_17_gram157_checked : box12112_17_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram156_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram157_run box12112_17_gram157_left_eq box12112_17_gram157_right_eq box12112_17_gram158_checked box12112_17_gram159_checked

private def box12112_17_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram156_right.bind (run row12112Orientation.signs 11 0x61988196918393628652863265328132613292712130))).map Grid.toRows)
private def box12112_17_gram160_run0 : Option (Grid 12) := box12112_17_gram160_run0Rows.map Grid.ofRows
private theorem box12112_17_gram160_run0_eq : (box12112_17_gram156_right.bind (run row12112Orientation.signs 11 0x61988196918393628652863265328132613292712130)) = box12112_17_gram160_run0 := by decide +kernel

private theorem box12112_17_gram160_run : box12112_17_gram156_right.bind (run row12112Orientation.signs 11 0x61988196918393628652863265328132613292712130) = box12112_17_gram160_run0 :=
  box12112_17_gram160_run0_eq

def box12112_17_gram160 : Tree 12 := .close 11 0x61988196918393628652863265328132613292712130
private theorem box12112_17_gram160_checked : box12112_17_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram156_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram160_run (by decide +kernel)

def box12112_17_gram156 : Tree 12 := .split 3 0x917292865082 2 3 (28993510345456) box12112_17_gram157 box12112_17_gram160
private theorem box12112_17_gram156_checked : box12112_17_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram154_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram156_run box12112_17_gram156_left_eq box12112_17_gram156_right_eq box12112_17_gram157_checked box12112_17_gram160_checked

def box12112_17_gram154 : Tree 12 := .split 2 0x86326132 2 8 (-172549276029680) box12112_17_gram155 box12112_17_gram156
private theorem box12112_17_gram154_checked : box12112_17_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram153_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram154_run box12112_17_gram154_left_eq box12112_17_gram154_right_eq box12112_17_gram155_checked box12112_17_gram156_checked

private def box12112_17_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram153_right.bind (run row12112Orientation.signs 5 0x51635062653261326032))).map Grid.toRows)
private def box12112_17_gram161_run0 : Option (Grid 12) := box12112_17_gram161_run0Rows.map Grid.ofRows
private theorem box12112_17_gram161_run0_eq : (box12112_17_gram153_right.bind (run row12112Orientation.signs 5 0x51635062653261326032)) = box12112_17_gram161_run0 := by decide +kernel

private theorem box12112_17_gram161_run : box12112_17_gram153_right.bind (run row12112Orientation.signs 5 0x51635062653261326032) = box12112_17_gram161_run0 :=
  box12112_17_gram161_run0_eq

private def box12112_17_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram161_run0 0 0 2 8 (-172549276029680) false).map Grid.toRows)
private def box12112_17_gram161_left : Option (Grid 12) := box12112_17_gram161_leftRows.map Grid.ofRows
private theorem box12112_17_gram161_left_eq : splitChild? row12112Orientation.signs box12112_17_gram161_run0 0 0 2 8 (-172549276029680) false = box12112_17_gram161_left := by decide +kernel

private def box12112_17_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram161_run0 0 0 2 8 (-172549276029680) true).map Grid.toRows)
private def box12112_17_gram161_right : Option (Grid 12) := box12112_17_gram161_rightRows.map Grid.ofRows
private theorem box12112_17_gram161_right_eq : splitChild? row12112Orientation.signs box12112_17_gram161_run0 0 0 2 8 (-172549276029680) true = box12112_17_gram161_right := by decide +kernel

private def box12112_17_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram161_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a194b4837183b863b563b1635163b372a172713261324381a941a7218490328021308196b276a2857285a8759065a1947283a1729172763275326532b1328132713261328032849192719071405132802150513051206197b38795869286b2769176a785a2857285a875b1659065768375836583728371837083b863b2638653538250829172863281328032))).map Grid.toRows)
private def box12112_17_gram162_run0 : Option (Grid 12) := box12112_17_gram162_run0Rows.map Grid.ofRows
private theorem box12112_17_gram162_run0_eq : (box12112_17_gram161_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a194b4837183b863b563b1635163b372a172713261324381a941a7218490328021308196b276a2857285a8759065a1947283a1729172763275326532b1328132713261328032849192719071405132802150513051206197b38795869286b2769176a785a2857285a875b1659065768375836583728371837083b863b2638653538250829172863281328032)) = box12112_17_gram162_run0 := by decide +kernel

private def box12112_17_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram162_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a194b4837183b863b563b1635163b372a172713261324381a941a7218490328021308196b276a2857285a8759065a1947283a1729172763275326532b1328132713261328032849192719071))).map Grid.toRows)
private def box12112_17_gram162_run32 : Option (Grid 12) := box12112_17_gram162_run32Rows.map Grid.ofRows
private theorem box12112_17_gram162_run32_eq : (box12112_17_gram162_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a194b4837183b863b563b1635163b372a172713261324381a941a7218490328021308196b276a2857285a8759065a1947283a1729172763275326532b1328132713261328032849192719071)) = box12112_17_gram162_run32 := by decide +kernel

private def box12112_17_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram162_run32.bind (run row12112Orientation.signs 9 0x51baa1b7b1a4a194b4837183b863b563b163))).map Grid.toRows)
private def box12112_17_gram162_run64 : Option (Grid 12) := box12112_17_gram162_run64Rows.map Grid.ofRows
private theorem box12112_17_gram162_run64_eq : (box12112_17_gram162_run32.bind (run row12112Orientation.signs 9 0x51baa1b7b1a4a194b4837183b863b563b163)) = box12112_17_gram162_run64 := by decide +kernel

private theorem box12112_17_gram162_run : box12112_17_gram161_left.bind (run row12112Orientation.signs 73 0x51baa1b7b1a4a194b4837183b863b563b1635163b372a172713261324381a941a7218490328021308196b276a2857285a8759065a1947283a1729172763275326532b1328132713261328032849192719071405132802150513051206197b38795869286b2769176a785a2857285a875b1659065768375836583728371837083b863b2638653538250829172863281328032) = box12112_17_gram162_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0x51baa1b7b1a4a194b4837183b863b563b1635163b372a172713261324381a941a7218490328021308196b276a2857285a8759065a1947283a1729172763275326532b1328132713261328032849192719071405132802150513051206197b38795869286b2769176a785a2857285a875b1659065768375836583728371837083b863b2638653538250829172863281328032 box12112_17_gram162_run0_eq (run_from_eq row12112Orientation.signs 32 9 0x51baa1b7b1a4a194b4837183b863b563b1635163b372a172713261324381a941a7218490328021308196b276a2857285a8759065a1947283a1729172763275326532b1328132713261328032849192719071 box12112_17_gram162_run32_eq (box12112_17_gram162_run64_eq))

def box12112_17_gram162 : Tree 12 := .close 73 0x51baa1b7b1a4a194b4837183b863b563b1635163b372a172713261324381a941a7218490328021308196b276a2857285a8759065a1947283a1729172763275326532b1328132713261328032849192719071405132802150513051206197b38795869286b2769176a785a2857285a875b1659065768375836583728371837083b863b2638653538250829172863281328032
private theorem box12112_17_gram162_checked : box12112_17_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram162_run (by decide +kernel)

private def box12112_17_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram161_right.bind (run row12112Orientation.signs 6 0x728575329286728550828652))).map Grid.toRows)
private def box12112_17_gram163_run0 : Option (Grid 12) := box12112_17_gram163_run0Rows.map Grid.ofRows
private theorem box12112_17_gram163_run0_eq : (box12112_17_gram161_right.bind (run row12112Orientation.signs 6 0x728575329286728550828652)) = box12112_17_gram163_run0 := by decide +kernel

private theorem box12112_17_gram163_run : box12112_17_gram161_right.bind (run row12112Orientation.signs 6 0x728575329286728550828652) = box12112_17_gram163_run0 :=
  box12112_17_gram163_run0_eq

private def box12112_17_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram163_run0 0 0 2 3 (28993510345456) false).map Grid.toRows)
private def box12112_17_gram163_left : Option (Grid 12) := box12112_17_gram163_leftRows.map Grid.ofRows
private theorem box12112_17_gram163_left_eq : splitChild? row12112Orientation.signs box12112_17_gram163_run0 0 0 2 3 (28993510345456) false = box12112_17_gram163_left := by decide +kernel

private def box12112_17_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram163_run0 0 0 2 3 (28993510345456) true).map Grid.toRows)
private def box12112_17_gram163_right : Option (Grid 12) := box12112_17_gram163_rightRows.map Grid.ofRows
private theorem box12112_17_gram163_right_eq : splitChild? row12112Orientation.signs box12112_17_gram163_run0 0 0 2 3 (28993510345456) true = box12112_17_gram163_right := by decide +kernel

private def box12112_17_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram163_left.bind (run row12112Orientation.signs 32 0x614343b2b43243616341643142314321429643b2b372b432645142516450431054bab563b263b372b432927142514051431054bab563b263b372405154bab563b263b372917271327285b263b3727532b263b3727285b26351637532653242109286b37672835382506286528632763265326132513260322130))).map Grid.toRows)
private def box12112_17_gram164_run0 : Option (Grid 12) := box12112_17_gram164_run0Rows.map Grid.ofRows
private theorem box12112_17_gram164_run0_eq : (box12112_17_gram163_left.bind (run row12112Orientation.signs 32 0x614343b2b43243616341643142314321429643b2b372b432645142516450431054bab563b263b372b432927142514051431054bab563b263b372405154bab563b263b372917271327285b263b3727532b263b3727285b26351637532653242109286b37672835382506286528632763265326132513260322130)) = box12112_17_gram164_run0 := by decide +kernel

private def box12112_17_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram164_run0.bind (run row12112Orientation.signs 29 0x614343b2b43243616341643142314321429643b2b372b432645142516450431054bab563b263b372b432927142514051431054bab563b263b372))).map Grid.toRows)
private def box12112_17_gram164_run32 : Option (Grid 12) := box12112_17_gram164_run32Rows.map Grid.ofRows
private theorem box12112_17_gram164_run32_eq : (box12112_17_gram164_run0.bind (run row12112Orientation.signs 29 0x614343b2b43243616341643142314321429643b2b372b432645142516450431054bab563b263b372b432927142514051431054bab563b263b372)) = box12112_17_gram164_run32 := by decide +kernel

private theorem box12112_17_gram164_run : box12112_17_gram163_left.bind (run row12112Orientation.signs 61 0x614343b2b43243616341643142314321429643b2b372b432645142516450431054bab563b263b372b432927142514051431054bab563b263b372405154bab563b263b372917271327285b263b3727532b263b3727285b26351637532653242109286b37672835382506286528632763265326132513260322130) = box12112_17_gram164_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x614343b2b43243616341643142314321429643b2b372b432645142516450431054bab563b263b372b432927142514051431054bab563b263b372405154bab563b263b372917271327285b263b3727532b263b3727285b26351637532653242109286b37672835382506286528632763265326132513260322130 box12112_17_gram164_run0_eq (box12112_17_gram164_run32_eq)

def box12112_17_gram164 : Tree 12 := .close 61 0x614343b2b43243616341643142314321429643b2b372b432645142516450431054bab563b263b372b432927142514051431054bab563b263b372405154bab563b263b372917271327285b263b3727532b263b3727285b26351637532653242109286b37672835382506286528632763265326132513260322130
private theorem box12112_17_gram164_checked : box12112_17_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram164_run (by decide +kernel)

private def box12112_17_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram163_right.bind (run row12112Orientation.signs 12 0x619881968691619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_17_gram165_run0 : Option (Grid 12) := box12112_17_gram165_run0Rows.map Grid.ofRows
private theorem box12112_17_gram165_run0_eq : (box12112_17_gram163_right.bind (run row12112Orientation.signs 12 0x619881968691619881969183936286328132613292712130)) = box12112_17_gram165_run0 := by decide +kernel

private theorem box12112_17_gram165_run : box12112_17_gram163_right.bind (run row12112Orientation.signs 12 0x619881968691619881969183936286328132613292712130) = box12112_17_gram165_run0 :=
  box12112_17_gram165_run0_eq

def box12112_17_gram165 : Tree 12 := .close 12 0x619881968691619881969183936286328132613292712130
private theorem box12112_17_gram165_checked : box12112_17_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram165_run (by decide +kernel)

def box12112_17_gram163 : Tree 12 := .split 6 0x728575329286728550828652 2 3 (28993510345456) box12112_17_gram164 box12112_17_gram165
private theorem box12112_17_gram163_checked : box12112_17_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram161_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram163_run box12112_17_gram163_left_eq box12112_17_gram163_right_eq box12112_17_gram164_checked box12112_17_gram165_checked

def box12112_17_gram161 : Tree 12 := .split 5 0x51635062653261326032 2 8 (-172549276029680) box12112_17_gram162 box12112_17_gram163
private theorem box12112_17_gram161_checked : box12112_17_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram153_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram161_run box12112_17_gram161_left_eq box12112_17_gram161_right_eq box12112_17_gram162_checked box12112_17_gram163_checked

def box12112_17_gram153 : Tree 12 := .split 3 0x728386322130 3 6 (-19427885268775) box12112_17_gram154 box12112_17_gram161
private theorem box12112_17_gram153_checked : box12112_17_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram152_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram153_run box12112_17_gram153_left_eq box12112_17_gram153_right_eq box12112_17_gram154_checked box12112_17_gram161_checked

private def box12112_17_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram152_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_17_gram166_run0 : Option (Grid 12) := box12112_17_gram166_run0Rows.map Grid.ofRows
private theorem box12112_17_gram166_run0_eq : (box12112_17_gram152_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130)) = box12112_17_gram166_run0 := by decide +kernel

private theorem box12112_17_gram166_run : box12112_17_gram152_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130) = box12112_17_gram166_run0 :=
  box12112_17_gram166_run0_eq

def box12112_17_gram166 : Tree 12 := .close 9 0x619881969183936286328132613292712130
private theorem box12112_17_gram166_checked : box12112_17_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram152_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram166_run (by decide +kernel)

def box12112_17_gram152 : Tree 12 := .split 1 0x7285 2 3 (35213042503222) box12112_17_gram153 box12112_17_gram166
private theorem box12112_17_gram152_checked : box12112_17_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram150_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram152_run box12112_17_gram152_left_eq box12112_17_gram152_right_eq box12112_17_gram153_checked box12112_17_gram166_checked

def box12112_17_gram150 : Tree 12 := .split 6 0x867375635162763265326132 2 8 (-184070452786756) box12112_17_gram151 box12112_17_gram152
private theorem box12112_17_gram150_checked : box12112_17_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram149_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram150_run box12112_17_gram150_left_eq box12112_17_gram150_right_eq box12112_17_gram151_checked box12112_17_gram152_checked

private def box12112_17_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram149_right.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
private def box12112_17_gram167_run0 : Option (Grid 12) := box12112_17_gram167_run0Rows.map Grid.ofRows
private theorem box12112_17_gram167_run0_eq : (box12112_17_gram149_right.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_17_gram167_run0 := by decide +kernel

private theorem box12112_17_gram167_run : box12112_17_gram149_right.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_17_gram167_run0 :=
  box12112_17_gram167_run0_eq

private def box12112_17_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram167_run0 0 0 2 8 (-184070452786756) false).map Grid.toRows)
private def box12112_17_gram167_left : Option (Grid 12) := box12112_17_gram167_leftRows.map Grid.ofRows
private theorem box12112_17_gram167_left_eq : splitChild? row12112Orientation.signs box12112_17_gram167_run0 0 0 2 8 (-184070452786756) false = box12112_17_gram167_left := by decide +kernel

private def box12112_17_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram167_run0 0 0 2 8 (-184070452786756) true).map Grid.toRows)
private def box12112_17_gram167_right : Option (Grid 12) := box12112_17_gram167_rightRows.map Grid.ofRows
private theorem box12112_17_gram167_right_eq : splitChild? row12112Orientation.signs box12112_17_gram167_run0 0 0 2 8 (-184070452786756) true = box12112_17_gram167_right := by decide +kernel

private def box12112_17_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram167_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_17_gram168_run0 : Option (Grid 12) := box12112_17_gram168_run0Rows.map Grid.ofRows
private theorem box12112_17_gram168_run0_eq : (box12112_17_gram167_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_17_gram168_run0 := by decide +kernel

private theorem box12112_17_gram168_run : box12112_17_gram167_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_17_gram168_run0 :=
  box12112_17_gram168_run0_eq

def box12112_17_gram168 : Tree 12 := .close 1 0x8120
private theorem box12112_17_gram168_checked : box12112_17_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram167_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram168_run (by decide +kernel)

private theorem box12112_17_gram169_run : box12112_17_gram167_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram167_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram167_right

private def box12112_17_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram167_right 0 0 2 3 (35213042503222) false).map Grid.toRows)
private def box12112_17_gram169_left : Option (Grid 12) := box12112_17_gram169_leftRows.map Grid.ofRows
private theorem box12112_17_gram169_left_eq : splitChild? row12112Orientation.signs box12112_17_gram167_right 0 0 2 3 (35213042503222) false = box12112_17_gram169_left := by decide +kernel

private def box12112_17_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram167_right 0 0 2 3 (35213042503222) true).map Grid.toRows)
private def box12112_17_gram169_right : Option (Grid 12) := box12112_17_gram169_rightRows.map Grid.ofRows
private theorem box12112_17_gram169_right_eq : splitChild? row12112Orientation.signs box12112_17_gram167_right 0 0 2 3 (35213042503222) true = box12112_17_gram169_right := by decide +kernel

private def box12112_17_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram169_left.bind (run row12112Orientation.signs 4 0x4210728351322130))).map Grid.toRows)
private def box12112_17_gram170_run0 : Option (Grid 12) := box12112_17_gram170_run0Rows.map Grid.ofRows
private theorem box12112_17_gram170_run0_eq : (box12112_17_gram169_left.bind (run row12112Orientation.signs 4 0x4210728351322130)) = box12112_17_gram170_run0 := by decide +kernel

private theorem box12112_17_gram170_run : box12112_17_gram169_left.bind (run row12112Orientation.signs 4 0x4210728351322130) = box12112_17_gram170_run0 :=
  box12112_17_gram170_run0_eq

private def box12112_17_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram170_run0 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram170_left : Option (Grid 12) := box12112_17_gram170_leftRows.map Grid.ofRows
private theorem box12112_17_gram170_left_eq : splitChild? row12112Orientation.signs box12112_17_gram170_run0 0 0 3 6 (4418503317507) false = box12112_17_gram170_left := by decide +kernel

private def box12112_17_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram170_run0 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram170_right : Option (Grid 12) := box12112_17_gram170_rightRows.map Grid.ofRows
private theorem box12112_17_gram170_right_eq : splitChild? row12112Orientation.signs box12112_17_gram170_run0 0 0 3 6 (4418503317507) true = box12112_17_gram170_right := by decide +kernel

private def box12112_17_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram170_left.bind (run row12112Orientation.signs 5 0x75635062763265326032))).map Grid.toRows)
private def box12112_17_gram171_run0 : Option (Grid 12) := box12112_17_gram171_run0Rows.map Grid.ofRows
private theorem box12112_17_gram171_run0_eq : (box12112_17_gram170_left.bind (run row12112Orientation.signs 5 0x75635062763265326032)) = box12112_17_gram171_run0 := by decide +kernel

private theorem box12112_17_gram171_run : box12112_17_gram170_left.bind (run row12112Orientation.signs 5 0x75635062763265326032) = box12112_17_gram171_run0 :=
  box12112_17_gram171_run0_eq

private def box12112_17_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram171_run0 0 0 2 8 (-172549276029680) false).map Grid.toRows)
private def box12112_17_gram171_left : Option (Grid 12) := box12112_17_gram171_leftRows.map Grid.ofRows
private theorem box12112_17_gram171_left_eq : splitChild? row12112Orientation.signs box12112_17_gram171_run0 0 0 2 8 (-172549276029680) false = box12112_17_gram171_left := by decide +kernel

private def box12112_17_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram171_run0 0 0 2 8 (-172549276029680) true).map Grid.toRows)
private def box12112_17_gram171_right : Option (Grid 12) := box12112_17_gram171_rightRows.map Grid.ofRows
private theorem box12112_17_gram171_right_eq : splitChild? row12112Orientation.signs box12112_17_gram171_run0 0 0 2 8 (-172549276029680) true = box12112_17_gram171_right := by decide +kernel

private def box12112_17_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram171_left.bind (run row12112Orientation.signs 32 0x61b7b1a5a194b56351635382b37276326532b13271326132a941328021306197b376b2767285a1947283a17291728062605276327532653271323280215051309286a785a2857285a875b1657583728386535382508286328032))).map Grid.toRows)
private def box12112_17_gram172_run0 : Option (Grid 12) := box12112_17_gram172_run0Rows.map Grid.ofRows
private theorem box12112_17_gram172_run0_eq : (box12112_17_gram171_left.bind (run row12112Orientation.signs 32 0x61b7b1a5a194b56351635382b37276326532b13271326132a941328021306197b376b2767285a1947283a17291728062605276327532653271323280215051309286a785a2857285a875b1657583728386535382508286328032)) = box12112_17_gram172_run0 := by decide +kernel

private def box12112_17_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram172_run0.bind (run row12112Orientation.signs 13 0x61b7b1a5a194b56351635382b37276326532b13271326132a941))).map Grid.toRows)
private def box12112_17_gram172_run32 : Option (Grid 12) := box12112_17_gram172_run32Rows.map Grid.ofRows
private theorem box12112_17_gram172_run32_eq : (box12112_17_gram172_run0.bind (run row12112Orientation.signs 13 0x61b7b1a5a194b56351635382b37276326532b13271326132a941)) = box12112_17_gram172_run32 := by decide +kernel

private theorem box12112_17_gram172_run : box12112_17_gram171_left.bind (run row12112Orientation.signs 45 0x61b7b1a5a194b56351635382b37276326532b13271326132a941328021306197b376b2767285a1947283a17291728062605276327532653271323280215051309286a785a2857285a875b1657583728386535382508286328032) = box12112_17_gram172_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x61b7b1a5a194b56351635382b37276326532b13271326132a941328021306197b376b2767285a1947283a17291728062605276327532653271323280215051309286a785a2857285a875b1657583728386535382508286328032 box12112_17_gram172_run0_eq (box12112_17_gram172_run32_eq)

def box12112_17_gram172 : Tree 12 := .close 45 0x61b7b1a5a194b56351635382b37276326532b13271326132a941328021306197b376b2767285a1947283a17291728062605276327532653271323280215051309286a785a2857285a875b1657583728386535382508286328032
private theorem box12112_17_gram172_checked : box12112_17_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram172_run (by decide +kernel)

private def box12112_17_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram171_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b16575327285b2635082))).map Grid.toRows)
private def box12112_17_gram173_run0 : Option (Grid 12) := box12112_17_gram173_run0Rows.map Grid.ofRows
private theorem box12112_17_gram173_run0_eq : (box12112_17_gram171_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b16575327285b2635082)) = box12112_17_gram173_run0 := by decide +kernel

private theorem box12112_17_gram173_run : box12112_17_gram171_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b16575327285b2635082) = box12112_17_gram173_run0 :=
  box12112_17_gram173_run0_eq

private def box12112_17_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram173_run0 0 0 2 3 (28993510345456) false).map Grid.toRows)
private def box12112_17_gram173_left : Option (Grid 12) := box12112_17_gram173_leftRows.map Grid.ofRows
private theorem box12112_17_gram173_left_eq : splitChild? row12112Orientation.signs box12112_17_gram173_run0 0 0 2 3 (28993510345456) false = box12112_17_gram173_left := by decide +kernel

private def box12112_17_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram173_run0 0 0 2 3 (28993510345456) true).map Grid.toRows)
private def box12112_17_gram173_right : Option (Grid 12) := box12112_17_gram173_rightRows.map Grid.ofRows
private theorem box12112_17_gram173_right_eq : splitChild? row12112Orientation.signs box12112_17_gram173_run0 0 0 2 3 (28993510345456) true = box12112_17_gram173_right := by decide +kernel

private def box12112_17_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram173_left.bind (run row12112Orientation.signs 32 0x65326541634164314321541054ba51ba42964365b1a46194a154b5636453b3729172b432b132927142314031431054ba7285b563b26343b2b37291727532b432713242514051421054ba928672857283b563b2635163b37250628652863275326532613251322130))).map Grid.toRows)
private def box12112_17_gram174_run0 : Option (Grid 12) := box12112_17_gram174_run0Rows.map Grid.ofRows
private theorem box12112_17_gram174_run0_eq : (box12112_17_gram173_left.bind (run row12112Orientation.signs 32 0x65326541634164314321541054ba51ba42964365b1a46194a154b5636453b3729172b432b132927142314031431054ba7285b563b26343b2b37291727532b432713242514051421054ba928672857283b563b2635163b37250628652863275326532613251322130)) = box12112_17_gram174_run0 := by decide +kernel

private def box12112_17_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram174_run0.bind (run row12112Orientation.signs 20 0x65326541634164314321541054ba51ba42964365b1a46194a154b5636453b3729172b432b1329271))).map Grid.toRows)
private def box12112_17_gram174_run32 : Option (Grid 12) := box12112_17_gram174_run32Rows.map Grid.ofRows
private theorem box12112_17_gram174_run32_eq : (box12112_17_gram174_run0.bind (run row12112Orientation.signs 20 0x65326541634164314321541054ba51ba42964365b1a46194a154b5636453b3729172b432b1329271)) = box12112_17_gram174_run32 := by decide +kernel

private theorem box12112_17_gram174_run : box12112_17_gram173_left.bind (run row12112Orientation.signs 52 0x65326541634164314321541054ba51ba42964365b1a46194a154b5636453b3729172b432b132927142314031431054ba7285b563b26343b2b37291727532b432713242514051421054ba928672857283b563b2635163b37250628652863275326532613251322130) = box12112_17_gram174_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x65326541634164314321541054ba51ba42964365b1a46194a154b5636453b3729172b432b132927142314031431054ba7285b563b26343b2b37291727532b432713242514051421054ba928672857283b563b2635163b37250628652863275326532613251322130 box12112_17_gram174_run0_eq (box12112_17_gram174_run32_eq)

def box12112_17_gram174 : Tree 12 := .close 52 0x65326541634164314321541054ba51ba42964365b1a46194a154b5636453b3729172b432b132927142314031431054ba7285b563b26343b2b37291727532b432713242514051421054ba928672857283b563b2635163b37250628652863275326532613251322130
private theorem box12112_17_gram174_checked : box12112_17_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram174_run (by decide +kernel)

private def box12112_17_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram173_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_17_gram175_run0 : Option (Grid 12) := box12112_17_gram175_run0Rows.map Grid.ofRows
private theorem box12112_17_gram175_run0_eq : (box12112_17_gram173_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_17_gram175_run0 := by decide +kernel

private theorem box12112_17_gram175_run : box12112_17_gram173_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_17_gram175_run0 :=
  box12112_17_gram175_run0_eq

def box12112_17_gram175 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_17_gram175_checked : box12112_17_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram175_run (by decide +kernel)

def box12112_17_gram173 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b16575327285b2635082 2 3 (28993510345456) box12112_17_gram174 box12112_17_gram175
private theorem box12112_17_gram173_checked : box12112_17_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram173_run box12112_17_gram173_left_eq box12112_17_gram173_right_eq box12112_17_gram174_checked box12112_17_gram175_checked

def box12112_17_gram171 : Tree 12 := .split 5 0x75635062763265326032 2 8 (-172549276029680) box12112_17_gram172 box12112_17_gram173
private theorem box12112_17_gram171_checked : box12112_17_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram170_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram171_run box12112_17_gram171_left_eq box12112_17_gram171_right_eq box12112_17_gram172_checked box12112_17_gram173_checked

private def box12112_17_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram170_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b1657563b26351635062763265326132))).map Grid.toRows)
private def box12112_17_gram176_run0 : Option (Grid 12) := box12112_17_gram176_run0Rows.map Grid.ofRows
private theorem box12112_17_gram176_run0_eq : (box12112_17_gram170_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b1657563b26351635062763265326132)) = box12112_17_gram176_run0 := by decide +kernel

private theorem box12112_17_gram176_run : box12112_17_gram170_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b1657563b26351635062763265326132) = box12112_17_gram176_run0 :=
  box12112_17_gram176_run0_eq

private def box12112_17_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram176_run0 0 0 2 8 (-172549276029680) false).map Grid.toRows)
private def box12112_17_gram176_left : Option (Grid 12) := box12112_17_gram176_leftRows.map Grid.ofRows
private theorem box12112_17_gram176_left_eq : splitChild? row12112Orientation.signs box12112_17_gram176_run0 0 0 2 8 (-172549276029680) false = box12112_17_gram176_left := by decide +kernel

private def box12112_17_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram176_run0 0 0 2 8 (-172549276029680) true).map Grid.toRows)
private def box12112_17_gram176_right : Option (Grid 12) := box12112_17_gram176_rightRows.map Grid.ofRows
private theorem box12112_17_gram176_right_eq : splitChild? row12112Orientation.signs box12112_17_gram176_run0 0 0 2 8 (-172549276029680) true = box12112_17_gram176_right := by decide +kernel

private def box12112_17_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram176_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563b37291726532b1327132a9413280a15051305120a0b8a0b792869176a8b5a7857285708592657683758372837083b563b0635382b0825082b3729172b83286328032))).map Grid.toRows)
private def box12112_17_gram177_run0 : Option (Grid 12) := box12112_17_gram177_run0Rows.map Grid.ofRows
private theorem box12112_17_gram177_run0_eq : (box12112_17_gram176_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563b37291726532b1327132a9413280a15051305120a0b8a0b792869176a8b5a7857285708592657683758372837083b563b0635382b0825082b3729172b83286328032)) = box12112_17_gram177_run0 := by decide +kernel

private def box12112_17_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram177_run0.bind (run row12112Orientation.signs 4 0xb1a5a194b563b372))).map Grid.toRows)
private def box12112_17_gram177_run32 : Option (Grid 12) := box12112_17_gram177_run32Rows.map Grid.ofRows
private theorem box12112_17_gram177_run32_eq : (box12112_17_gram177_run0.bind (run row12112Orientation.signs 4 0xb1a5a194b563b372)) = box12112_17_gram177_run32 := by decide +kernel

private theorem box12112_17_gram177_run : box12112_17_gram176_left.bind (run row12112Orientation.signs 36 0xb1a5a194b563b37291726532b1327132a9413280a15051305120a0b8a0b792869176a8b5a7857285708592657683758372837083b563b0635382b0825082b3729172b83286328032) = box12112_17_gram177_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a194b563b37291726532b1327132a9413280a15051305120a0b8a0b792869176a8b5a7857285708592657683758372837083b563b0635382b0825082b3729172b83286328032 box12112_17_gram177_run0_eq (box12112_17_gram177_run32_eq)

def box12112_17_gram177 : Tree 12 := .close 36 0xb1a5a194b563b37291726532b1327132a9413280a15051305120a0b8a0b792869176a8b5a7857285708592657683758372837083b563b0635382b0825082b3729172b83286328032
private theorem box12112_17_gram177_checked : box12112_17_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram176_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram177_run (by decide +kernel)

private def box12112_17_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram176_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4636453b432b132431054bab43242314031431043b2b3724251405154bab4324310b563b263b3724251405154ba7285b563b263b372b263b37275327285b2635082b372))).map Grid.toRows)
private def box12112_17_gram178_run0 : Option (Grid 12) := box12112_17_gram178_run0Rows.map Grid.ofRows
private theorem box12112_17_gram178_run0_eq : (box12112_17_gram176_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4636453b432b132431054bab43242314031431043b2b3724251405154bab4324310b563b263b3724251405154ba7285b563b263b372b263b37275327285b2635082b372)) = box12112_17_gram178_run0 := by decide +kernel

private def box12112_17_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram178_run0.bind (run row12112Orientation.signs 4 0xb1a4a154b4636453))).map Grid.toRows)
private def box12112_17_gram178_run32 : Option (Grid 12) := box12112_17_gram178_run32Rows.map Grid.ofRows
private theorem box12112_17_gram178_run32_eq : (box12112_17_gram178_run0.bind (run row12112Orientation.signs 4 0xb1a4a154b4636453)) = box12112_17_gram178_run32 := by decide +kernel

private theorem box12112_17_gram178_run : box12112_17_gram176_right.bind (run row12112Orientation.signs 36 0xb1a4a154b4636453b432b132431054bab43242314031431043b2b3724251405154bab4324310b563b263b3724251405154ba7285b563b263b372b263b37275327285b2635082b372) = box12112_17_gram178_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4a154b4636453b432b132431054bab43242314031431043b2b3724251405154bab4324310b563b263b3724251405154ba7285b563b263b372b263b37275327285b2635082b372 box12112_17_gram178_run0_eq (box12112_17_gram178_run32_eq)

def box12112_17_gram178 : Tree 12 := .close 36 0xb1a4a154b4636453b432b132431054bab43242314031431043b2b3724251405154bab4324310b563b263b3724251405154ba7285b563b263b372b263b37275327285b2635082b372
private theorem box12112_17_gram178_checked : box12112_17_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram178_run (by decide +kernel)

def box12112_17_gram176 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b3727285b1657563b26351635062763265326132 2 8 (-172549276029680) box12112_17_gram177 box12112_17_gram178
private theorem box12112_17_gram176_checked : box12112_17_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram176_run box12112_17_gram176_left_eq box12112_17_gram176_right_eq box12112_17_gram177_checked box12112_17_gram178_checked

def box12112_17_gram170 : Tree 12 := .split 4 0x4210728351322130 3 6 (4418503317507) box12112_17_gram171 box12112_17_gram176
private theorem box12112_17_gram170_checked : box12112_17_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram170_run box12112_17_gram170_left_eq box12112_17_gram170_right_eq box12112_17_gram171_checked box12112_17_gram176_checked

private def box12112_17_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram169_right.bind (run row12112Orientation.signs 14 0x81966198819691838653538293628152863281326132513292712130))).map Grid.toRows)
private def box12112_17_gram179_run0 : Option (Grid 12) := box12112_17_gram179_run0Rows.map Grid.ofRows
private theorem box12112_17_gram179_run0_eq : (box12112_17_gram169_right.bind (run row12112Orientation.signs 14 0x81966198819691838653538293628152863281326132513292712130)) = box12112_17_gram179_run0 := by decide +kernel

private theorem box12112_17_gram179_run : box12112_17_gram169_right.bind (run row12112Orientation.signs 14 0x81966198819691838653538293628152863281326132513292712130) = box12112_17_gram179_run0 :=
  box12112_17_gram179_run0_eq

def box12112_17_gram179 : Tree 12 := .close 14 0x81966198819691838653538293628152863281326132513292712130
private theorem box12112_17_gram179_checked : box12112_17_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram169_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram179_run (by decide +kernel)

def box12112_17_gram169 : Tree 12 := .split 0 0x0 2 3 (35213042503222) box12112_17_gram170 box12112_17_gram179
private theorem box12112_17_gram169_checked : box12112_17_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram167_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram169_run box12112_17_gram169_left_eq box12112_17_gram169_right_eq box12112_17_gram170_checked box12112_17_gram179_checked

def box12112_17_gram167 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-184070452786756) box12112_17_gram168 box12112_17_gram169
private theorem box12112_17_gram167_checked : box12112_17_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram167_run box12112_17_gram167_left_eq box12112_17_gram167_right_eq box12112_17_gram168_checked box12112_17_gram169_checked

def box12112_17_gram149 : Tree 12 := .split 2 0x72832130 3 6 (-7504690975634) box12112_17_gram150 box12112_17_gram167
private theorem box12112_17_gram149_checked : box12112_17_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram148_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram149_run box12112_17_gram149_left_eq box12112_17_gram149_right_eq box12112_17_gram150_checked box12112_17_gram167_checked

private def box12112_17_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram148_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram180_run0 : Option (Grid 12) := box12112_17_gram180_run0Rows.map Grid.ofRows
private theorem box12112_17_gram180_run0_eq : (box12112_17_gram148_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram180_run0 := by decide +kernel

private theorem box12112_17_gram180_run : box12112_17_gram148_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram180_run0 :=
  box12112_17_gram180_run0_eq

def box12112_17_gram180 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram180_checked : box12112_17_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram180_run (by decide +kernel)

def box12112_17_gram148 : Tree 12 := .split 0 0x0 2 3 (47652106818755) box12112_17_gram149 box12112_17_gram180
theorem box12112_17_gram148_checked : box12112_17_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram148_run box12112_17_gram148_left_eq box12112_17_gram148_right_eq box12112_17_gram149_checked box12112_17_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
