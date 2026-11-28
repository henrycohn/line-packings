module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_2_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram318_right.bind (run row36647Orientation.signs 3 0x915495a69276))).map Grid.toRows)
private def box36647_2_gram346_run0 : Option (Grid 11) := box36647_2_gram346_run0Rows.map Grid.ofRows
private theorem box36647_2_gram346_run0_eq : (box36647_2_gram318_right.bind (run row36647Orientation.signs 3 0x915495a69276)) = box36647_2_gram346_run0 := by decide +kernel

private theorem box36647_2_gram346_run : box36647_2_gram318_right.bind (run row36647Orientation.signs 3 0x915495a69276) = box36647_2_gram346_run0 :=
  box36647_2_gram346_run0_eq

private def box36647_2_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram346_run0 0 0 4 6 (-143861397634744) false).map Grid.toRows)
private def box36647_2_gram346_left : Option (Grid 11) := box36647_2_gram346_leftRows.map Grid.ofRows
private theorem box36647_2_gram346_left_eq : splitChild? row36647Orientation.signs box36647_2_gram346_run0 0 0 4 6 (-143861397634744) false = box36647_2_gram346_left := by decide +kernel

private def box36647_2_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram346_run0 0 0 4 6 (-143861397634744) true).map Grid.toRows)
private def box36647_2_gram346_right : Option (Grid 11) := box36647_2_gram346_rightRows.map Grid.ofRows
private theorem box36647_2_gram346_right_eq : splitChild? row36647Orientation.signs box36647_2_gram346_run0 0 0 4 6 (-143861397634744) true = box36647_2_gram346_right := by decide +kernel

private def box36647_2_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram346_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_2_gram347_run0 : Option (Grid 11) := box36647_2_gram347_run0Rows.map Grid.ofRows
private theorem box36647_2_gram347_run0_eq : (box36647_2_gram346_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_2_gram347_run0 := by decide +kernel

private theorem box36647_2_gram347_run : box36647_2_gram346_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_2_gram347_run0 :=
  box36647_2_gram347_run0_eq

private def box36647_2_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram347_run0 0 0 5 6 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram347_left : Option (Grid 11) := box36647_2_gram347_leftRows.map Grid.ofRows
private theorem box36647_2_gram347_left_eq : splitChild? row36647Orientation.signs box36647_2_gram347_run0 0 0 5 6 (169684363381540) false = box36647_2_gram347_left := by decide +kernel

private def box36647_2_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram347_run0 0 0 5 6 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram347_right : Option (Grid 11) := box36647_2_gram347_rightRows.map Grid.ofRows
private theorem box36647_2_gram347_right_eq : splitChild? row36647Orientation.signs box36647_2_gram347_run0 0 0 5 6 (169684363381540) true = box36647_2_gram347_right := by decide +kernel

private def box36647_2_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram347_left.bind (run row36647Orientation.signs 8 0x429792767694745171a2615221a5a265))).map Grid.toRows)
private def box36647_2_gram348_run0 : Option (Grid 11) := box36647_2_gram348_run0Rows.map Grid.ofRows
private theorem box36647_2_gram348_run0_eq : (box36647_2_gram347_left.bind (run row36647Orientation.signs 8 0x429792767694745171a2615221a5a265)) = box36647_2_gram348_run0 := by decide +kernel

private theorem box36647_2_gram348_run : box36647_2_gram347_left.bind (run row36647Orientation.signs 8 0x429792767694745171a2615221a5a265) = box36647_2_gram348_run0 :=
  box36647_2_gram348_run0_eq

private def box36647_2_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram348_run0 0 0 4 5 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram348_left : Option (Grid 11) := box36647_2_gram348_leftRows.map Grid.ofRows
private theorem box36647_2_gram348_left_eq : splitChild? row36647Orientation.signs box36647_2_gram348_run0 0 0 4 5 (118038431887946) false = box36647_2_gram348_left := by decide +kernel

private def box36647_2_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram348_run0 0 0 4 5 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram348_right : Option (Grid 11) := box36647_2_gram348_rightRows.map Grid.ofRows
private theorem box36647_2_gram348_right_eq : splitChild? row36647Orientation.signs box36647_2_gram348_run0 0 0 4 5 (118038431887946) true = box36647_2_gram348_right := by decide +kernel

private def box36647_2_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram348_left.bind (run row36647Orientation.signs 8 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194915491a24372956292a1a96142969154956292a16175a96491547154a4524251))).map Grid.toRows)
private def box36647_2_gram349_run0 : Option (Grid 11) := box36647_2_gram349_run0Rows.map Grid.ofRows
private theorem box36647_2_gram349_run0_eq : (box36647_2_gram348_left.bind (run row36647Orientation.signs 8 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194915491a24372956292a1a96142969154956292a16175a96491547154a4524251)) = box36647_2_gram349_run0 := by decide +kernel

private def box36647_2_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram349_run0.bind (run row36647Orientation.signs 8 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194915491a24372956292a1a96142969154))).map Grid.toRows)
private def box36647_2_gram349_run8 : Option (Grid 11) := box36647_2_gram349_run8Rows.map Grid.ofRows
private theorem box36647_2_gram349_run8_eq : (box36647_2_gram349_run0.bind (run row36647Orientation.signs 8 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194915491a24372956292a1a96142969154)) = box36647_2_gram349_run8 := by decide +kernel

private def box36647_2_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram349_run8.bind (run row36647Orientation.signs 8 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194))).map Grid.toRows)
private def box36647_2_gram349_run16 : Option (Grid 11) := box36647_2_gram349_run16Rows.map Grid.ofRows
private theorem box36647_2_gram349_run16_eq : (box36647_2_gram349_run8.bind (run row36647Orientation.signs 8 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194)) = box36647_2_gram349_run16 := by decide +kernel

private def box36647_2_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram349_run16.bind (run row36647Orientation.signs 8 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a1))).map Grid.toRows)
private def box36647_2_gram349_run24 : Option (Grid 11) := box36647_2_gram349_run24Rows.map Grid.ofRows
private theorem box36647_2_gram349_run24_eq : (box36647_2_gram349_run16.bind (run row36647Orientation.signs 8 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a1)) = box36647_2_gram349_run24 := by decide +kernel

private def box36647_2_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram349_run24.bind (run row36647Orientation.signs 7 0x213021a93197a195719532a49154))).map Grid.toRows)
private def box36647_2_gram349_run32 : Option (Grid 11) := box36647_2_gram349_run32Rows.map Grid.ofRows
private theorem box36647_2_gram349_run32_eq : (box36647_2_gram349_run24.bind (run row36647Orientation.signs 7 0x213021a93197a195719532a49154)) = box36647_2_gram349_run32 := by decide +kernel

private theorem box36647_2_gram349_run : box36647_2_gram348_left.bind (run row36647Orientation.signs 39 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194915491a24372956292a1a96142969154956292a16175a96491547154a4524251) = box36647_2_gram349_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194915491a24372956292a1a96142969154956292a16175a96491547154a4524251 box36647_2_gram349_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194915491a24372956292a1a96142969154 box36647_2_gram349_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194 box36647_2_gram349_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a1 box36647_2_gram349_run24_eq (box36647_2_gram349_run32_eq))))

def box36647_2_gram349 : Tree 11 := .close 39 0x213021a93197a195719532a4915491a2a49243729562a4529542a34293a192a1a96142513120321021a942966194915491a24372956292a1a96142969154956292a16175a96491547154a4524251
private theorem box36647_2_gram349_checked : box36647_2_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram348_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram349_run (by decide +kernel)

private def box36647_2_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram348_right.bind (run row36647Orientation.signs 8 0x213021a932a431a49154a49243729562a452a942a34292a1a9614251217642a561757694a96471544372a45274514251))).map Grid.toRows)
private def box36647_2_gram350_run0 : Option (Grid 11) := box36647_2_gram350_run0Rows.map Grid.ofRows
private theorem box36647_2_gram350_run0_eq : (box36647_2_gram348_right.bind (run row36647Orientation.signs 8 0x213021a932a431a49154a49243729562a452a942a34292a1a9614251217642a561757694a96471544372a45274514251)) = box36647_2_gram350_run0 := by decide +kernel

private def box36647_2_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram350_run0.bind (run row36647Orientation.signs 8 0x213021a932a431a49154a49243729562a452a942a34292a1a9614251217642a5))).map Grid.toRows)
private def box36647_2_gram350_run8 : Option (Grid 11) := box36647_2_gram350_run8Rows.map Grid.ofRows
private theorem box36647_2_gram350_run8_eq : (box36647_2_gram350_run0.bind (run row36647Orientation.signs 8 0x213021a932a431a49154a49243729562a452a942a34292a1a9614251217642a5)) = box36647_2_gram350_run8 := by decide +kernel

private def box36647_2_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram350_run8.bind (run row36647Orientation.signs 8 0x213021a932a431a49154a49243729562))).map Grid.toRows)
private def box36647_2_gram350_run16 : Option (Grid 11) := box36647_2_gram350_run16Rows.map Grid.ofRows
private theorem box36647_2_gram350_run16_eq : (box36647_2_gram350_run8.bind (run row36647Orientation.signs 8 0x213021a932a431a49154a49243729562)) = box36647_2_gram350_run16 := by decide +kernel

private theorem box36647_2_gram350_run : box36647_2_gram348_right.bind (run row36647Orientation.signs 24 0x213021a932a431a49154a49243729562a452a942a34292a1a9614251217642a561757694a96471544372a45274514251) = box36647_2_gram350_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x213021a932a431a49154a49243729562a452a942a34292a1a9614251217642a561757694a96471544372a45274514251 box36647_2_gram350_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x213021a932a431a49154a49243729562a452a942a34292a1a9614251217642a5 box36647_2_gram350_run8_eq (box36647_2_gram350_run16_eq))

def box36647_2_gram350 : Tree 11 := .close 24 0x213021a932a431a49154a49243729562a452a942a34292a1a9614251217642a561757694a96471544372a45274514251
private theorem box36647_2_gram350_checked : box36647_2_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram348_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram350_run (by decide +kernel)

def box36647_2_gram348 : Tree 11 := .split 8 0x429792767694745171a2615221a5a265 4 5 (118038431887946) box36647_2_gram349 box36647_2_gram350
private theorem box36647_2_gram348_checked : box36647_2_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram347_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram348_run box36647_2_gram348_left_eq box36647_2_gram348_right_eq box36647_2_gram349_checked box36647_2_gram350_checked

private def box36647_2_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram347_right.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372a752a452615242516497429785a67496927621a57465a2659864956486547652))).map Grid.toRows)
private def box36647_2_gram351_run0 : Option (Grid 11) := box36647_2_gram351_run0Rows.map Grid.ofRows
private theorem box36647_2_gram351_run0_eq : (box36647_2_gram347_right.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372a752a452615242516497429785a67496927621a57465a2659864956486547652)) = box36647_2_gram351_run0 := by decide +kernel

private def box36647_2_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram351_run0.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372a752a452615242516497429785a67496))).map Grid.toRows)
private def box36647_2_gram351_run8 : Option (Grid 11) := box36647_2_gram351_run8Rows.map Grid.ofRows
private theorem box36647_2_gram351_run8_eq : (box36647_2_gram351_run0.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372a752a452615242516497429785a67496)) = box36647_2_gram351_run8 := by decide +kernel

private def box36647_2_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram351_run8.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372))).map Grid.toRows)
private def box36647_2_gram351_run16 : Option (Grid 11) := box36647_2_gram351_run16Rows.map Grid.ofRows
private theorem box36647_2_gram351_run16_eq : (box36647_2_gram351_run8.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372)) = box36647_2_gram351_run16 := by decide +kernel

private def box36647_2_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram351_run16.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a9869276))).map Grid.toRows)
private def box36647_2_gram351_run24 : Option (Grid 11) := box36647_2_gram351_run24Rows.map Grid.ofRows
private theorem box36647_2_gram351_run24_eq : (box36647_2_gram351_run16.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a9869276)) = box36647_2_gram351_run24 := by decide +kernel

private def box36647_2_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram351_run24.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a3425342))).map Grid.toRows)
private def box36647_2_gram351_run32 : Option (Grid 11) := box36647_2_gram351_run32Rows.map Grid.ofRows
private theorem box36647_2_gram351_run32_eq : (box36647_2_gram351_run24.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a3425342)) = box36647_2_gram351_run32 := by decide +kernel

private def box36647_2_gram351_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram351_run32.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a492))).map Grid.toRows)
private def box36647_2_gram351_run40 : Option (Grid 11) := box36647_2_gram351_run40Rows.map Grid.ofRows
private theorem box36647_2_gram351_run40_eq : (box36647_2_gram351_run32.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a492)) = box36647_2_gram351_run40 := by decide +kernel

private def box36647_2_gram351_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram351_run40.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5))).map Grid.toRows)
private def box36647_2_gram351_run48 : Option (Grid 11) := box36647_2_gram351_run48Rows.map Grid.ofRows
private theorem box36647_2_gram351_run48_eq : (box36647_2_gram351_run40.bind (run row36647Orientation.signs 8 0x5431542121303120321021a943a84296927676a5)) = box36647_2_gram351_run48 := by decide +kernel

private def box36647_2_gram351_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram351_run48.bind (run row36647Orientation.signs 2 0x54315421))).map Grid.toRows)
private def box36647_2_gram351_run56 : Option (Grid 11) := box36647_2_gram351_run56Rows.map Grid.ofRows
private theorem box36647_2_gram351_run56_eq : (box36647_2_gram351_run48.bind (run row36647Orientation.signs 2 0x54315421)) = box36647_2_gram351_run56 := by decide +kernel

private theorem box36647_2_gram351_run : box36647_2_gram347_right.bind (run row36647Orientation.signs 58 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372a752a452615242516497429785a67496927621a57465a2659864956486547652) = box36647_2_gram351_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372a752a452615242516497429785a67496927621a57465a2659864956486547652 box36647_2_gram351_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372a752a452615242516497429785a67496 box36647_2_gram351_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372 box36647_2_gram351_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a9869276 box36647_2_gram351_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a3425342 box36647_2_gram351_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a492 box36647_2_gram351_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x5431542121303120321021a943a84296927676a5 box36647_2_gram351_run48_eq (box36647_2_gram351_run56_eq)))))))

def box36647_2_gram351 : Tree 11 := .close 58 0x5431542121303120321021a943a84296927676a5a17592a432a431a47194915491a2a49243729562a4526452a942a742a342534292a1a9614251312021a94296a986927686a576a5617532a49274915471544372a752a452615242516497429785a67496927621a57465a2659864956486547652
private theorem box36647_2_gram351_checked : box36647_2_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram347_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram351_run (by decide +kernel)

def box36647_2_gram347 : Tree 11 := .split 1 0xa496 5 6 (169684363381540) box36647_2_gram348 box36647_2_gram351
private theorem box36647_2_gram347_checked : box36647_2_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram346_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram347_run box36647_2_gram347_left_eq box36647_2_gram347_right_eq box36647_2_gram348_checked box36647_2_gram351_checked

private def box36647_2_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram346_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_2_gram352_run0 : Option (Grid 11) := box36647_2_gram352_run0Rows.map Grid.ofRows
private theorem box36647_2_gram352_run0_eq : (box36647_2_gram346_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_2_gram352_run0 := by decide +kernel

private theorem box36647_2_gram352_run : box36647_2_gram346_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_2_gram352_run0 :=
  box36647_2_gram352_run0_eq

private def box36647_2_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram352_run0 0 0 5 6 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram352_left : Option (Grid 11) := box36647_2_gram352_leftRows.map Grid.ofRows
private theorem box36647_2_gram352_left_eq : splitChild? row36647Orientation.signs box36647_2_gram352_run0 0 0 5 6 (169684363381540) false = box36647_2_gram352_left := by decide +kernel

private def box36647_2_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram352_run0 0 0 5 6 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram352_right : Option (Grid 11) := box36647_2_gram352_rightRows.map Grid.ofRows
private theorem box36647_2_gram352_right_eq : splitChild? row36647Orientation.signs box36647_2_gram352_run0 0 0 5 6 (169684363381540) true = box36647_2_gram352_right := by decide +kernel

private def box36647_2_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram352_left.bind (run row36647Orientation.signs 8 0x429692767694926492a1425121a942969154956292a1a96174516194a964915471a29562a452615292a1425142a621a5a265))).map Grid.toRows)
private def box36647_2_gram353_run0 : Option (Grid 11) := box36647_2_gram353_run0Rows.map Grid.ofRows
private theorem box36647_2_gram353_run0_eq : (box36647_2_gram352_left.bind (run row36647Orientation.signs 8 0x429692767694926492a1425121a942969154956292a1a96174516194a964915471a29562a452615292a1425142a621a5a265)) = box36647_2_gram353_run0 := by decide +kernel

private def box36647_2_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram353_run0.bind (run row36647Orientation.signs 8 0x429692767694926492a1425121a942969154956292a1a96174516194a964915471a2))).map Grid.toRows)
private def box36647_2_gram353_run8 : Option (Grid 11) := box36647_2_gram353_run8Rows.map Grid.ofRows
private theorem box36647_2_gram353_run8_eq : (box36647_2_gram353_run0.bind (run row36647Orientation.signs 8 0x429692767694926492a1425121a942969154956292a1a96174516194a964915471a2)) = box36647_2_gram353_run8 := by decide +kernel

private def box36647_2_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram353_run8.bind (run row36647Orientation.signs 8 0x429692767694926492a1425121a942969154))).map Grid.toRows)
private def box36647_2_gram353_run16 : Option (Grid 11) := box36647_2_gram353_run16Rows.map Grid.ofRows
private theorem box36647_2_gram353_run16_eq : (box36647_2_gram353_run8.bind (run row36647Orientation.signs 8 0x429692767694926492a1425121a942969154)) = box36647_2_gram353_run16 := by decide +kernel

private def box36647_2_gram353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram353_run16.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_2_gram353_run24 : Option (Grid 11) := box36647_2_gram353_run24Rows.map Grid.ofRows
private theorem box36647_2_gram353_run24_eq : (box36647_2_gram353_run16.bind (run row36647Orientation.signs 1 0x4296)) = box36647_2_gram353_run24 := by decide +kernel

private theorem box36647_2_gram353_run : box36647_2_gram352_left.bind (run row36647Orientation.signs 25 0x429692767694926492a1425121a942969154956292a1a96174516194a964915471a29562a452615292a1425142a621a5a265) = box36647_2_gram353_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x429692767694926492a1425121a942969154956292a1a96174516194a964915471a29562a452615292a1425142a621a5a265 box36647_2_gram353_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x429692767694926492a1425121a942969154956292a1a96174516194a964915471a2 box36647_2_gram353_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x429692767694926492a1425121a942969154 box36647_2_gram353_run16_eq (box36647_2_gram353_run24_eq)))

def box36647_2_gram353 : Tree 11 := .close 25 0x429692767694926492a1425121a942969154956292a1a96174516194a964915471a29562a452615292a1425142a621a5a265
private theorem box36647_2_gram353_checked : box36647_2_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram352_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram353_run (by decide +kernel)

private def box36647_2_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram352_right.bind (run row36647Orientation.signs 8 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175a964915471547462a452615292a1425195a6927642a521a5a265915495627652))).map Grid.toRows)
private def box36647_2_gram354_run0 : Option (Grid 11) := box36647_2_gram354_run0Rows.map Grid.ofRows
private theorem box36647_2_gram354_run0_eq : (box36647_2_gram352_right.bind (run row36647Orientation.signs 8 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175a964915471547462a452615292a1425195a6927642a521a5a265915495627652)) = box36647_2_gram354_run0 := by decide +kernel

private def box36647_2_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram354_run0.bind (run row36647Orientation.signs 8 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175a964915471547462a452615292a14251))).map Grid.toRows)
private def box36647_2_gram354_run8 : Option (Grid 11) := box36647_2_gram354_run8Rows.map Grid.ofRows
private theorem box36647_2_gram354_run8_eq : (box36647_2_gram354_run0.bind (run row36647Orientation.signs 8 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175a964915471547462a452615292a14251)) = box36647_2_gram354_run8 := by decide +kernel

private def box36647_2_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram354_run8.bind (run row36647Orientation.signs 8 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175))).map Grid.toRows)
private def box36647_2_gram354_run16 : Option (Grid 11) := box36647_2_gram354_run16Rows.map Grid.ofRows
private theorem box36647_2_gram354_run16_eq : (box36647_2_gram354_run8.bind (run row36647Orientation.signs 8 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175)) = box36647_2_gram354_run16 := by decide +kernel

private def box36647_2_gram354_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram354_run16.bind (run row36647Orientation.signs 8 0x4251542142969276216592a421a46194915491a2))).map Grid.toRows)
private def box36647_2_gram354_run24 : Option (Grid 11) := box36647_2_gram354_run24Rows.map Grid.ofRows
private theorem box36647_2_gram354_run24_eq : (box36647_2_gram354_run16.bind (run row36647Orientation.signs 8 0x4251542142969276216592a421a46194915491a2)) = box36647_2_gram354_run24 := by decide +kernel

private def box36647_2_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram354_run24.bind (run row36647Orientation.signs 2 0x42515421))).map Grid.toRows)
private def box36647_2_gram354_run32 : Option (Grid 11) := box36647_2_gram354_run32Rows.map Grid.ofRows
private theorem box36647_2_gram354_run32_eq : (box36647_2_gram354_run24.bind (run row36647Orientation.signs 2 0x42515421)) = box36647_2_gram354_run32 := by decide +kernel

private theorem box36647_2_gram354_run : box36647_2_gram352_right.bind (run row36647Orientation.signs 34 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175a964915471547462a452615292a1425195a6927642a521a5a265915495627652) = box36647_2_gram354_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175a964915471547462a452615292a1425195a6927642a521a5a265915495627652 box36647_2_gram354_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175a964915471547462a452615292a14251 box36647_2_gram354_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175 box36647_2_gram354_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x4251542142969276216592a421a46194915491a2 box36647_2_gram354_run24_eq (box36647_2_gram354_run32_eq))))

def box36647_2_gram354 : Tree 11 := .close 34 0x4251542142969276216592a421a46194915491a264729562a452764292a1a96142966175a964915471547462a452615292a1425195a6927642a521a5a265915495627652
private theorem box36647_2_gram354_checked : box36647_2_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram352_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram354_run (by decide +kernel)

def box36647_2_gram352 : Tree 11 := .split 1 0xa964 5 6 (169684363381540) box36647_2_gram353 box36647_2_gram354
private theorem box36647_2_gram352_checked : box36647_2_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram346_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram352_run box36647_2_gram352_left_eq box36647_2_gram352_right_eq box36647_2_gram353_checked box36647_2_gram354_checked

def box36647_2_gram346 : Tree 11 := .split 3 0x915495a69276 4 6 (-143861397634744) box36647_2_gram347 box36647_2_gram352
theorem box36647_2_gram346_checked : box36647_2_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram318_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram346_run box36647_2_gram346_left_eq box36647_2_gram346_right_eq box36647_2_gram347_checked box36647_2_gram352_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
