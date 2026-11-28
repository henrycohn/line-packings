module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_18_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram206_right.bind (run row19941Orientation.signs 5 0x4351a1b454b1b251b051))).map Grid.toRows)
private def box19941_18_gram224_run0 : Option (Grid 12) := box19941_18_gram224_run0Rows.map Grid.ofRows
private theorem box19941_18_gram224_run0_eq : (box19941_18_gram206_right.bind (run row19941Orientation.signs 5 0x4351a1b454b1b251b051)) = box19941_18_gram224_run0 := by decide +kernel

private theorem box19941_18_gram224_run : box19941_18_gram206_right.bind (run row19941Orientation.signs 5 0x4351a1b454b1b251b051) = box19941_18_gram224_run0 :=
  box19941_18_gram224_run0_eq

private def box19941_18_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram224_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram224_left : Option (Grid 12) := box19941_18_gram224_leftRows.map Grid.ofRows
private theorem box19941_18_gram224_left_eq : splitChild? row19941Orientation.signs box19941_18_gram224_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram224_left := by decide +kernel

private def box19941_18_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram224_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram224_right : Option (Grid 12) := box19941_18_gram224_rightRows.map Grid.ofRows
private theorem box19941_18_gram224_right_eq : splitChild? row19941Orientation.signs box19941_18_gram224_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram224_right := by decide +kernel

private def box19941_18_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram224_left.bind (run row19941Orientation.signs 2 0x81b3b731))).map Grid.toRows)
private def box19941_18_gram225_run0 : Option (Grid 12) := box19941_18_gram225_run0Rows.map Grid.ofRows
private theorem box19941_18_gram225_run0_eq : (box19941_18_gram224_left.bind (run row19941Orientation.signs 2 0x81b3b731)) = box19941_18_gram225_run0 := by decide +kernel

private theorem box19941_18_gram225_run : box19941_18_gram224_left.bind (run row19941Orientation.signs 2 0x81b3b731) = box19941_18_gram225_run0 :=
  box19941_18_gram225_run0_eq

private def box19941_18_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram225_run0 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram225_left : Option (Grid 12) := box19941_18_gram225_leftRows.map Grid.ofRows
private theorem box19941_18_gram225_left_eq : splitChild? row19941Orientation.signs box19941_18_gram225_run0 0 0 4 11 (46314921535971) false = box19941_18_gram225_left := by decide +kernel

private def box19941_18_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram225_run0 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram225_right : Option (Grid 12) := box19941_18_gram225_rightRows.map Grid.ofRows
private theorem box19941_18_gram225_right_eq : splitChild? row19941Orientation.signs box19941_18_gram225_run0 0 0 4 11 (46314921535971) true = box19941_18_gram225_right := by decide +kernel

private def box19941_18_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram225_left.bind (run row19941Orientation.signs 32 0x60b4b6716120b6a760b4b671a67164b0612060b465326320b6a76052a632b671954164b06320b6a750b49184a671b041403184b0612043bab7a3a253a04360526532a341b0415041403165206320a243605243515041a5314231403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_18_gram226_run0 : Option (Grid 12) := box19941_18_gram226_run0Rows.map Grid.ofRows
private theorem box19941_18_gram226_run0_eq : (box19941_18_gram225_left.bind (run row19941Orientation.signs 32 0x60b4b6716120b6a760b4b671a67164b0612060b465326320b6a76052a632b671954164b06320b6a750b49184a671b041403184b0612043bab7a3a253a04360526532a341b0415041403165206320a243605243515041a5314231403143baa5b4a1b454b1)) = box19941_18_gram226_run0 := by decide +kernel

private def box19941_18_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram226_run0.bind (run row19941Orientation.signs 18 0x60b4b6716120b6a760b4b671a67164b0612060b465326320b6a76052a632b671954164b0))).map Grid.toRows)
private def box19941_18_gram226_run32 : Option (Grid 12) := box19941_18_gram226_run32Rows.map Grid.ofRows
private theorem box19941_18_gram226_run32_eq : (box19941_18_gram226_run0.bind (run row19941Orientation.signs 18 0x60b4b6716120b6a760b4b671a67164b0612060b465326320b6a76052a632b671954164b0)) = box19941_18_gram226_run32 := by decide +kernel

private theorem box19941_18_gram226_run : box19941_18_gram225_left.bind (run row19941Orientation.signs 50 0x60b4b6716120b6a760b4b671a67164b0612060b465326320b6a76052a632b671954164b06320b6a750b49184a671b041403184b0612043bab7a3a253a04360526532a341b0415041403165206320a243605243515041a5314231403143baa5b4a1b454b1) = box19941_18_gram226_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x60b4b6716120b6a760b4b671a67164b0612060b465326320b6a76052a632b671954164b06320b6a750b49184a671b041403184b0612043bab7a3a253a04360526532a341b0415041403165206320a243605243515041a5314231403143baa5b4a1b454b1 box19941_18_gram226_run0_eq (box19941_18_gram226_run32_eq)

private def box19941_18_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram226_run32 0 0 1 11 (103808708221115) false).map Grid.toRows)
private def box19941_18_gram226_left : Option (Grid 12) := box19941_18_gram226_leftRows.map Grid.ofRows
private theorem box19941_18_gram226_left_eq : splitChild? row19941Orientation.signs box19941_18_gram226_run32 0 0 1 11 (103808708221115) false = box19941_18_gram226_left := by decide +kernel

private def box19941_18_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram226_run32 0 0 1 11 (103808708221115) true).map Grid.toRows)
private def box19941_18_gram226_right : Option (Grid 12) := box19941_18_gram226_rightRows.map Grid.ofRows
private theorem box19941_18_gram226_right_eq : splitChild? row19941Orientation.signs box19941_18_gram226_run32 0 0 1 11 (103808708221115) true = box19941_18_gram226_right := by decide +kernel

private def box19941_18_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram226_left.bind (run row19941Orientation.signs 32 0x429664b542b592659564b6a365a3b2a3a263a6539562653264b063b0b6303210b6a7b654b7a3a253215360526532a34164b0b68060b48694a5b3a5b14351534184b064b0a630a130b6206320b6a760b4a0b3b253605254b150b1b671a671b251b05164b06120))).map Grid.toRows)
private def box19941_18_gram227_run0 : Option (Grid 12) := box19941_18_gram227_run0Rows.map Grid.ofRows
private theorem box19941_18_gram227_run0_eq : (box19941_18_gram226_left.bind (run row19941Orientation.signs 32 0x429664b542b592659564b6a365a3b2a3a263a6539562653264b063b0b6303210b6a7b654b7a3a253215360526532a34164b0b68060b48694a5b3a5b14351534184b064b0a630a130b6206320b6a760b4a0b3b253605254b150b1b671a671b251b05164b06120)) = box19941_18_gram227_run0 := by decide +kernel

private def box19941_18_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram227_run0.bind (run row19941Orientation.signs 19 0x429664b542b592659564b6a365a3b2a3a263a6539562653264b063b0b6303210b6a7b654b7a3))).map Grid.toRows)
private def box19941_18_gram227_run32 : Option (Grid 12) := box19941_18_gram227_run32Rows.map Grid.ofRows
private theorem box19941_18_gram227_run32_eq : (box19941_18_gram227_run0.bind (run row19941Orientation.signs 19 0x429664b542b592659564b6a365a3b2a3a263a6539562653264b063b0b6303210b6a7b654b7a3)) = box19941_18_gram227_run32 := by decide +kernel

private theorem box19941_18_gram227_run : box19941_18_gram226_left.bind (run row19941Orientation.signs 51 0x429664b542b592659564b6a365a3b2a3a263a6539562653264b063b0b6303210b6a7b654b7a3a253215360526532a34164b0b68060b48694a5b3a5b14351534184b064b0a630a130b6206320b6a760b4a0b3b253605254b150b1b671a671b251b05164b06120) = box19941_18_gram227_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x429664b542b592659564b6a365a3b2a3a263a6539562653264b063b0b6303210b6a7b654b7a3a253215360526532a34164b0b68060b48694a5b3a5b14351534184b064b0a630a130b6206320b6a760b4a0b3b253605254b150b1b671a671b251b05164b06120 box19941_18_gram227_run0_eq (box19941_18_gram227_run32_eq)

def box19941_18_gram227 : Tree 12 := .close 51 0x429664b542b592659564b6a365a3b2a3a263a6539562653264b063b0b6303210b6a7b654b7a3a253215360526532a34164b0b68060b48694a5b3a5b14351534184b064b0a630a130b6206320b6a760b4a0b3b253605254b150b1b671a671b251b05164b06120
private theorem box19941_18_gram227_checked : box19941_18_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram226_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram227_run (by decide +kernel)

private def box19941_18_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram226_right.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a06360526532a34163b0b6a0b630a6306320a1b4a0b4b654a5b3a0b3605254b143b150b140b1b671b051b341b041b73164b06120))).map Grid.toRows)
private def box19941_18_gram228_run0 : Option (Grid 12) := box19941_18_gram228_run0Rows.map Grid.ofRows
private theorem box19941_18_gram228_run0_eq : (box19941_18_gram226_right.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a06360526532a34163b0b6a0b630a6306320a1b4a0b4b654a5b3a0b3605254b143b150b140b1b671b051b341b041b73164b06120)) = box19941_18_gram228_run0 := by decide +kernel

private theorem box19941_18_gram228_run : box19941_18_gram226_right.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a06360526532a34163b0b6a0b630a6306320a1b4a0b4b654a5b3a0b3605254b143b150b140b1b671b051b341b041b73164b06120) = box19941_18_gram228_run0 :=
  box19941_18_gram228_run0_eq

def box19941_18_gram228 : Tree 12 := .close 32 0x206560b450b4b6a365a3b0a3a06360526532a34163b0b6a0b630a6306320a1b4a0b4b654a5b3a0b3605254b143b150b140b1b671b051b341b041b73164b06120
private theorem box19941_18_gram228_checked : box19941_18_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram226_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram228_run (by decide +kernel)

def box19941_18_gram226 : Tree 12 := .split 50 0x60b4b6716120b6a760b4b671a67164b0612060b465326320b6a76052a632b671954164b06320b6a750b49184a671b041403184b0612043bab7a3a253a04360526532a341b0415041403165206320a243605243515041a5314231403143baa5b4a1b454b1 1 11 (103808708221115) box19941_18_gram227 box19941_18_gram228
private theorem box19941_18_gram226_checked : box19941_18_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram225_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram226_run box19941_18_gram226_left_eq box19941_18_gram226_right_eq box19941_18_gram227_checked box19941_18_gram228_checked

private def box19941_18_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram225_right.bind (run row19941Orientation.signs 6 0xb07370b4403174ba43baa2b5))).map Grid.toRows)
private def box19941_18_gram229_run0 : Option (Grid 12) := box19941_18_gram229_run0Rows.map Grid.ofRows
private theorem box19941_18_gram229_run0_eq : (box19941_18_gram225_right.bind (run row19941Orientation.signs 6 0xb07370b4403174ba43baa2b5)) = box19941_18_gram229_run0 := by decide +kernel

private theorem box19941_18_gram229_run : box19941_18_gram225_right.bind (run row19941Orientation.signs 6 0xb07370b4403174ba43baa2b5) = box19941_18_gram229_run0 :=
  box19941_18_gram229_run0_eq

private def box19941_18_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram229_run0 0 0 1 11 (103808708221115) false).map Grid.toRows)
private def box19941_18_gram229_left : Option (Grid 12) := box19941_18_gram229_leftRows.map Grid.ofRows
private theorem box19941_18_gram229_left_eq : splitChild? row19941Orientation.signs box19941_18_gram229_run0 0 0 1 11 (103808708221115) false = box19941_18_gram229_left := by decide +kernel

private def box19941_18_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram229_run0 0 0 1 11 (103808708221115) true).map Grid.toRows)
private def box19941_18_gram229_right : Option (Grid 12) := box19941_18_gram229_rightRows.map Grid.ofRows
private theorem box19941_18_gram229_right_eq : splitChild? row19941Orientation.signs box19941_18_gram229_run0 0 0 1 11 (103808708221115) true = box19941_18_gram229_right := by decide +kernel

private def box19941_18_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram229_left.bind (run row19941Orientation.signs 32 0xb0736052653250b1632070b4b07360526532b730632074ba70b4605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b73074ba70b4b07365714351b73074ba70b454b1b051b731))).map Grid.toRows)
private def box19941_18_gram230_run0 : Option (Grid 12) := box19941_18_gram230_run0Rows.map Grid.ofRows
private theorem box19941_18_gram230_run0_eq : (box19941_18_gram229_left.bind (run row19941Orientation.signs 32 0xb0736052653250b1632070b4b07360526532b730632074ba70b4605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b73074ba70b4b07365714351b73074ba70b454b1b051b731)) = box19941_18_gram230_run0 := by decide +kernel

private def box19941_18_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram230_run0.bind (run row19941Orientation.signs 6 0xb0736052653250b1632070b4))).map Grid.toRows)
private def box19941_18_gram230_run32 : Option (Grid 12) := box19941_18_gram230_run32Rows.map Grid.ofRows
private theorem box19941_18_gram230_run32_eq : (box19941_18_gram230_run0.bind (run row19941Orientation.signs 6 0xb0736052653250b1632070b4)) = box19941_18_gram230_run32 := by decide +kernel

private theorem box19941_18_gram230_run : box19941_18_gram229_left.bind (run row19941Orientation.signs 38 0xb0736052653250b1632070b4b07360526532b730632074ba70b4605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b73074ba70b4b07365714351b73074ba70b454b1b051b731) = box19941_18_gram230_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xb0736052653250b1632070b4b07360526532b730632074ba70b4605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b73074ba70b4b07365714351b73074ba70b454b1b051b731 box19941_18_gram230_run0_eq (box19941_18_gram230_run32_eq)

private def box19941_18_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram230_run32 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram230_left : Option (Grid 12) := box19941_18_gram230_leftRows.map Grid.ofRows
private theorem box19941_18_gram230_left_eq : splitChild? row19941Orientation.signs box19941_18_gram230_run32 0 0 4 11 (57813678873000) false = box19941_18_gram230_left := by decide +kernel

private def box19941_18_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram230_run32 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram230_right : Option (Grid 12) := box19941_18_gram230_rightRows.map Grid.ofRows
private theorem box19941_18_gram230_right_eq : splitChild? row19941Orientation.signs box19941_18_gram230_run32 0 0 4 11 (57813678873000) true = box19941_18_gram230_right := by decide +kernel

private def box19941_18_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram230_left.bind (run row19941Orientation.signs 32 0xb6a7b754a63074ba60b4b754b6a7a63074ba637560b4b75465326375653274bab6a76375b7546532a63074ba637560b4b7546532b68074ba63758694b754653264b074bab6a76375a0b4b7546052a63265325041403184b0a63074ba43baa3416320b7547453a25360524351a051a3415041403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_18_gram231_run0 : Option (Grid 12) := box19941_18_gram231_run0Rows.map Grid.ofRows
private theorem box19941_18_gram231_run0_eq : (box19941_18_gram230_left.bind (run row19941Orientation.signs 32 0xb6a7b754a63074ba60b4b754b6a7a63074ba637560b4b75465326375653274bab6a76375b7546532a63074ba637560b4b7546532b68074ba63758694b754653264b074bab6a76375a0b4b7546052a63265325041403184b0a63074ba43baa3416320b7547453a25360524351a051a3415041403175ba43baa5b4a1b454b1)) = box19941_18_gram231_run0 := by decide +kernel

private def box19941_18_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram231_run0.bind (run row19941Orientation.signs 31 0xb6a7b754a63074ba60b4b754b6a7a63074ba637560b4b75465326375653274bab6a76375b7546532a63074ba637560b4b7546532b68074ba63758694b754))).map Grid.toRows)
private def box19941_18_gram231_run32 : Option (Grid 12) := box19941_18_gram231_run32Rows.map Grid.ofRows
private theorem box19941_18_gram231_run32_eq : (box19941_18_gram231_run0.bind (run row19941Orientation.signs 31 0xb6a7b754a63074ba60b4b754b6a7a63074ba637560b4b75465326375653274bab6a76375b7546532a63074ba637560b4b7546532b68074ba63758694b754)) = box19941_18_gram231_run32 := by decide +kernel

private theorem box19941_18_gram231_run : box19941_18_gram230_left.bind (run row19941Orientation.signs 63 0xb6a7b754a63074ba60b4b754b6a7a63074ba637560b4b75465326375653274bab6a76375b7546532a63074ba637560b4b7546532b68074ba63758694b754653264b074bab6a76375a0b4b7546052a63265325041403184b0a63074ba43baa3416320b7547453a25360524351a051a3415041403175ba43baa5b4a1b454b1) = box19941_18_gram231_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0xb6a7b754a63074ba60b4b754b6a7a63074ba637560b4b75465326375653274bab6a76375b7546532a63074ba637560b4b7546532b68074ba63758694b754653264b074bab6a76375a0b4b7546052a63265325041403184b0a63074ba43baa3416320b7547453a25360524351a051a3415041403175ba43baa5b4a1b454b1 box19941_18_gram231_run0_eq (box19941_18_gram231_run32_eq)

private def box19941_18_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram231_run32 0 0 3 11 (-103808708221116) false).map Grid.toRows)
private def box19941_18_gram231_left : Option (Grid 12) := box19941_18_gram231_leftRows.map Grid.ofRows
private theorem box19941_18_gram231_left_eq : splitChild? row19941Orientation.signs box19941_18_gram231_run32 0 0 3 11 (-103808708221116) false = box19941_18_gram231_left := by decide +kernel

private def box19941_18_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram231_run32 0 0 3 11 (-103808708221116) true).map Grid.toRows)
private def box19941_18_gram231_right : Option (Grid 12) := box19941_18_gram231_rightRows.map Grid.ofRows
private theorem box19941_18_gram231_right_eq : splitChild? row19941Orientation.signs box19941_18_gram231_run32 0 0 3 11 (-103808708221116) true = box19941_18_gram231_right := by decide +kernel

private def box19941_18_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram231_left.bind (run row19941Orientation.signs 25 0x8094906292719761726184b061b07260b63061b460b49184b65481738073605250b19781b6a7918487b381b370b3b073b731))).map Grid.toRows)
private def box19941_18_gram232_run0 : Option (Grid 12) := box19941_18_gram232_run0Rows.map Grid.ofRows
private theorem box19941_18_gram232_run0_eq : (box19941_18_gram231_left.bind (run row19941Orientation.signs 25 0x8094906292719761726184b061b07260b63061b460b49184b65481738073605250b19781b6a7918487b381b370b3b073b731)) = box19941_18_gram232_run0 := by decide +kernel

private theorem box19941_18_gram232_run : box19941_18_gram231_left.bind (run row19941Orientation.signs 25 0x8094906292719761726184b061b07260b63061b460b49184b65481738073605250b19781b6a7918487b381b370b3b073b731) = box19941_18_gram232_run0 :=
  box19941_18_gram232_run0_eq

def box19941_18_gram232 : Tree 12 := .close 25 0x8094906292719761726184b061b07260b63061b460b49184b65481738073605250b19781b6a7918487b381b370b3b073b731
private theorem box19941_18_gram232_checked : box19941_18_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram231_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram232_run (by decide +kernel)

private def box19941_18_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram231_right.bind (run row19941Orientation.signs 15 0xa263a253a362536263b0b630b6206320321021b560b4a5b3a2b3b073b253))).map Grid.toRows)
private def box19941_18_gram233_run0 : Option (Grid 12) := box19941_18_gram233_run0Rows.map Grid.ofRows
private theorem box19941_18_gram233_run0_eq : (box19941_18_gram231_right.bind (run row19941Orientation.signs 15 0xa263a253a362536263b0b630b6206320321021b560b4a5b3a2b3b073b253)) = box19941_18_gram233_run0 := by decide +kernel

private theorem box19941_18_gram233_run : box19941_18_gram231_right.bind (run row19941Orientation.signs 15 0xa263a253a362536263b0b630b6206320321021b560b4a5b3a2b3b073b253) = box19941_18_gram233_run0 :=
  box19941_18_gram233_run0_eq

def box19941_18_gram233 : Tree 12 := .close 15 0xa263a253a362536263b0b630b6206320321021b560b4a5b3a2b3b073b253
private theorem box19941_18_gram233_checked : box19941_18_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram231_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram233_run (by decide +kernel)

def box19941_18_gram231 : Tree 12 := .split 63 0xb6a7b754a63074ba60b4b754b6a7a63074ba637560b4b75465326375653274bab6a76375b7546532a63074ba637560b4b7546532b68074ba63758694b754653264b074bab6a76375a0b4b7546052a63265325041403184b0a63074ba43baa3416320b7547453a25360524351a051a3415041403175ba43baa5b4a1b454b1 3 11 (-103808708221116) box19941_18_gram232 box19941_18_gram233
private theorem box19941_18_gram231_checked : box19941_18_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram230_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram231_run box19941_18_gram231_left_eq box19941_18_gram231_right_eq box19941_18_gram232_checked box19941_18_gram233_checked

private def box19941_18_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram230_right.bind (run row19941Orientation.signs 32 0x63ba63a5a675a36575b4b65465a3a563a653653264b163b0b6a761b460b4b754b6546152653264b074bab6a7a675637575b4b754a653653274ba637575b4b7546532637575b4653274ba637575b4b754a34174bab754435175ba74baa5b4a1b454b1))).map Grid.toRows)
private def box19941_18_gram234_run0 : Option (Grid 12) := box19941_18_gram234_run0Rows.map Grid.ofRows
private theorem box19941_18_gram234_run0_eq : (box19941_18_gram230_right.bind (run row19941Orientation.signs 32 0x63ba63a5a675a36575b4b65465a3a563a653653264b163b0b6a761b460b4b754b6546152653264b074bab6a7a675637575b4b754a653653274ba637575b4b7546532637575b4653274ba637575b4b754a34174bab754435175ba74baa5b4a1b454b1)) = box19941_18_gram234_run0 := by decide +kernel

private def box19941_18_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram234_run0.bind (run row19941Orientation.signs 17 0x63ba63a5a675a36575b4b65465a3a563a653653264b163b0b6a761b460b4b754b654))).map Grid.toRows)
private def box19941_18_gram234_run32 : Option (Grid 12) := box19941_18_gram234_run32Rows.map Grid.ofRows
private theorem box19941_18_gram234_run32_eq : (box19941_18_gram234_run0.bind (run row19941Orientation.signs 17 0x63ba63a5a675a36575b4b65465a3a563a653653264b163b0b6a761b460b4b754b654)) = box19941_18_gram234_run32 := by decide +kernel

private theorem box19941_18_gram234_run : box19941_18_gram230_right.bind (run row19941Orientation.signs 49 0x63ba63a5a675a36575b4b65465a3a563a653653264b163b0b6a761b460b4b754b6546152653264b074bab6a7a675637575b4b754a653653274ba637575b4b7546532637575b4653274ba637575b4b754a34174bab754435175ba74baa5b4a1b454b1) = box19941_18_gram234_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x63ba63a5a675a36575b4b65465a3a563a653653264b163b0b6a761b460b4b754b6546152653264b074bab6a7a675637575b4b754a653653274ba637575b4b7546532637575b4653274ba637575b4b754a34174bab754435175ba74baa5b4a1b454b1 box19941_18_gram234_run0_eq (box19941_18_gram234_run32_eq)

def box19941_18_gram234 : Tree 12 := .close 49 0x63ba63a5a675a36575b4b65465a3a563a653653264b163b0b6a761b460b4b754b6546152653264b074bab6a7a675637575b4b754a653653274ba637575b4b7546532637575b4653274ba637575b4b754a34174bab754435175ba74baa5b4a1b454b1
private theorem box19941_18_gram234_checked : box19941_18_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram234_run (by decide +kernel)

def box19941_18_gram230 : Tree 12 := .split 38 0xb0736052653250b1632070b4b07360526532b730632074ba70b4605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b73074ba70b4b07365714351b73074ba70b454b1b051b731 4 11 (57813678873000) box19941_18_gram231 box19941_18_gram234
private theorem box19941_18_gram230_checked : box19941_18_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram230_run box19941_18_gram230_left_eq box19941_18_gram230_right_eq box19941_18_gram231_checked box19941_18_gram234_checked

private def box19941_18_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram229_right.bind (run row19941Orientation.signs 16 0x653263206052653250b16320b0736052708165714351504187b381b354b1b731))).map Grid.toRows)
private def box19941_18_gram235_run0 : Option (Grid 12) := box19941_18_gram235_run0Rows.map Grid.ofRows
private theorem box19941_18_gram235_run0_eq : (box19941_18_gram229_right.bind (run row19941Orientation.signs 16 0x653263206052653250b16320b0736052708165714351504187b381b354b1b731)) = box19941_18_gram235_run0 := by decide +kernel

private theorem box19941_18_gram235_run : box19941_18_gram229_right.bind (run row19941Orientation.signs 16 0x653263206052653250b16320b0736052708165714351504187b381b354b1b731) = box19941_18_gram235_run0 :=
  box19941_18_gram235_run0_eq

private def box19941_18_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram235_run0 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram235_left : Option (Grid 12) := box19941_18_gram235_leftRows.map Grid.ofRows
private theorem box19941_18_gram235_left_eq : splitChild? row19941Orientation.signs box19941_18_gram235_run0 0 0 4 11 (57813678873000) false = box19941_18_gram235_left := by decide +kernel

private def box19941_18_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram235_run0 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram235_right : Option (Grid 12) := box19941_18_gram235_rightRows.map Grid.ofRows
private theorem box19941_18_gram235_right_eq : splitChild? row19941Orientation.signs box19941_18_gram235_run0 0 0 4 11 (57813678873000) true = box19941_18_gram235_right := by decide +kernel

private def box19941_18_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram235_left.bind (run row19941Orientation.signs 32 0xa36263b0b630b620637575b460b47453b253a25360526532b341a3415341b041504140316320321043bab6a775b4a653745321536052b6714351b341a34150414031612043baa5b475b4a1b454b1))).map Grid.toRows)
private def box19941_18_gram236_run0 : Option (Grid 12) := box19941_18_gram236_run0Rows.map Grid.ofRows
private theorem box19941_18_gram236_run0_eq : (box19941_18_gram235_left.bind (run row19941Orientation.signs 32 0xa36263b0b630b620637575b460b47453b253a25360526532b341a3415341b041504140316320321043bab6a775b4a653745321536052b6714351b341a34150414031612043baa5b475b4a1b454b1)) = box19941_18_gram236_run0 := by decide +kernel

private def box19941_18_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram236_run0.bind (run row19941Orientation.signs 7 0xa36263b0b630b620637575b460b4))).map Grid.toRows)
private def box19941_18_gram236_run32 : Option (Grid 12) := box19941_18_gram236_run32Rows.map Grid.ofRows
private theorem box19941_18_gram236_run32_eq : (box19941_18_gram236_run0.bind (run row19941Orientation.signs 7 0xa36263b0b630b620637575b460b4)) = box19941_18_gram236_run32 := by decide +kernel

private theorem box19941_18_gram236_run : box19941_18_gram235_left.bind (run row19941Orientation.signs 39 0xa36263b0b630b620637575b460b47453b253a25360526532b341a3415341b041504140316320321043bab6a775b4a653745321536052b6714351b341a34150414031612043baa5b475b4a1b454b1) = box19941_18_gram236_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xa36263b0b630b620637575b460b47453b253a25360526532b341a3415341b041504140316320321043bab6a775b4a653745321536052b6714351b341a34150414031612043baa5b475b4a1b454b1 box19941_18_gram236_run0_eq (box19941_18_gram236_run32_eq)

def box19941_18_gram236 : Tree 12 := .close 39 0xa36263b0b630b620637575b460b47453b253a25360526532b341a3415341b041504140316320321043bab6a775b4a653745321536052b6714351b341a34150414031612043baa5b475b4a1b454b1
private theorem box19941_18_gram236_checked : box19941_18_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram236_run (by decide +kernel)

private def box19941_18_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram235_right.bind (run row19941Orientation.signs 28 0xa36263b060b4b654a263605264b0b6a7a276a6756375a653a25372536532b341a34150414031637575b4435174ba43baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_18_gram237_run0 : Option (Grid 12) := box19941_18_gram237_run0Rows.map Grid.ofRows
private theorem box19941_18_gram237_run0_eq : (box19941_18_gram235_right.bind (run row19941Orientation.signs 28 0xa36263b060b4b654a263605264b0b6a7a276a6756375a653a25372536532b341a34150414031637575b4435174ba43baa5b4a1b454b1b341)) = box19941_18_gram237_run0 := by decide +kernel

private theorem box19941_18_gram237_run : box19941_18_gram235_right.bind (run row19941Orientation.signs 28 0xa36263b060b4b654a263605264b0b6a7a276a6756375a653a25372536532b341a34150414031637575b4435174ba43baa5b4a1b454b1b341) = box19941_18_gram237_run0 :=
  box19941_18_gram237_run0_eq

def box19941_18_gram237 : Tree 12 := .close 28 0xa36263b060b4b654a263605264b0b6a7a276a6756375a653a25372536532b341a34150414031637575b4435174ba43baa5b4a1b454b1b341
private theorem box19941_18_gram237_checked : box19941_18_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram237_run (by decide +kernel)

def box19941_18_gram235 : Tree 12 := .split 16 0x653263206052653250b16320b0736052708165714351504187b381b354b1b731 4 11 (57813678873000) box19941_18_gram236 box19941_18_gram237
private theorem box19941_18_gram235_checked : box19941_18_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram229_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram235_run box19941_18_gram235_left_eq box19941_18_gram235_right_eq box19941_18_gram236_checked box19941_18_gram237_checked

def box19941_18_gram229 : Tree 12 := .split 6 0xb07370b4403174ba43baa2b5 1 11 (103808708221115) box19941_18_gram230 box19941_18_gram235
private theorem box19941_18_gram229_checked : box19941_18_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram225_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram229_run box19941_18_gram229_left_eq box19941_18_gram229_right_eq box19941_18_gram230_checked box19941_18_gram235_checked

def box19941_18_gram225 : Tree 12 := .split 2 0x81b3b731 4 11 (46314921535971) box19941_18_gram226 box19941_18_gram229
private theorem box19941_18_gram225_checked : box19941_18_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram225_run box19941_18_gram225_left_eq box19941_18_gram225_right_eq box19941_18_gram226_checked box19941_18_gram229_checked

private def box19941_18_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram224_right.bind (run row19941Orientation.signs 32 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b2537253536260526532a341502121306320321043b521b5b2535362605265325021213063203210a2b521b5b253))).map Grid.toRows)
private def box19941_18_gram238_run0 : Option (Grid 12) := box19941_18_gram238_run0Rows.map Grid.ofRows
private theorem box19941_18_gram238_run0_eq : (box19941_18_gram224_right.bind (run row19941Orientation.signs 32 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b2537253536260526532a341502121306320321043b521b5b2535362605265325021213063203210a2b521b5b253)) = box19941_18_gram238_run0 := by decide +kernel

private def box19941_18_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram238_run0.bind (run row19941Orientation.signs 2 0xa362a632))).map Grid.toRows)
private def box19941_18_gram238_run32 : Option (Grid 12) := box19941_18_gram238_run32Rows.map Grid.ofRows
private theorem box19941_18_gram238_run32_eq : (box19941_18_gram238_run0.bind (run row19941Orientation.signs 2 0xa362a632)) = box19941_18_gram238_run32 := by decide +kernel

private theorem box19941_18_gram238_run : box19941_18_gram224_right.bind (run row19941Orientation.signs 34 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b2537253536260526532a341502121306320321043b521b5b2535362605265325021213063203210a2b521b5b253) = box19941_18_gram238_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b2537253536260526532a341502121306320321043b521b5b2535362605265325021213063203210a2b521b5b253 box19941_18_gram238_run0_eq (box19941_18_gram238_run32_eq)

def box19941_18_gram238 : Tree 12 := .close 34 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b2537253536260526532a341502121306320321043b521b5b2535362605265325021213063203210a2b521b5b253
private theorem box19941_18_gram238_checked : box19941_18_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram224_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram238_run (by decide +kernel)

def box19941_18_gram224 : Tree 12 := .split 5 0x4351a1b454b1b251b051 3 11 (-92309950884087) box19941_18_gram225 box19941_18_gram238
theorem box19941_18_gram224_checked : box19941_18_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram206_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram224_run box19941_18_gram224_left_eq box19941_18_gram224_right_eq box19941_18_gram225_checked box19941_18_gram238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
