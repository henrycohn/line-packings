module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01.Bounds

/-! # Gram checks for row 13231 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_1_gram27_run : box13231_1_gram1_right.bind (run row13231Orientation.signs 0 0x0) = box13231_1_gram1_right :=
  run_from_zero row13231Orientation.signs 0 box13231_1_gram1_right

private def box13231_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram1_right 0 0 3 4 (62142239410324) false).map Grid.toRows)
private def box13231_1_gram27_left : Option (Grid 12) := box13231_1_gram27_leftRows.map Grid.ofRows
private theorem box13231_1_gram27_left_eq : splitChild? row13231Orientation.signs box13231_1_gram1_right 0 0 3 4 (62142239410324) false = box13231_1_gram27_left := by decide +kernel

private def box13231_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram1_right 0 0 3 4 (62142239410324) true).map Grid.toRows)
private def box13231_1_gram27_right : Option (Grid 12) := box13231_1_gram27_rightRows.map Grid.ofRows
private theorem box13231_1_gram27_right_eq : splitChild? row13231Orientation.signs box13231_1_gram1_right 0 0 3 4 (62142239410324) true = box13231_1_gram27_right := by decide +kernel

private def box13231_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram27_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_1_gram28_run0 : Option (Grid 12) := box13231_1_gram28_run0Rows.map Grid.ofRows
private theorem box13231_1_gram28_run0_eq : (box13231_1_gram27_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_1_gram28_run0 := by decide +kernel

private theorem box13231_1_gram28_run : box13231_1_gram27_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_1_gram28_run0 :=
  box13231_1_gram28_run0_eq

private def box13231_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram28_run0 0 0 4 7 (-59410368418913) false).map Grid.toRows)
private def box13231_1_gram28_left : Option (Grid 12) := box13231_1_gram28_leftRows.map Grid.ofRows
private theorem box13231_1_gram28_left_eq : splitChild? row13231Orientation.signs box13231_1_gram28_run0 0 0 4 7 (-59410368418913) false = box13231_1_gram28_left := by decide +kernel

private def box13231_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram28_run0 0 0 4 7 (-59410368418913) true).map Grid.toRows)
private def box13231_1_gram28_right : Option (Grid 12) := box13231_1_gram28_rightRows.map Grid.ofRows
private theorem box13231_1_gram28_right_eq : splitChild? row13231Orientation.signs box13231_1_gram28_run0 0 0 4 7 (-59410368418913) true = box13231_1_gram28_right := by decide +kernel

private def box13231_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram28_left.bind (run row13231Orientation.signs 4 0xa9b7b1a7ba749174))).map Grid.toRows)
private def box13231_1_gram29_run0 : Option (Grid 12) := box13231_1_gram29_run0Rows.map Grid.ofRows
private theorem box13231_1_gram29_run0_eq : (box13231_1_gram28_left.bind (run row13231Orientation.signs 4 0xa9b7b1a7ba749174)) = box13231_1_gram29_run0 := by decide +kernel

private theorem box13231_1_gram29_run : box13231_1_gram28_left.bind (run row13231Orientation.signs 4 0xa9b7b1a7ba749174) = box13231_1_gram29_run0 :=
  box13231_1_gram29_run0_eq

private def box13231_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram29_run0 0 0 3 4 (38411486819982) false).map Grid.toRows)
private def box13231_1_gram29_left : Option (Grid 12) := box13231_1_gram29_leftRows.map Grid.ofRows
private theorem box13231_1_gram29_left_eq : splitChild? row13231Orientation.signs box13231_1_gram29_run0 0 0 3 4 (38411486819982) false = box13231_1_gram29_left := by decide +kernel

private def box13231_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram29_run0 0 0 3 4 (38411486819982) true).map Grid.toRows)
private def box13231_1_gram29_right : Option (Grid 12) := box13231_1_gram29_rightRows.map Grid.ofRows
private theorem box13231_1_gram29_right_eq : splitChild? row13231Orientation.signs box13231_1_gram29_run0 0 0 3 4 (38411486819982) true = box13231_1_gram29_right := by decide +kernel

private def box13231_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram29_left.bind (run row13231Orientation.signs 13 0x40719374704351209384b054705454b384738453754350434031))).map Grid.toRows)
private def box13231_1_gram30_run0 : Option (Grid 12) := box13231_1_gram30_run0Rows.map Grid.ofRows
private theorem box13231_1_gram30_run0_eq : (box13231_1_gram29_left.bind (run row13231Orientation.signs 13 0x40719374704351209384b054705454b384738453754350434031)) = box13231_1_gram30_run0 := by decide +kernel

private theorem box13231_1_gram30_run : box13231_1_gram29_left.bind (run row13231Orientation.signs 13 0x40719374704351209384b054705454b384738453754350434031) = box13231_1_gram30_run0 :=
  box13231_1_gram30_run0_eq

private def box13231_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram30_run0 0 0 4 7 (-81775185513550) false).map Grid.toRows)
private def box13231_1_gram30_left : Option (Grid 12) := box13231_1_gram30_leftRows.map Grid.ofRows
private theorem box13231_1_gram30_left_eq : splitChild? row13231Orientation.signs box13231_1_gram30_run0 0 0 4 7 (-81775185513550) false = box13231_1_gram30_left := by decide +kernel

private def box13231_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram30_run0 0 0 4 7 (-81775185513550) true).map Grid.toRows)
private def box13231_1_gram30_right : Option (Grid 12) := box13231_1_gram30_rightRows.map Grid.ofRows
private theorem box13231_1_gram30_right_eq : splitChild? row13231Orientation.signs box13231_1_gram30_run0 0 0 4 7 (-81775185513550) true = box13231_1_gram30_right := by decide +kernel

private def box13231_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram30_left.bind (run row13231Orientation.signs 16 0x6120b3a75384a35454b36052a5b7b3a75043a3b4b6a46497ba74a974b1745174))).map Grid.toRows)
private def box13231_1_gram31_run0 : Option (Grid 12) := box13231_1_gram31_run0Rows.map Grid.ofRows
private theorem box13231_1_gram31_run0_eq : (box13231_1_gram30_left.bind (run row13231Orientation.signs 16 0x6120b3a75384a35454b36052a5b7b3a75043a3b4b6a46497ba74a974b1745174)) = box13231_1_gram31_run0 := by decide +kernel

private theorem box13231_1_gram31_run : box13231_1_gram30_left.bind (run row13231Orientation.signs 16 0x6120b3a75384a35454b36052a5b7b3a75043a3b4b6a46497ba74a974b1745174) = box13231_1_gram31_run0 :=
  box13231_1_gram31_run0_eq

private def box13231_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram31_run0 0 0 3 4 (26546110524811) false).map Grid.toRows)
private def box13231_1_gram31_left : Option (Grid 12) := box13231_1_gram31_leftRows.map Grid.ofRows
private theorem box13231_1_gram31_left_eq : splitChild? row13231Orientation.signs box13231_1_gram31_run0 0 0 3 4 (26546110524811) false = box13231_1_gram31_left := by decide +kernel

private def box13231_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram31_run0 0 0 3 4 (26546110524811) true).map Grid.toRows)
private def box13231_1_gram31_right : Option (Grid 12) := box13231_1_gram31_rightRows.map Grid.ofRows
private theorem box13231_1_gram31_right_eq : splitChild? row13231Orientation.signs box13231_1_gram31_run0 0 0 3 4 (26546110524811) true = box13231_1_gram31_right := by decide +kernel

private def box13231_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram31_left.bind (run row13231Orientation.signs 32 0x90a6a97460a397439043605265a1a0719071407163b9a5b7b3a7b697a1b4a0b4639461949384a35454b384738453b94397437543b143914371435143704350434031))).map Grid.toRows)
private def box13231_1_gram32_run0 : Option (Grid 12) := box13231_1_gram32_run0Rows.map Grid.ofRows
private theorem box13231_1_gram32_run0_eq : (box13231_1_gram31_left.bind (run row13231Orientation.signs 32 0x90a6a97460a397439043605265a1a0719071407163b9a5b7b3a7b697a1b4a0b4639461949384a35454b384738453b94397437543b143914371435143704350434031)) = box13231_1_gram32_run0 := by decide +kernel

private def box13231_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram32_run0.bind (run row13231Orientation.signs 1 0x90a6))).map Grid.toRows)
private def box13231_1_gram32_run32 : Option (Grid 12) := box13231_1_gram32_run32Rows.map Grid.ofRows
private theorem box13231_1_gram32_run32_eq : (box13231_1_gram32_run0.bind (run row13231Orientation.signs 1 0x90a6)) = box13231_1_gram32_run32 := by decide +kernel

private theorem box13231_1_gram32_run : box13231_1_gram31_left.bind (run row13231Orientation.signs 33 0x90a6a97460a397439043605265a1a0719071407163b9a5b7b3a7b697a1b4a0b4639461949384a35454b384738453b94397437543b143914371435143704350434031) = box13231_1_gram32_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0x90a6a97460a397439043605265a1a0719071407163b9a5b7b3a7b697a1b4a0b4639461949384a35454b384738453b94397437543b143914371435143704350434031 box13231_1_gram32_run0_eq (box13231_1_gram32_run32_eq)

def box13231_1_gram32 : Tree 12 := .close 33 0x90a6a97460a397439043605265a1a0719071407163b9a5b7b3a7b697a1b4a0b4639461949384a35454b384738453b94397437543b143914371435143704350434031
private theorem box13231_1_gram32_checked : box13231_1_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram32_run (by decide +kernel)

private def box13231_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram31_right.bind (run row13231Orientation.signs 14 0xa29692b3b943a251b2502150b3a7a1b4a35454b35143b04350434031))).map Grid.toRows)
private def box13231_1_gram33_run0 : Option (Grid 12) := box13231_1_gram33_run0Rows.map Grid.ofRows
private theorem box13231_1_gram33_run0_eq : (box13231_1_gram31_right.bind (run row13231Orientation.signs 14 0xa29692b3b943a251b2502150b3a7a1b4a35454b35143b04350434031)) = box13231_1_gram33_run0 := by decide +kernel

private theorem box13231_1_gram33_run : box13231_1_gram31_right.bind (run row13231Orientation.signs 14 0xa29692b3b943a251b2502150b3a7a1b4a35454b35143b04350434031) = box13231_1_gram33_run0 :=
  box13231_1_gram33_run0_eq

def box13231_1_gram33 : Tree 12 := .close 14 0xa29692b3b943a251b2502150b3a7a1b4a35454b35143b04350434031
private theorem box13231_1_gram33_checked : box13231_1_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram33_run (by decide +kernel)

def box13231_1_gram31 : Tree 12 := .split 16 0x6120b3a75384a35454b36052a5b7b3a75043a3b4b6a46497ba74a974b1745174 3 4 (26546110524811) box13231_1_gram32 box13231_1_gram33
private theorem box13231_1_gram31_checked : box13231_1_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram31_run box13231_1_gram31_left_eq box13231_1_gram31_right_eq box13231_1_gram32_checked box13231_1_gram33_checked

private def box13231_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram30_right.bind (run row13231Orientation.signs 7 0x8374748384534385538453748473))).map Grid.toRows)
private def box13231_1_gram34_run0 : Option (Grid 12) := box13231_1_gram34_run0Rows.map Grid.ofRows
private theorem box13231_1_gram34_run0_eq : (box13231_1_gram30_right.bind (run row13231Orientation.signs 7 0x8374748384534385538453748473)) = box13231_1_gram34_run0 := by decide +kernel

private theorem box13231_1_gram34_run : box13231_1_gram30_right.bind (run row13231Orientation.signs 7 0x8374748384534385538453748473) = box13231_1_gram34_run0 :=
  box13231_1_gram34_run0_eq

def box13231_1_gram34 : Tree 12 := .close 7 0x8374748384534385538453748473
private theorem box13231_1_gram34_checked : box13231_1_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram34_run (by decide +kernel)

def box13231_1_gram30 : Tree 12 := .split 13 0x40719374704351209384b054705454b384738453754350434031 4 7 (-81775185513550) box13231_1_gram31 box13231_1_gram34
private theorem box13231_1_gram30_checked : box13231_1_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram30_run box13231_1_gram30_left_eq box13231_1_gram30_right_eq box13231_1_gram31_checked box13231_1_gram34_checked

private def box13231_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram29_right.bind (run row13231Orientation.signs 12 0xa3546052a5b775435043514054b35043b041a04190414031))).map Grid.toRows)
private def box13231_1_gram35_run0 : Option (Grid 12) := box13231_1_gram35_run0Rows.map Grid.ofRows
private theorem box13231_1_gram35_run0_eq : (box13231_1_gram29_right.bind (run row13231Orientation.signs 12 0xa3546052a5b775435043514054b35043b041a04190414031)) = box13231_1_gram35_run0 := by decide +kernel

private theorem box13231_1_gram35_run : box13231_1_gram29_right.bind (run row13231Orientation.signs 12 0xa3546052a5b775435043514054b35043b041a04190414031) = box13231_1_gram35_run0 :=
  box13231_1_gram35_run0_eq

private def box13231_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram35_run0 0 0 4 7 (-81775185513550) false).map Grid.toRows)
private def box13231_1_gram35_left : Option (Grid 12) := box13231_1_gram35_leftRows.map Grid.ofRows
private theorem box13231_1_gram35_left_eq : splitChild? row13231Orientation.signs box13231_1_gram35_run0 0 0 4 7 (-81775185513550) false = box13231_1_gram35_left := by decide +kernel

private def box13231_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram35_run0 0 0 4 7 (-81775185513550) true).map Grid.toRows)
private def box13231_1_gram35_right : Option (Grid 12) := box13231_1_gram35_rightRows.map Grid.ofRows
private theorem box13231_1_gram35_right_eq : splitChild? row13231Orientation.signs box13231_1_gram35_run0 0 0 4 7 (-81775185513550) true = box13231_1_gram35_right := by decide +kernel

private def box13231_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram35_left.bind (run row13231Orientation.signs 32 0x80949052504292b092a642a690a6a2969285a0b495a4b25482546052a251425021505143b04350434251a5b7b3a7a35454b342b375435143b3a7a35454b38043a5b7b3a76497a3b4a1b4b9a4ba74a974b374a374b174a074907484737043))).map Grid.toRows)
private def box13231_1_gram36_run0 : Option (Grid 12) := box13231_1_gram36_run0Rows.map Grid.ofRows
private theorem box13231_1_gram36_run0_eq : (box13231_1_gram35_left.bind (run row13231Orientation.signs 32 0x80949052504292b092a642a690a6a2969285a0b495a4b25482546052a251425021505143b04350434251a5b7b3a7a35454b342b375435143b3a7a35454b38043a5b7b3a76497a3b4a1b4b9a4ba74a974b374a374b174a074907484737043)) = box13231_1_gram36_run0 := by decide +kernel

private def box13231_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram36_run0.bind (run row13231Orientation.signs 15 0x80949052504292b092a642a690a6a2969285a0b495a4b25482546052a251))).map Grid.toRows)
private def box13231_1_gram36_run32 : Option (Grid 12) := box13231_1_gram36_run32Rows.map Grid.ofRows
private theorem box13231_1_gram36_run32_eq : (box13231_1_gram36_run0.bind (run row13231Orientation.signs 15 0x80949052504292b092a642a690a6a2969285a0b495a4b25482546052a251)) = box13231_1_gram36_run32 := by decide +kernel

private theorem box13231_1_gram36_run : box13231_1_gram35_left.bind (run row13231Orientation.signs 47 0x80949052504292b092a642a690a6a2969285a0b495a4b25482546052a251425021505143b04350434251a5b7b3a7a35454b342b375435143b3a7a35454b38043a5b7b3a76497a3b4a1b4b9a4ba74a974b374a374b174a074907484737043) = box13231_1_gram36_run32 :=
  run_from_eq row13231Orientation.signs 32 15 0x80949052504292b092a642a690a6a2969285a0b495a4b25482546052a251425021505143b04350434251a5b7b3a7a35454b342b375435143b3a7a35454b38043a5b7b3a76497a3b4a1b4b9a4ba74a974b374a374b174a074907484737043 box13231_1_gram36_run0_eq (box13231_1_gram36_run32_eq)

def box13231_1_gram36 : Tree 12 := .close 47 0x80949052504292b092a642a690a6a2969285a0b495a4b25482546052a251425021505143b04350434251a5b7b3a7a35454b342b375435143b3a7a35454b38043a5b7b3a76497a3b4a1b4b9a4ba74a974b374a374b174a074907484737043
private theorem box13231_1_gram36_checked : box13231_1_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram36_run (by decide +kernel)

private def box13231_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram35_right.bind (run row13231Orientation.signs 14 0x4310409790a6a09660a776a4769064a890a6a974a074907484737043))).map Grid.toRows)
private def box13231_1_gram37_run0 : Option (Grid 12) := box13231_1_gram37_run0Rows.map Grid.ofRows
private theorem box13231_1_gram37_run0_eq : (box13231_1_gram35_right.bind (run row13231Orientation.signs 14 0x4310409790a6a09660a776a4769064a890a6a974a074907484737043)) = box13231_1_gram37_run0 := by decide +kernel

private theorem box13231_1_gram37_run : box13231_1_gram35_right.bind (run row13231Orientation.signs 14 0x4310409790a6a09660a776a4769064a890a6a974a074907484737043) = box13231_1_gram37_run0 :=
  box13231_1_gram37_run0_eq

def box13231_1_gram37 : Tree 12 := .close 14 0x4310409790a6a09660a776a4769064a890a6a974a074907484737043
private theorem box13231_1_gram37_checked : box13231_1_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram37_run (by decide +kernel)

def box13231_1_gram35 : Tree 12 := .split 12 0xa3546052a5b775435043514054b35043b041a04190414031 4 7 (-81775185513550) box13231_1_gram36 box13231_1_gram37
private theorem box13231_1_gram35_checked : box13231_1_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box13231_1_gram35_run box13231_1_gram35_left_eq box13231_1_gram35_right_eq box13231_1_gram36_checked box13231_1_gram37_checked

def box13231_1_gram29 : Tree 12 := .split 4 0xa9b7b1a7ba749174 3 4 (38411486819982) box13231_1_gram30 box13231_1_gram35
private theorem box13231_1_gram29_checked : box13231_1_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram29_run box13231_1_gram29_left_eq box13231_1_gram29_right_eq box13231_1_gram30_checked box13231_1_gram35_checked

private def box13231_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram28_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_1_gram38_run0 : Option (Grid 12) := box13231_1_gram38_run0Rows.map Grid.ofRows
private theorem box13231_1_gram38_run0_eq : (box13231_1_gram28_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_1_gram38_run0 := by decide +kernel

private theorem box13231_1_gram38_run : box13231_1_gram28_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_1_gram38_run0 :=
  box13231_1_gram38_run0_eq

def box13231_1_gram38 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_1_gram38_checked : box13231_1_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram38_run (by decide +kernel)

def box13231_1_gram28 : Tree 12 := .split 1 0x54b3 4 7 (-59410368418913) box13231_1_gram29 box13231_1_gram38
private theorem box13231_1_gram28_checked : box13231_1_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram28_run box13231_1_gram28_left_eq box13231_1_gram28_right_eq box13231_1_gram29_checked box13231_1_gram38_checked

private theorem box13231_1_gram39_run : box13231_1_gram27_right.bind (run row13231Orientation.signs 0 0x0) = box13231_1_gram27_right :=
  run_from_zero row13231Orientation.signs 0 box13231_1_gram27_right

private def box13231_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram27_right 0 0 4 7 (-59410368418913) false).map Grid.toRows)
private def box13231_1_gram39_left : Option (Grid 12) := box13231_1_gram39_leftRows.map Grid.ofRows
private theorem box13231_1_gram39_left_eq : splitChild? row13231Orientation.signs box13231_1_gram27_right 0 0 4 7 (-59410368418913) false = box13231_1_gram39_left := by decide +kernel

private def box13231_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram27_right 0 0 4 7 (-59410368418913) true).map Grid.toRows)
private def box13231_1_gram39_right : Option (Grid 12) := box13231_1_gram39_rightRows.map Grid.ofRows
private theorem box13231_1_gram39_right_eq : splitChild? row13231Orientation.signs box13231_1_gram27_right 0 0 4 7 (-59410368418913) true = box13231_1_gram39_right := by decide +kernel

private def box13231_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_1_gram40_run0 : Option (Grid 12) := box13231_1_gram40_run0Rows.map Grid.ofRows
private theorem box13231_1_gram40_run0_eq : (box13231_1_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74)) = box13231_1_gram40_run0 := by decide +kernel

private theorem box13231_1_gram40_run : box13231_1_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74) = box13231_1_gram40_run0 :=
  box13231_1_gram40_run0_eq

private def box13231_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram40_run0 0 0 3 4 (85872992000666) false).map Grid.toRows)
private def box13231_1_gram40_left : Option (Grid 12) := box13231_1_gram40_leftRows.map Grid.ofRows
private theorem box13231_1_gram40_left_eq : splitChild? row13231Orientation.signs box13231_1_gram40_run0 0 0 3 4 (85872992000666) false = box13231_1_gram40_left := by decide +kernel

private def box13231_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram40_run0 0 0 3 4 (85872992000666) true).map Grid.toRows)
private def box13231_1_gram40_right : Option (Grid 12) := box13231_1_gram40_rightRows.map Grid.ofRows
private theorem box13231_1_gram40_right_eq : splitChild? row13231Orientation.signs box13231_1_gram40_run0 0 0 3 4 (85872992000666) true = box13231_1_gram40_right := by decide +kernel

private def box13231_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031))).map Grid.toRows)
private def box13231_1_gram41_run0 : Option (Grid 12) := box13231_1_gram41_run0Rows.map Grid.ofRows
private theorem box13231_1_gram41_run0_eq : (box13231_1_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031)) = box13231_1_gram41_run0 := by decide +kernel

private theorem box13231_1_gram41_run : box13231_1_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031) = box13231_1_gram41_run0 :=
  box13231_1_gram41_run0_eq

private def box13231_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram41_run0 0 0 4 7 (-81775185513550) false).map Grid.toRows)
private def box13231_1_gram41_left : Option (Grid 12) := box13231_1_gram41_leftRows.map Grid.ofRows
private theorem box13231_1_gram41_left_eq : splitChild? row13231Orientation.signs box13231_1_gram41_run0 0 0 4 7 (-81775185513550) false = box13231_1_gram41_left := by decide +kernel

private def box13231_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram41_run0 0 0 4 7 (-81775185513550) true).map Grid.toRows)
private def box13231_1_gram41_right : Option (Grid 12) := box13231_1_gram41_rightRows.map Grid.ofRows
private theorem box13231_1_gram41_right_eq : splitChild? row13231Orientation.signs box13231_1_gram41_run0 0 0 4 7 (-81775185513550) true = box13231_1_gram41_right := by decide +kernel

private def box13231_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram41_left.bind (run row13231Orientation.signs 8 0x54b392a6a296a3b4b9a4ba74a974b374))).map Grid.toRows)
private def box13231_1_gram42_run0 : Option (Grid 12) := box13231_1_gram42_run0Rows.map Grid.ofRows
private theorem box13231_1_gram42_run0_eq : (box13231_1_gram41_left.bind (run row13231Orientation.signs 8 0x54b392a6a296a3b4b9a4ba74a974b374)) = box13231_1_gram42_run0 := by decide +kernel

private theorem box13231_1_gram42_run : box13231_1_gram41_left.bind (run row13231Orientation.signs 8 0x54b392a6a296a3b4b9a4ba74a974b374) = box13231_1_gram42_run0 :=
  box13231_1_gram42_run0_eq

private def box13231_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram42_run0 0 0 3 4 (74007615705495) false).map Grid.toRows)
private def box13231_1_gram42_left : Option (Grid 12) := box13231_1_gram42_leftRows.map Grid.ofRows
private theorem box13231_1_gram42_left_eq : splitChild? row13231Orientation.signs box13231_1_gram42_run0 0 0 3 4 (74007615705495) false = box13231_1_gram42_left := by decide +kernel

private def box13231_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram42_run0 0 0 3 4 (74007615705495) true).map Grid.toRows)
private def box13231_1_gram42_right : Option (Grid 12) := box13231_1_gram42_rightRows.map Grid.ofRows
private theorem box13231_1_gram42_right_eq : splitChild? row13231Orientation.signs box13231_1_gram42_run0 0 0 3 4 (74007615705495) true = box13231_1_gram42_right := by decide +kernel

private def box13231_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram42_left.bind (run row13231Orientation.signs 18 0x32baa296a3b4a2b392b3b25332b0b250b3a7a3949384a374b0748473b043704350434031))).map Grid.toRows)
private def box13231_1_gram43_run0 : Option (Grid 12) := box13231_1_gram43_run0Rows.map Grid.ofRows
private theorem box13231_1_gram43_run0_eq : (box13231_1_gram42_left.bind (run row13231Orientation.signs 18 0x32baa296a3b4a2b392b3b25332b0b250b3a7a3949384a374b0748473b043704350434031)) = box13231_1_gram43_run0 := by decide +kernel

private theorem box13231_1_gram43_run : box13231_1_gram42_left.bind (run row13231Orientation.signs 18 0x32baa296a3b4a2b392b3b25332b0b250b3a7a3949384a374b0748473b043704350434031) = box13231_1_gram43_run0 :=
  box13231_1_gram43_run0_eq

def box13231_1_gram43 : Tree 12 := .close 18 0x32baa296a3b4a2b392b3b25332b0b250b3a7a3949384a374b0748473b043704350434031
private theorem box13231_1_gram43_checked : box13231_1_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram43_run (by decide +kernel)

private def box13231_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram42_right.bind (run row13231Orientation.signs 29 0x321032ba32b9219792a6a296a3b4a2b392b3b25332b072a032a0b250a230b3a7a3b4a0b49384b374a3749174b07484737143b043704350434031))).map Grid.toRows)
private def box13231_1_gram44_run0 : Option (Grid 12) := box13231_1_gram44_run0Rows.map Grid.ofRows
private theorem box13231_1_gram44_run0_eq : (box13231_1_gram42_right.bind (run row13231Orientation.signs 29 0x321032ba32b9219792a6a296a3b4a2b392b3b25332b072a032a0b250a230b3a7a3b4a0b49384b374a3749174b07484737143b043704350434031)) = box13231_1_gram44_run0 := by decide +kernel

private theorem box13231_1_gram44_run : box13231_1_gram42_right.bind (run row13231Orientation.signs 29 0x321032ba32b9219792a6a296a3b4a2b392b3b25332b072a032a0b250a230b3a7a3b4a0b49384b374a3749174b07484737143b043704350434031) = box13231_1_gram44_run0 :=
  box13231_1_gram44_run0_eq

def box13231_1_gram44 : Tree 12 := .close 29 0x321032ba32b9219792a6a296a3b4a2b392b3b25332b072a032a0b250a230b3a7a3b4a0b49384b374a3749174b07484737143b043704350434031
private theorem box13231_1_gram44_checked : box13231_1_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram42_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram44_run (by decide +kernel)

def box13231_1_gram42 : Tree 12 := .split 8 0x54b392a6a296a3b4b9a4ba74a974b374 3 4 (74007615705495) box13231_1_gram43 box13231_1_gram44
private theorem box13231_1_gram42_checked : box13231_1_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram42_run box13231_1_gram42_left_eq box13231_1_gram42_right_eq box13231_1_gram43_checked box13231_1_gram44_checked

private def box13231_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram41_right.bind (run row13231Orientation.signs 32 0x905250429532324042a6a29692a495b342535043927172a03240b3a742a6a296a394a374937454b3927172a092a6a296a3b4a0b49384ba74a974b3749174b0749074847371437043))).map Grid.toRows)
private def box13231_1_gram45_run0 : Option (Grid 12) := box13231_1_gram45_run0Rows.map Grid.ofRows
private theorem box13231_1_gram45_run0_eq : (box13231_1_gram41_right.bind (run row13231Orientation.signs 32 0x905250429532324042a6a29692a495b342535043927172a03240b3a742a6a296a394a374937454b3927172a092a6a296a3b4a0b49384ba74a974b3749174b0749074847371437043)) = box13231_1_gram45_run0 := by decide +kernel

private def box13231_1_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram45_run0.bind (run row13231Orientation.signs 4 0x9052504295323240))).map Grid.toRows)
private def box13231_1_gram45_run32 : Option (Grid 12) := box13231_1_gram45_run32Rows.map Grid.ofRows
private theorem box13231_1_gram45_run32_eq : (box13231_1_gram45_run0.bind (run row13231Orientation.signs 4 0x9052504295323240)) = box13231_1_gram45_run32 := by decide +kernel

private theorem box13231_1_gram45_run : box13231_1_gram41_right.bind (run row13231Orientation.signs 36 0x905250429532324042a6a29692a495b342535043927172a03240b3a742a6a296a394a374937454b3927172a092a6a296a3b4a0b49384ba74a974b3749174b0749074847371437043) = box13231_1_gram45_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x905250429532324042a6a29692a495b342535043927172a03240b3a742a6a296a394a374937454b3927172a092a6a296a3b4a0b49384ba74a974b3749174b0749074847371437043 box13231_1_gram45_run0_eq (box13231_1_gram45_run32_eq)

def box13231_1_gram45 : Tree 12 := .close 36 0x905250429532324042a6a29692a495b342535043927172a03240b3a742a6a296a394a374937454b3927172a092a6a296a3b4a0b49384ba74a974b3749174b0749074847371437043
private theorem box13231_1_gram45_checked : box13231_1_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram45_run (by decide +kernel)

def box13231_1_gram41 : Tree 12 := .split 6 0x72304210b043704390414031 4 7 (-81775185513550) box13231_1_gram42 box13231_1_gram45
private theorem box13231_1_gram41_checked : box13231_1_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram41_run box13231_1_gram41_left_eq box13231_1_gram41_right_eq box13231_1_gram42_checked box13231_1_gram45_checked

private def box13231_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram40_right.bind (run row13231Orientation.signs 8 0x70838043403143108473403143104031))).map Grid.toRows)
private def box13231_1_gram46_run0 : Option (Grid 12) := box13231_1_gram46_run0Rows.map Grid.ofRows
private theorem box13231_1_gram46_run0_eq : (box13231_1_gram40_right.bind (run row13231Orientation.signs 8 0x70838043403143108473403143104031)) = box13231_1_gram46_run0 := by decide +kernel

private theorem box13231_1_gram46_run : box13231_1_gram40_right.bind (run row13231Orientation.signs 8 0x70838043403143108473403143104031) = box13231_1_gram46_run0 :=
  box13231_1_gram46_run0_eq

private def box13231_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram46_run0 0 0 4 7 (-81775185513550) false).map Grid.toRows)
private def box13231_1_gram46_left : Option (Grid 12) := box13231_1_gram46_leftRows.map Grid.ofRows
private theorem box13231_1_gram46_left_eq : splitChild? row13231Orientation.signs box13231_1_gram46_run0 0 0 4 7 (-81775185513550) false = box13231_1_gram46_left := by decide +kernel

private def box13231_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram46_run0 0 0 4 7 (-81775185513550) true).map Grid.toRows)
private def box13231_1_gram46_right : Option (Grid 12) := box13231_1_gram46_rightRows.map Grid.ofRows
private theorem box13231_1_gram46_right_eq : splitChild? row13231Orientation.signs box13231_1_gram46_run0 0 0 4 7 (-81775185513550) true = box13231_1_gram46_right := by decide +kernel

private def box13231_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram46_left.bind (run row13231Orientation.signs 22 0x4320429792a642a6a296927172a0a23072306497a296a0b4ba74a974a3749174b0747143b043704340314310))).map Grid.toRows)
private def box13231_1_gram47_run0 : Option (Grid 12) := box13231_1_gram47_run0Rows.map Grid.ofRows
private theorem box13231_1_gram47_run0_eq : (box13231_1_gram46_left.bind (run row13231Orientation.signs 22 0x4320429792a642a6a296927172a0a23072306497a296a0b4ba74a974a3749174b0747143b043704340314310)) = box13231_1_gram47_run0 := by decide +kernel

private theorem box13231_1_gram47_run : box13231_1_gram46_left.bind (run row13231Orientation.signs 22 0x4320429792a642a6a296927172a0a23072306497a296a0b4ba74a974a3749174b0747143b043704340314310) = box13231_1_gram47_run0 :=
  box13231_1_gram47_run0_eq

def box13231_1_gram47 : Tree 12 := .close 22 0x4320429792a642a6a296927172a0a23072306497a296a0b4ba74a974a3749174b0747143b043704340314310
private theorem box13231_1_gram47_checked : box13231_1_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram47_run (by decide +kernel)

private def box13231_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram46_right.bind (run row13231Orientation.signs 18 0x3120219792a672a0a2307230a296a0b4a3949384ba74a9749174b07484737143b0437043))).map Grid.toRows)
private def box13231_1_gram48_run0 : Option (Grid 12) := box13231_1_gram48_run0Rows.map Grid.ofRows
private theorem box13231_1_gram48_run0_eq : (box13231_1_gram46_right.bind (run row13231Orientation.signs 18 0x3120219792a672a0a2307230a296a0b4a3949384ba74a9749174b07484737143b0437043)) = box13231_1_gram48_run0 := by decide +kernel

private theorem box13231_1_gram48_run : box13231_1_gram46_right.bind (run row13231Orientation.signs 18 0x3120219792a672a0a2307230a296a0b4a3949384ba74a9749174b07484737143b0437043) = box13231_1_gram48_run0 :=
  box13231_1_gram48_run0_eq

def box13231_1_gram48 : Tree 12 := .close 18 0x3120219792a672a0a2307230a296a0b4a3949384ba74a9749174b07484737143b0437043
private theorem box13231_1_gram48_checked : box13231_1_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram48_run (by decide +kernel)

def box13231_1_gram46 : Tree 12 := .split 8 0x70838043403143108473403143104031 4 7 (-81775185513550) box13231_1_gram47 box13231_1_gram48
private theorem box13231_1_gram46_checked : box13231_1_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box13231_1_gram46_run box13231_1_gram46_left_eq box13231_1_gram46_right_eq box13231_1_gram47_checked box13231_1_gram48_checked

def box13231_1_gram40 : Tree 12 := .split 4 0xb041a9b7b1a7ba74 3 4 (85872992000666) box13231_1_gram41 box13231_1_gram46
private theorem box13231_1_gram40_checked : box13231_1_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram40_run box13231_1_gram40_left_eq box13231_1_gram40_right_eq box13231_1_gram41_checked box13231_1_gram46_checked

private def box13231_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_1_gram49_run0 : Option (Grid 12) := box13231_1_gram49_run0Rows.map Grid.ofRows
private theorem box13231_1_gram49_run0_eq : (box13231_1_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_1_gram49_run0 := by decide +kernel

private theorem box13231_1_gram49_run : box13231_1_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_1_gram49_run0 :=
  box13231_1_gram49_run0_eq

def box13231_1_gram49 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_1_gram49_checked : box13231_1_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram49_run (by decide +kernel)

def box13231_1_gram39 : Tree 12 := .split 0 0x0 4 7 (-59410368418913) box13231_1_gram40 box13231_1_gram49
private theorem box13231_1_gram39_checked : box13231_1_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box13231_1_gram39_run box13231_1_gram39_left_eq box13231_1_gram39_right_eq box13231_1_gram40_checked box13231_1_gram49_checked

def box13231_1_gram27 : Tree 12 := .split 0 0x0 3 4 (62142239410324) box13231_1_gram28 box13231_1_gram39
theorem box13231_1_gram27_checked : box13231_1_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_1_gram27_run box13231_1_gram27_left_eq box13231_1_gram27_right_eq box13231_1_gram28_checked box13231_1_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
