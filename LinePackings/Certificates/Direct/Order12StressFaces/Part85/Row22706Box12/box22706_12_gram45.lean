module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.Bounds

/-! # Gram checks for row 22706 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram37_right.bind (run row22706Orientation.signs 9 0xb2a68073a64070a4a253a051a754a1544051))).map Grid.toRows)
private def box22706_12_gram45_run0 : Option (Grid 12) := box22706_12_gram45_run0Rows.map Grid.ofRows
private theorem box22706_12_gram45_run0_eq : (box22706_12_gram37_right.bind (run row22706Orientation.signs 9 0xb2a68073a64070a4a253a051a754a1544051)) = box22706_12_gram45_run0 := by decide +kernel

private theorem box22706_12_gram45_run : box22706_12_gram37_right.bind (run row22706Orientation.signs 9 0xb2a68073a64070a4a253a051a754a1544051) = box22706_12_gram45_run0 :=
  box22706_12_gram45_run0_eq

private def box22706_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram45_run0 0 0 0 5 (200047280141615) false).map Grid.toRows)
private def box22706_12_gram45_left : Option (Grid 12) := box22706_12_gram45_leftRows.map Grid.ofRows
private theorem box22706_12_gram45_left_eq : splitChild? row22706Orientation.signs box22706_12_gram45_run0 0 0 0 5 (200047280141615) false = box22706_12_gram45_left := by decide +kernel

private def box22706_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram45_run0 0 0 0 5 (200047280141615) true).map Grid.toRows)
private def box22706_12_gram45_right : Option (Grid 12) := box22706_12_gram45_rightRows.map Grid.ofRows
private theorem box22706_12_gram45_right_eq : splitChild? row22706Orientation.signs box22706_12_gram45_run0 0 0 0 5 (200047280141615) true = box22706_12_gram45_right := by decide +kernel

private def box22706_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram45_left.bind (run row22706Orientation.signs 32 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a2b4a0b940b296b064b083b3a26052b9a0b4a06540b296b064b083b3a2b9a0b4a0b296b064b9a0b4a0649071a470a4a754b083a2538053b3a2853275328571827192a0a9403210b2a6b4a571a4b583a253b3a26052a3517351a05140513250215065405310))).map Grid.toRows)
private def box22706_12_gram46_run0 : Option (Grid 12) := box22706_12_gram46_run0Rows.map Grid.ofRows
private theorem box22706_12_gram46_run0_eq : (box22706_12_gram45_left.bind (run row22706Orientation.signs 32 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a2b4a0b940b296b064b083b3a26052b9a0b4a06540b296b064b083b3a2b9a0b4a0b296b064b9a0b4a0649071a470a4a754b083a2538053b3a2853275328571827192a0a9403210b2a6b4a571a4b583a253b3a26052a3517351a05140513250215065405310)) = box22706_12_gram46_run0 := by decide +kernel

private def box22706_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram46_run0.bind (run row22706Orientation.signs 32 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a2b4a0b940b296b064b083b3a26052b9a0b4a06540b296b064b083b3a2b9a0b4a0b296b064))).map Grid.toRows)
private def box22706_12_gram46_run32 : Option (Grid 12) := box22706_12_gram46_run32Rows.map Grid.ofRows
private theorem box22706_12_gram46_run32_eq : (box22706_12_gram46_run0.bind (run row22706Orientation.signs 32 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a2b4a0b940b296b064b083b3a26052b9a0b4a06540b296b064b083b3a2b9a0b4a0b296b064)) = box22706_12_gram46_run32 := by decide +kernel

private def box22706_12_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram46_run32.bind (run row22706Orientation.signs 27 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490))).map Grid.toRows)
private def box22706_12_gram46_run64 : Option (Grid 12) := box22706_12_gram46_run64Rows.map Grid.ofRows
private theorem box22706_12_gram46_run64_eq : (box22706_12_gram46_run32.bind (run row22706Orientation.signs 27 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490)) = box22706_12_gram46_run64 := by decide +kernel

private theorem box22706_12_gram46_run : box22706_12_gram45_left.bind (run row22706Orientation.signs 91 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a2b4a0b940b296b064b083b3a26052b9a0b4a06540b296b064b083b3a2b9a0b4a0b296b064b9a0b4a0649071a470a4a754b083a2538053b3a2853275328571827192a0a9403210b2a6b4a571a4b583a253b3a26052a3517351a05140513250215065405310) = box22706_12_gram46_run64 :=
  run_from_eq row22706Orientation.signs 32 59 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a2b4a0b940b296b064b083b3a26052b9a0b4a06540b296b064b083b3a2b9a0b4a0b296b064b9a0b4a0649071a470a4a754b083a2538053b3a2853275328571827192a0a9403210b2a6b4a571a4b583a253b3a26052a3517351a05140513250215065405310 box22706_12_gram46_run0_eq (run_from_eq row22706Orientation.signs 32 27 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a2b4a0b940b296b064b083b3a26052b9a0b4a06540b296b064b083b3a2b9a0b4a0b296b064 box22706_12_gram46_run32_eq (box22706_12_gram46_run64_eq))

private def box22706_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram46_run64 0 0 4 5 (109240412683124) false).map Grid.toRows)
private def box22706_12_gram46_left : Option (Grid 12) := box22706_12_gram46_leftRows.map Grid.ofRows
private theorem box22706_12_gram46_left_eq : splitChild? row22706Orientation.signs box22706_12_gram46_run64 0 0 4 5 (109240412683124) false = box22706_12_gram46_left := by decide +kernel

private def box22706_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram46_run64 0 0 4 5 (109240412683124) true).map Grid.toRows)
private def box22706_12_gram46_right : Option (Grid 12) := box22706_12_gram46_rightRows.map Grid.ofRows
private theorem box22706_12_gram46_right_eq : splitChild? row22706Orientation.signs box22706_12_gram46_run64 0 0 4 5 (109240412683124) true = box22706_12_gram46_right := by decide +kernel

private def box22706_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram46_left.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b17282b1b781b271b72192a0b940a940b296b1a5b083a253b3a2b172b7818271a351a05192a0b940a940b540b29671a4a754a154a054b083b3a2b1a2b072b781b2714051b4a0b940))).map Grid.toRows)
private def box22706_12_gram47_run0 : Option (Grid 12) := box22706_12_gram47_run0Rows.map Grid.ofRows
private theorem box22706_12_gram47_run0_eq : (box22706_12_gram46_left.bind (run row22706Orientation.signs 32 0x21b8b187b29681b2b182b17282b1b781b271b72192a0b940a940b296b1a5b083a253b3a2b172b7818271a351a05192a0b940a940b540b29671a4a754a154a054b083b3a2b1a2b072b781b2714051b4a0b940)) = box22706_12_gram47_run0 := by decide +kernel

private def box22706_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram47_run0.bind (run row22706Orientation.signs 9 0x21b8b187b29681b2b182b17282b1b781b271))).map Grid.toRows)
private def box22706_12_gram47_run32 : Option (Grid 12) := box22706_12_gram47_run32Rows.map Grid.ofRows
private theorem box22706_12_gram47_run32_eq : (box22706_12_gram47_run0.bind (run row22706Orientation.signs 9 0x21b8b187b29681b2b182b17282b1b781b271)) = box22706_12_gram47_run32 := by decide +kernel

private theorem box22706_12_gram47_run : box22706_12_gram46_left.bind (run row22706Orientation.signs 41 0x21b8b187b29681b2b182b17282b1b781b271b72192a0b940a940b296b1a5b083a253b3a2b172b7818271a351a05192a0b940a940b540b29671a4a754a154a054b083b3a2b1a2b072b781b2714051b4a0b940) = box22706_12_gram47_run32 :=
  run_from_eq row22706Orientation.signs 32 9 0x21b8b187b29681b2b182b17282b1b781b271b72192a0b940a940b296b1a5b083a253b3a2b172b7818271a351a05192a0b940a940b540b29671a4a754a154a054b083b3a2b1a2b072b781b2714051b4a0b940 box22706_12_gram47_run0_eq (box22706_12_gram47_run32_eq)

def box22706_12_gram47 : Tree 12 := .close 41 0x21b8b187b29681b2b182b17282b1b781b271b72192a0b940a940b296b1a5b083a253b3a2b172b7818271a351a05192a0b940a940b540b29671a4a754a154a054b083b3a2b1a2b072b781b2714051b4a0b940
private theorem box22706_12_gram47_checked : box22706_12_gram47.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box22706_12_gram47_run (by decide +kernel)

private def box22706_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram46_right.bind (run row22706Orientation.signs 14 0x312032b8b296b3a28271a351b9a092a0a94071a4a754a154a0544051))).map Grid.toRows)
private def box22706_12_gram48_run0 : Option (Grid 12) := box22706_12_gram48_run0Rows.map Grid.ofRows
private theorem box22706_12_gram48_run0_eq : (box22706_12_gram46_right.bind (run row22706Orientation.signs 14 0x312032b8b296b3a28271a351b9a092a0a94071a4a754a154a0544051)) = box22706_12_gram48_run0 := by decide +kernel

private theorem box22706_12_gram48_run : box22706_12_gram46_right.bind (run row22706Orientation.signs 14 0x312032b8b296b3a28271a351b9a092a0a94071a4a754a154a0544051) = box22706_12_gram48_run0 :=
  box22706_12_gram48_run0_eq

def box22706_12_gram48 : Tree 12 := .close 14 0x312032b8b296b3a28271a351b9a092a0a94071a4a754a154a0544051
private theorem box22706_12_gram48_checked : box22706_12_gram48.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box22706_12_gram48_run (by decide +kernel)

def box22706_12_gram46 : Tree 12 := .split 91 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b540b296b083b3a2b1a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a2b4a0b940b296b064b083b3a26052b9a0b4a06540b296b064b083b3a2b9a0b4a0b296b064b9a0b4a0649071a470a4a754b083a2538053b3a2853275328571827192a0a9403210b2a6b4a571a4b583a253b3a26052a3517351a05140513250215065405310 4 5 (109240412683124) box22706_12_gram47 box22706_12_gram48
private theorem box22706_12_gram46_checked : box22706_12_gram46.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box22706_12_gram46_run box22706_12_gram46_left_eq box22706_12_gram46_right_eq box22706_12_gram47_checked box22706_12_gram48_checked

private def box22706_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram45_right.bind (run row22706Orientation.signs 32 0xb083b3a2b0a2b296b9a0b083b3a2b0a2b296b9a0b083b3a2b0a23210b2a6b054b583b4a092a0a940a64090a3b08321538053b3a285327532857182713210b2a6b4a571a4a754a054b583a2532153b3a27532a3514051325021505310))).map Grid.toRows)
private def box22706_12_gram49_run0 : Option (Grid 12) := box22706_12_gram49_run0Rows.map Grid.ofRows
private theorem box22706_12_gram49_run0_eq : (box22706_12_gram45_right.bind (run row22706Orientation.signs 32 0xb083b3a2b0a2b296b9a0b083b3a2b0a2b296b9a0b083b3a2b0a23210b2a6b054b583b4a092a0a940a64090a3b08321538053b3a285327532857182713210b2a6b4a571a4a754a054b583a2532153b3a27532a3514051325021505310)) = box22706_12_gram49_run0 := by decide +kernel

private def box22706_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram49_run0.bind (run row22706Orientation.signs 14 0xb083b3a2b0a2b296b9a0b083b3a2b0a2b296b9a0b083b3a2b0a23210))).map Grid.toRows)
private def box22706_12_gram49_run32 : Option (Grid 12) := box22706_12_gram49_run32Rows.map Grid.ofRows
private theorem box22706_12_gram49_run32_eq : (box22706_12_gram49_run0.bind (run row22706Orientation.signs 14 0xb083b3a2b0a2b296b9a0b083b3a2b0a2b296b9a0b083b3a2b0a23210)) = box22706_12_gram49_run32 := by decide +kernel

private theorem box22706_12_gram49_run : box22706_12_gram45_right.bind (run row22706Orientation.signs 46 0xb083b3a2b0a2b296b9a0b083b3a2b0a2b296b9a0b083b3a2b0a23210b2a6b054b583b4a092a0a940a64090a3b08321538053b3a285327532857182713210b2a6b4a571a4a754a054b583a2532153b3a27532a3514051325021505310) = box22706_12_gram49_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0xb083b3a2b0a2b296b9a0b083b3a2b0a2b296b9a0b083b3a2b0a23210b2a6b054b583b4a092a0a940a64090a3b08321538053b3a285327532857182713210b2a6b4a571a4a754a054b583a2532153b3a27532a3514051325021505310 box22706_12_gram49_run0_eq (box22706_12_gram49_run32_eq)

private def box22706_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram49_run32 0 0 4 5 (109240412683124) false).map Grid.toRows)
private def box22706_12_gram49_left : Option (Grid 12) := box22706_12_gram49_leftRows.map Grid.ofRows
private theorem box22706_12_gram49_left_eq : splitChild? row22706Orientation.signs box22706_12_gram49_run32 0 0 4 5 (109240412683124) false = box22706_12_gram49_left := by decide +kernel

private def box22706_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram49_run32 0 0 4 5 (109240412683124) true).map Grid.toRows)
private def box22706_12_gram49_right : Option (Grid 12) := box22706_12_gram49_rightRows.map Grid.ofRows
private theorem box22706_12_gram49_right_eq : splitChild? row22706Orientation.signs box22706_12_gram49_run32 0 0 4 5 (109240412683124) true = box22706_12_gram49_right := by decide +kernel

private def box22706_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram49_left.bind (run row22706Orientation.signs 32 0x312032b8b296b3a282b1b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a4b06490a3a2538271a351a051b9a0b4a092a071a4a754a154a0544051))).map Grid.toRows)
private def box22706_12_gram50_run0 : Option (Grid 12) := box22706_12_gram50_run0Rows.map Grid.ofRows
private theorem box22706_12_gram50_run0_eq : (box22706_12_gram49_left.bind (run row22706Orientation.signs 32 0x312032b8b296b3a282b1b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a4b06490a3a2538271a351a051b9a0b4a092a071a4a754a154a0544051)) = box22706_12_gram50_run0 := by decide +kernel

private def box22706_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram50_run0.bind (run row22706Orientation.signs 17 0x312032b8b296b3a282b1b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2))).map Grid.toRows)
private def box22706_12_gram50_run32 : Option (Grid 12) := box22706_12_gram50_run32Rows.map Grid.ofRows
private theorem box22706_12_gram50_run32_eq : (box22706_12_gram50_run0.bind (run row22706Orientation.signs 17 0x312032b8b296b3a282b1b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2)) = box22706_12_gram50_run32 := by decide +kernel

private theorem box22706_12_gram50_run : box22706_12_gram49_left.bind (run row22706Orientation.signs 49 0x312032b8b296b3a282b1b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a4b06490a3a2538271a351a051b9a0b4a092a071a4a754a154a0544051) = box22706_12_gram50_run32 :=
  run_from_eq row22706Orientation.signs 32 17 0x312032b8b296b3a282b1b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a4b06490a3a2538271a351a051b9a0b4a092a071a4a754a154a0544051 box22706_12_gram50_run0_eq (box22706_12_gram50_run32_eq)

def box22706_12_gram50 : Tree 12 := .close 49 0x312032b8b296b3a282b1b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a4b06490a3a2538271a351a051b9a0b4a092a071a4a754a154a0544051
private theorem box22706_12_gram50_checked : box22706_12_gram50.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box22706_12_gram50_run (by decide +kernel)

private def box22706_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram49_right.bind (run row22706Orientation.signs 32 0x321032b821b8b187b29681b2b1a2b182b17282b1b781b721b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b064b283b083b3a2b9a0b4a092a0a940b29670a4b06490a3b083a253b3a28271a351a051b9a0b4a092a06490a940b29671a4a754a154a054904343514051b9a0))).map Grid.toRows)
private def box22706_12_gram51_run0 : Option (Grid 12) := box22706_12_gram51_run0Rows.map Grid.ofRows
private theorem box22706_12_gram51_run0_eq : (box22706_12_gram49_right.bind (run row22706Orientation.signs 32 0x321032b821b8b187b29681b2b1a2b182b17282b1b781b721b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b064b283b083b3a2b9a0b4a092a0a940b29670a4b06490a3b083a253b3a28271a351a051b9a0b4a092a06490a940b29671a4a754a154a054904343514051b9a0)) = box22706_12_gram51_run0 := by decide +kernel

private def box22706_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram51_run0.bind (run row22706Orientation.signs 30 0x321032b821b8b187b29681b2b1a2b182b17282b1b781b721b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296))).map Grid.toRows)
private def box22706_12_gram51_run32 : Option (Grid 12) := box22706_12_gram51_run32Rows.map Grid.ofRows
private theorem box22706_12_gram51_run32_eq : (box22706_12_gram51_run0.bind (run row22706Orientation.signs 30 0x321032b821b8b187b29681b2b1a2b182b17282b1b781b721b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296)) = box22706_12_gram51_run32 := by decide +kernel

private theorem box22706_12_gram51_run : box22706_12_gram49_right.bind (run row22706Orientation.signs 62 0x321032b821b8b187b29681b2b1a2b182b17282b1b781b721b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b064b283b083b3a2b9a0b4a092a0a940b29670a4b06490a3b083a253b3a28271a351a051b9a0b4a092a06490a940b29671a4a754a154a054904343514051b9a0) = box22706_12_gram51_run32 :=
  run_from_eq row22706Orientation.signs 32 30 0x321032b821b8b187b29681b2b1a2b182b17282b1b781b721b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b064b283b083b3a2b9a0b4a092a0a940b29670a4b06490a3b083a253b3a28271a351a051b9a0b4a092a06490a940b29671a4a754a154a054904343514051b9a0 box22706_12_gram51_run0_eq (box22706_12_gram51_run32_eq)

def box22706_12_gram51 : Tree 12 := .close 62 0x321032b821b8b187b29681b2b1a2b182b17282b1b781b721b940b296b283b083b3a2b1a2b072b781b9a0b4a0b296b283b083b3a2b1a2b0a2b9a0b296b064b283b083b3a2b9a0b4a092a0a940b29670a4b06490a3b083a253b3a28271a351a051b9a0b4a092a06490a940b29671a4a754a154a054904343514051b9a0
private theorem box22706_12_gram51_checked : box22706_12_gram51.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box22706_12_gram51_run (by decide +kernel)

def box22706_12_gram49 : Tree 12 := .split 46 0xb083b3a2b0a2b296b9a0b083b3a2b0a2b296b9a0b083b3a2b0a23210b2a6b054b583b4a092a0a940a64090a3b08321538053b3a285327532857182713210b2a6b4a571a4a754a054b583a2532153b3a27532a3514051325021505310 4 5 (109240412683124) box22706_12_gram50 box22706_12_gram51
private theorem box22706_12_gram49_checked : box22706_12_gram49.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box22706_12_gram49_run box22706_12_gram49_left_eq box22706_12_gram49_right_eq box22706_12_gram50_checked box22706_12_gram51_checked

def box22706_12_gram45 : Tree 12 := .split 9 0xb2a68073a64070a4a253a051a754a1544051 0 5 (200047280141615) box22706_12_gram46 box22706_12_gram49
theorem box22706_12_gram45_checked : box22706_12_gram45.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box22706_12_gram45_run box22706_12_gram45_left_eq box22706_12_gram45_right_eq box22706_12_gram46_checked box22706_12_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
