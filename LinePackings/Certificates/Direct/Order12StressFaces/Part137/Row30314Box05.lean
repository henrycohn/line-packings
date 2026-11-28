module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30314_5_start : Option (Grid 12) := box30314_5_startRows.map Grid.ofRows
private theorem box30314_5_start_eq : (some (angleStart row30314Pattern row30314Cuts (205635062673177, 206004498580110))) = box30314_5_start := by decide +kernel

private theorem box30314_5_gram0_run : box30314_5_start.bind (run row30314Orientation.signs 0 0x0) = box30314_5_start :=
  run_from_zero row30314Orientation.signs 0 box30314_5_start

private def box30314_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_start 0 0 8 9 (112494026408898) false).map Grid.toRows)
private def box30314_5_gram0_left : Option (Grid 12) := box30314_5_gram0_leftRows.map Grid.ofRows
private theorem box30314_5_gram0_left_eq : splitChild? row30314Orientation.signs box30314_5_start 0 0 8 9 (112494026408898) false = box30314_5_gram0_left := by decide +kernel

private def box30314_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_start 0 0 8 9 (112494026408898) true).map Grid.toRows)
private def box30314_5_gram0_right : Option (Grid 12) := box30314_5_gram0_rightRows.map Grid.ofRows
private theorem box30314_5_gram0_right_eq : splitChild? row30314Orientation.signs box30314_5_start 0 0 8 9 (112494026408898) true = box30314_5_gram0_right := by decide +kernel

private def box30314_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_5_gram1_run0 : Option (Grid 12) := box30314_5_gram1_run0Rows.map Grid.ofRows
private theorem box30314_5_gram1_run0_eq : (box30314_5_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_5_gram1_run0 := by decide +kernel

private theorem box30314_5_gram1_run : box30314_5_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_5_gram1_run0 :=
  box30314_5_gram1_run0_eq

private def box30314_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram1_run0 0 0 9 10 (114756288986714) false).map Grid.toRows)
private def box30314_5_gram1_left : Option (Grid 12) := box30314_5_gram1_leftRows.map Grid.ofRows
private theorem box30314_5_gram1_left_eq : splitChild? row30314Orientation.signs box30314_5_gram1_run0 0 0 9 10 (114756288986714) false = box30314_5_gram1_left := by decide +kernel

private def box30314_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram1_run0 0 0 9 10 (114756288986714) true).map Grid.toRows)
private def box30314_5_gram1_right : Option (Grid 12) := box30314_5_gram1_rightRows.map Grid.ofRows
private theorem box30314_5_gram1_right_eq : splitChild? row30314Orientation.signs box30314_5_gram1_run0 0 0 9 10 (114756288986714) true = box30314_5_gram1_right := by decide +kernel

private def box30314_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295))).map Grid.toRows)
private def box30314_5_gram2_run0 : Option (Grid 12) := box30314_5_gram2_run0Rows.map Grid.ofRows
private theorem box30314_5_gram2_run0_eq : (box30314_5_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295)) = box30314_5_gram2_run0 := by decide +kernel

private theorem box30314_5_gram2_run : box30314_5_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295) = box30314_5_gram2_run0 :=
  box30314_5_gram2_run0_eq

private def box30314_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram2_run0 0 0 8 9 (65738790323292) false).map Grid.toRows)
private def box30314_5_gram2_left : Option (Grid 12) := box30314_5_gram2_leftRows.map Grid.ofRows
private theorem box30314_5_gram2_left_eq : splitChild? row30314Orientation.signs box30314_5_gram2_run0 0 0 8 9 (65738790323292) false = box30314_5_gram2_left := by decide +kernel

private def box30314_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram2_run0 0 0 8 9 (65738790323292) true).map Grid.toRows)
private def box30314_5_gram2_right : Option (Grid 12) := box30314_5_gram2_rightRows.map Grid.ofRows
private theorem box30314_5_gram2_right_eq : splitChild? row30314Orientation.signs box30314_5_gram2_run0 0 0 8 9 (65738790323292) true = box30314_5_gram2_right := by decide +kernel

private def box30314_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram2_left.bind (run row30314Orientation.signs 32 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b251425186a942b8b598b4985498219882b6b29698b4b194819496b28291b2514251b598b498219882b6b29682b598b4b194819496b2b25186a9b598b498219882b6b29682b598b4b194819496b2b251b498219882b6b296829598b4b1948194b251b49898b4b19486a921a996a8b49898b491a49154b498549898b4b49898b454b8b498))).map Grid.toRows)
private def box30314_5_gram3_run0 : Option (Grid 12) := box30314_5_gram3_run0Rows.map Grid.ofRows
private theorem box30314_5_gram3_run0_eq : (box30314_5_gram2_left.bind (run row30314Orientation.signs 32 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b251425186a942b8b598b4985498219882b6b29698b4b194819496b28291b2514251b598b498219882b6b29682b598b4b194819496b2b25186a9b598b498219882b6b29682b598b4b194819496b2b251b498219882b6b296829598b4b1948194b251b49898b4b19486a921a996a8b49898b491a49154b498549898b4b49898b454b8b498)) = box30314_5_gram3_run0 := by decide +kernel

private def box30314_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram3_run0.bind (run row30314Orientation.signs 32 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b251425186a942b8b598b4985498219882b6b29698b4b194819496b28291b2514251b598b498219882b6b29682b598b4b194819496b2b25186a9b598b498219882b6b296))).map Grid.toRows)
private def box30314_5_gram3_run32 : Option (Grid 12) := box30314_5_gram3_run32Rows.map Grid.ofRows
private theorem box30314_5_gram3_run32_eq : (box30314_5_gram3_run0.bind (run row30314Orientation.signs 32 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b251425186a942b8b598b4985498219882b6b29698b4b194819496b28291b2514251b598b498219882b6b29682b598b4b194819496b2b25186a9b598b498219882b6b296)) = box30314_5_gram3_run32 := by decide +kernel

private def box30314_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram3_run32.bind (run row30314Orientation.signs 32 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b2514251))).map Grid.toRows)
private def box30314_5_gram3_run64 : Option (Grid 12) := box30314_5_gram3_run64Rows.map Grid.ofRows
private theorem box30314_5_gram3_run64_eq : (box30314_5_gram3_run32.bind (run row30314Orientation.signs 32 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b2514251)) = box30314_5_gram3_run64 := by decide +kernel

private def box30314_5_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram3_run64.bind (run row30314Orientation.signs 6 0x514254a14251a421a2984298))).map Grid.toRows)
private def box30314_5_gram3_run96 : Option (Grid 12) := box30314_5_gram3_run96Rows.map Grid.ofRows
private theorem box30314_5_gram3_run96_eq : (box30314_5_gram3_run64.bind (run row30314Orientation.signs 6 0x514254a14251a421a2984298)) = box30314_5_gram3_run96 := by decide +kernel

private theorem box30314_5_gram3_run : box30314_5_gram2_left.bind (run row30314Orientation.signs 102 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b251425186a942b8b598b4985498219882b6b29698b4b194819496b28291b2514251b598b498219882b6b29682b598b4b194819496b2b25186a9b598b498219882b6b29682b598b4b194819496b2b251b498219882b6b296829598b4b1948194b251b49898b4b19486a921a996a8b49898b491a49154b498549898b4b49898b454b8b498) = box30314_5_gram3_run96 :=
  run_from_eq row30314Orientation.signs 32 70 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b251425186a942b8b598b4985498219882b6b29698b4b194819496b28291b2514251b598b498219882b6b29682b598b4b194819496b2b25186a9b598b498219882b6b29682b598b4b194819496b2b251b498219882b6b296829598b4b1948194b251b49898b4b19486a921a996a8b49898b491a49154b498549898b4b49898b454b8b498 box30314_5_gram3_run0_eq (run_from_eq row30314Orientation.signs 32 38 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b251425186a942b8b598b4985498219882b6b29698b4b194819496b28291b2514251b598b498219882b6b29682b598b4b194819496b2b25186a9b598b498219882b6b296 box30314_5_gram3_run32_eq (run_from_eq row30314Orientation.signs 32 6 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b2514251 box30314_5_gram3_run64_eq (box30314_5_gram3_run96_eq)))

def box30314_5_gram3 : Tree 12 := .close 102 0x514254a14251a421a29842982198a2b692b682b6b296a195a9b4ba94b294829481949284918496b2ba62815242515498b298a298429882b6b2969285218598b4b2948294819496b2b251425186a942b8b598b4985498219882b6b29698b4b194819496b28291b2514251b598b498219882b6b29682b598b4b194819496b2b25186a9b598b498219882b6b29682b598b4b194819496b2b251b498219882b6b296829598b4b1948194b251b49898b4b19486a921a996a8b49898b491a49154b498549898b4b49898b454b8b498
private theorem box30314_5_gram3_checked : box30314_5_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_5_gram3_run (by decide +kernel)

private def box30314_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram2_right.bind (run row30314Orientation.signs 2 0x82958194))).map Grid.toRows)
private def box30314_5_gram4_run0 : Option (Grid 12) := box30314_5_gram4_run0Rows.map Grid.ofRows
private theorem box30314_5_gram4_run0_eq : (box30314_5_gram2_right.bind (run row30314Orientation.signs 2 0x82958194)) = box30314_5_gram4_run0 := by decide +kernel

private theorem box30314_5_gram4_run : box30314_5_gram2_right.bind (run row30314Orientation.signs 2 0x82958194) = box30314_5_gram4_run0 :=
  box30314_5_gram4_run0_eq

private def box30314_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram4_run0 0 0 9 10 (69132184190016) false).map Grid.toRows)
private def box30314_5_gram4_left : Option (Grid 12) := box30314_5_gram4_leftRows.map Grid.ofRows
private theorem box30314_5_gram4_left_eq : splitChild? row30314Orientation.signs box30314_5_gram4_run0 0 0 9 10 (69132184190016) false = box30314_5_gram4_left := by decide +kernel

private def box30314_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram4_run0 0 0 9 10 (69132184190016) true).map Grid.toRows)
private def box30314_5_gram4_right : Option (Grid 12) := box30314_5_gram4_rightRows.map Grid.ofRows
private theorem box30314_5_gram4_right_eq : splitChild? row30314Orientation.signs box30314_5_gram4_run0 0 0 9 10 (69132184190016) true = box30314_5_gram4_right := by decide +kernel

private def box30314_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram4_left.bind (run row30314Orientation.signs 14 0xb49292a142a1a4914291a251425121a9b2a691a5a295a19591a4ba94))).map Grid.toRows)
private def box30314_5_gram5_run0 : Option (Grid 12) := box30314_5_gram5_run0Rows.map Grid.ofRows
private theorem box30314_5_gram5_run0_eq : (box30314_5_gram4_left.bind (run row30314Orientation.signs 14 0xb49292a142a1a4914291a251425121a9b2a691a5a295a19591a4ba94)) = box30314_5_gram5_run0 := by decide +kernel

private theorem box30314_5_gram5_run : box30314_5_gram4_left.bind (run row30314Orientation.signs 14 0xb49292a142a1a4914291a251425121a9b2a691a5a295a19591a4ba94) = box30314_5_gram5_run0 :=
  box30314_5_gram5_run0_eq

def box30314_5_gram5 : Tree 12 := .close 14 0xb49292a142a1a4914291a251425121a9b2a691a5a295a19591a4ba94
private theorem box30314_5_gram5_checked : box30314_5_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_5_gram5_run (by decide +kernel)

private def box30314_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram4_right.bind (run row30314Orientation.signs 5 0xb29664b882a686a991a4))).map Grid.toRows)
private def box30314_5_gram6_run0 : Option (Grid 12) := box30314_5_gram6_run0Rows.map Grid.ofRows
private theorem box30314_5_gram6_run0_eq : (box30314_5_gram4_right.bind (run row30314Orientation.signs 5 0xb29664b882a686a991a4)) = box30314_5_gram6_run0 := by decide +kernel

private theorem box30314_5_gram6_run : box30314_5_gram4_right.bind (run row30314Orientation.signs 5 0xb29664b882a686a991a4) = box30314_5_gram6_run0 :=
  box30314_5_gram6_run0_eq

private def box30314_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram6_run0 0 0 8 9 (89116408366095) false).map Grid.toRows)
private def box30314_5_gram6_left : Option (Grid 12) := box30314_5_gram6_leftRows.map Grid.ofRows
private theorem box30314_5_gram6_left_eq : splitChild? row30314Orientation.signs box30314_5_gram6_run0 0 0 8 9 (89116408366095) false = box30314_5_gram6_left := by decide +kernel

private def box30314_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram6_run0 0 0 8 9 (89116408366095) true).map Grid.toRows)
private def box30314_5_gram6_right : Option (Grid 12) := box30314_5_gram6_rightRows.map Grid.ofRows
private theorem box30314_5_gram6_right_eq : splitChild? row30314Orientation.signs box30314_5_gram6_run0 0 0 8 9 (89116408366095) true = box30314_5_gram6_right := by decide +kernel

private def box30314_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b498a398))).map Grid.toRows)
private def box30314_5_gram7_run0 : Option (Grid 12) := box30314_5_gram7_run0Rows.map Grid.ofRows
private theorem box30314_5_gram7_run0_eq : (box30314_5_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b498a398)) = box30314_5_gram7_run0 := by decide +kernel

private theorem box30314_5_gram7_run : box30314_5_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b498a398) = box30314_5_gram7_run0 :=
  box30314_5_gram7_run0_eq

private def box30314_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram7_run0 0 0 9 10 (91944236588365) false).map Grid.toRows)
private def box30314_5_gram7_left : Option (Grid 12) := box30314_5_gram7_leftRows.map Grid.ofRows
private theorem box30314_5_gram7_left_eq : splitChild? row30314Orientation.signs box30314_5_gram7_run0 0 0 9 10 (91944236588365) false = box30314_5_gram7_left := by decide +kernel

private def box30314_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram7_run0 0 0 9 10 (91944236588365) true).map Grid.toRows)
private def box30314_5_gram7_right : Option (Grid 12) := box30314_5_gram7_rightRows.map Grid.ofRows
private theorem box30314_5_gram7_right_eq : splitChild? row30314Orientation.signs box30314_5_gram7_run0 0 0 9 10 (91944236588365) true = box30314_5_gram7_right := by decide +kernel

private def box30314_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram7_left.bind (run row30314Orientation.signs 24 0xb3213120321031a8b29831a7b2a671952185ba94b1948194a29182913120321085a975a981a921a9a49891a5a19591a4))).map Grid.toRows)
private def box30314_5_gram8_run0 : Option (Grid 12) := box30314_5_gram8_run0Rows.map Grid.ofRows
private theorem box30314_5_gram8_run0_eq : (box30314_5_gram7_left.bind (run row30314Orientation.signs 24 0xb3213120321031a8b29831a7b2a671952185ba94b1948194a29182913120321085a975a981a921a9a49891a5a19591a4)) = box30314_5_gram8_run0 := by decide +kernel

private theorem box30314_5_gram8_run : box30314_5_gram7_left.bind (run row30314Orientation.signs 24 0xb3213120321031a8b29831a7b2a671952185ba94b1948194a29182913120321085a975a981a921a9a49891a5a19591a4) = box30314_5_gram8_run0 :=
  box30314_5_gram8_run0_eq

def box30314_5_gram8 : Tree 12 := .close 24 0xb3213120321031a8b29831a7b2a671952185ba94b1948194a29182913120321085a975a981a921a9a49891a5a19591a4
private theorem box30314_5_gram8_checked : box30314_5_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_5_gram8_run (by decide +kernel)

private def box30314_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram7_right.bind (run row30314Orientation.signs 22 0x31848152312043983298219882b6b29696a4b2948294425143b9219893a782a642a642b986a964a954a9a398))).map Grid.toRows)
private def box30314_5_gram9_run0 : Option (Grid 12) := box30314_5_gram9_run0Rows.map Grid.ofRows
private theorem box30314_5_gram9_run0_eq : (box30314_5_gram7_right.bind (run row30314Orientation.signs 22 0x31848152312043983298219882b6b29696a4b2948294425143b9219893a782a642a642b986a964a954a9a398)) = box30314_5_gram9_run0 := by decide +kernel

private theorem box30314_5_gram9_run : box30314_5_gram7_right.bind (run row30314Orientation.signs 22 0x31848152312043983298219882b6b29696a4b2948294425143b9219893a782a642a642b986a964a954a9a398) = box30314_5_gram9_run0 :=
  box30314_5_gram9_run0_eq

def box30314_5_gram9 : Tree 12 := .close 22 0x31848152312043983298219882b6b29696a4b2948294425143b9219893a782a642a642b986a964a954a9a398
private theorem box30314_5_gram9_checked : box30314_5_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box30314_5_gram9_run (by decide +kernel)

def box30314_5_gram7 : Tree 12 := .split 3 0x54b8b498a398 9 10 (91944236588365) box30314_5_gram8 box30314_5_gram9
private theorem box30314_5_gram7_checked : box30314_5_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_5_gram7_run box30314_5_gram7_left_eq box30314_5_gram7_right_eq box30314_5_gram8_checked box30314_5_gram9_checked

private def box30314_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram6_right.bind (run row30314Orientation.signs 17 0x82b6b296b2948294425142b8b298218596a48294425142b954b8b498219882958194))).map Grid.toRows)
private def box30314_5_gram10_run0 : Option (Grid 12) := box30314_5_gram10_run0Rows.map Grid.ofRows
private theorem box30314_5_gram10_run0_eq : (box30314_5_gram6_right.bind (run row30314Orientation.signs 17 0x82b6b296b2948294425142b8b298218596a48294425142b954b8b498219882958194)) = box30314_5_gram10_run0 := by decide +kernel

private theorem box30314_5_gram10_run : box30314_5_gram6_right.bind (run row30314Orientation.signs 17 0x82b6b296b2948294425142b8b298218596a48294425142b954b8b498219882958194) = box30314_5_gram10_run0 :=
  box30314_5_gram10_run0_eq

def box30314_5_gram10 : Tree 12 := .close 17 0x82b6b296b2948294425142b8b298218596a48294425142b954b8b498219882958194
private theorem box30314_5_gram10_checked : box30314_5_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_5_gram10_run (by decide +kernel)

def box30314_5_gram6 : Tree 12 := .split 5 0xb29664b882a686a991a4 8 9 (89116408366095) box30314_5_gram7 box30314_5_gram10
private theorem box30314_5_gram6_checked : box30314_5_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_5_gram6_run box30314_5_gram6_left_eq box30314_5_gram6_right_eq box30314_5_gram7_checked box30314_5_gram10_checked

def box30314_5_gram4 : Tree 12 := .split 2 0x82958194 9 10 (69132184190016) box30314_5_gram5 box30314_5_gram6
private theorem box30314_5_gram4_checked : box30314_5_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_5_gram4_run box30314_5_gram4_left_eq box30314_5_gram4_right_eq box30314_5_gram5_checked box30314_5_gram6_checked

def box30314_5_gram2 : Tree 12 := .split 2 0x91a5a295 8 9 (65738790323292) box30314_5_gram3 box30314_5_gram4
private theorem box30314_5_gram2_checked : box30314_5_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_5_gram2_run box30314_5_gram2_left_eq box30314_5_gram2_right_eq box30314_5_gram3_checked box30314_5_gram4_checked

private def box30314_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4))).map Grid.toRows)
private def box30314_5_gram11_run0 : Option (Grid 12) := box30314_5_gram11_run0Rows.map Grid.ofRows
private theorem box30314_5_gram11_run0_eq : (box30314_5_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4)) = box30314_5_gram11_run0 := by decide +kernel

private theorem box30314_5_gram11_run : box30314_5_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4) = box30314_5_gram11_run0 :=
  box30314_5_gram11_run0_eq

private def box30314_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram11_run0 0 0 8 9 (65738790323292) false).map Grid.toRows)
private def box30314_5_gram11_left : Option (Grid 12) := box30314_5_gram11_leftRows.map Grid.ofRows
private theorem box30314_5_gram11_left_eq : splitChild? row30314Orientation.signs box30314_5_gram11_run0 0 0 8 9 (65738790323292) false = box30314_5_gram11_left := by decide +kernel

private def box30314_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram11_run0 0 0 8 9 (65738790323292) true).map Grid.toRows)
private def box30314_5_gram11_right : Option (Grid 12) := box30314_5_gram11_rightRows.map Grid.ofRows
private theorem box30314_5_gram11_right_eq : splitChild? row30314Orientation.signs box30314_5_gram11_run0 0 0 8 9 (65738790323292) true = box30314_5_gram11_right := by decide +kernel

private def box30314_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram11_left.bind (run row30314Orientation.signs 26 0x321031baba98329893a798b421944251213031ba21baba98b4985498a398329893a78296829598b4b1a4ba94b19454b8b498a398))).map Grid.toRows)
private def box30314_5_gram12_run0 : Option (Grid 12) := box30314_5_gram12_run0Rows.map Grid.ofRows
private theorem box30314_5_gram12_run0_eq : (box30314_5_gram11_left.bind (run row30314Orientation.signs 26 0x321031baba98329893a798b421944251213031ba21baba98b4985498a398329893a78296829598b4b1a4ba94b19454b8b498a398)) = box30314_5_gram12_run0 := by decide +kernel

private theorem box30314_5_gram12_run : box30314_5_gram11_left.bind (run row30314Orientation.signs 26 0x321031baba98329893a798b421944251213031ba21baba98b4985498a398329893a78296829598b4b1a4ba94b19454b8b498a398) = box30314_5_gram12_run0 :=
  box30314_5_gram12_run0_eq

def box30314_5_gram12 : Tree 12 := .close 26 0x321031baba98329893a798b421944251213031ba21baba98b4985498a398329893a78296829598b4b1a4ba94b19454b8b498a398
private theorem box30314_5_gram12_checked : box30314_5_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_5_gram12_run (by decide +kernel)

private def box30314_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram11_right.bind (run row30314Orientation.signs 24 0x93212130312032103296219496b363924251321031ba63a8219893a78296b1a4b19486a954b8ba98b498a39882958194))).map Grid.toRows)
private def box30314_5_gram13_run0 : Option (Grid 12) := box30314_5_gram13_run0Rows.map Grid.ofRows
private theorem box30314_5_gram13_run0_eq : (box30314_5_gram11_right.bind (run row30314Orientation.signs 24 0x93212130312032103296219496b363924251321031ba63a8219893a78296b1a4b19486a954b8ba98b498a39882958194)) = box30314_5_gram13_run0 := by decide +kernel

private theorem box30314_5_gram13_run : box30314_5_gram11_right.bind (run row30314Orientation.signs 24 0x93212130312032103296219496b363924251321031ba63a8219893a78296b1a4b19486a954b8ba98b498a39882958194) = box30314_5_gram13_run0 :=
  box30314_5_gram13_run0_eq

def box30314_5_gram13 : Tree 12 := .close 24 0x93212130312032103296219496b363924251321031ba63a8219893a78296b1a4b19486a954b8ba98b498a39882958194
private theorem box30314_5_gram13_checked : box30314_5_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_5_gram13_run (by decide +kernel)

def box30314_5_gram11 : Tree 12 := .split 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4 8 9 (65738790323292) box30314_5_gram12 box30314_5_gram13
private theorem box30314_5_gram11_checked : box30314_5_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_5_gram11_run box30314_5_gram11_left_eq box30314_5_gram11_right_eq box30314_5_gram12_checked box30314_5_gram13_checked

def box30314_5_gram1 : Tree 12 := .split 1 0xb498 9 10 (114756288986714) box30314_5_gram2 box30314_5_gram11
private theorem box30314_5_gram1_checked : box30314_5_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_5_gram1_run box30314_5_gram1_left_eq box30314_5_gram1_right_eq box30314_5_gram2_checked box30314_5_gram11_checked

private def box30314_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram0_right.bind (run row30314Orientation.signs 15 0xb29671a48194985353a7719586a97598a3985398a2958295a98591859184))).map Grid.toRows)
private def box30314_5_gram14_run0 : Option (Grid 12) := box30314_5_gram14_run0Rows.map Grid.ofRows
private theorem box30314_5_gram14_run0_eq : (box30314_5_gram0_right.bind (run row30314Orientation.signs 15 0xb29671a48194985353a7719586a97598a3985398a2958295a98591859184)) = box30314_5_gram14_run0 := by decide +kernel

private theorem box30314_5_gram14_run : box30314_5_gram0_right.bind (run row30314Orientation.signs 15 0xb29671a48194985353a7719586a97598a3985398a2958295a98591859184) = box30314_5_gram14_run0 :=
  box30314_5_gram14_run0_eq

private def box30314_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram14_run0 0 0 9 10 (80208433900398) false).map Grid.toRows)
private def box30314_5_gram14_left : Option (Grid 12) := box30314_5_gram14_leftRows.map Grid.ofRows
private theorem box30314_5_gram14_left_eq : splitChild? row30314Orientation.signs box30314_5_gram14_run0 0 0 9 10 (80208433900398) false = box30314_5_gram14_left := by decide +kernel

private def box30314_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_5_gram14_run0 0 0 9 10 (80208433900398) true).map Grid.toRows)
private def box30314_5_gram14_right : Option (Grid 12) := box30314_5_gram14_rightRows.map Grid.ofRows
private theorem box30314_5_gram14_right_eq : splitChild? row30314Orientation.signs box30314_5_gram14_run0 0 0 9 10 (80208433900398) true = box30314_5_gram14_right := by decide +kernel

private def box30314_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram14_left.bind (run row30314Orientation.signs 18 0x82b6b286b28586a2867287a1a251825172a971a921a982a672a591a5a295a195719591a4))).map Grid.toRows)
private def box30314_5_gram15_run0 : Option (Grid 12) := box30314_5_gram15_run0Rows.map Grid.ofRows
private theorem box30314_5_gram15_run0_eq : (box30314_5_gram14_left.bind (run row30314Orientation.signs 18 0x82b6b286b28586a2867287a1a251825172a971a921a982a672a591a5a295a195719591a4)) = box30314_5_gram15_run0 := by decide +kernel

private theorem box30314_5_gram15_run : box30314_5_gram14_left.bind (run row30314Orientation.signs 18 0x82b6b286b28586a2867287a1a251825172a971a921a982a672a591a5a295a195719591a4) = box30314_5_gram15_run0 :=
  box30314_5_gram15_run0_eq

def box30314_5_gram15 : Tree 12 := .close 18 0x82b6b286b28586a2867287a1a251825172a971a921a982a672a591a5a295a195719591a4
private theorem box30314_5_gram15_checked : box30314_5_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_5_gram15_run (by decide +kernel)

private def box30314_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_5_gram14_right.bind (run row30314Orientation.signs 21 0x9231213031203210218782b6b2967296329696b3b293321063a8219893a782a687a386a931a8a39898a4))).map Grid.toRows)
private def box30314_5_gram16_run0 : Option (Grid 12) := box30314_5_gram16_run0Rows.map Grid.ofRows
private theorem box30314_5_gram16_run0_eq : (box30314_5_gram14_right.bind (run row30314Orientation.signs 21 0x9231213031203210218782b6b2967296329696b3b293321063a8219893a782a687a386a931a8a39898a4)) = box30314_5_gram16_run0 := by decide +kernel

private theorem box30314_5_gram16_run : box30314_5_gram14_right.bind (run row30314Orientation.signs 21 0x9231213031203210218782b6b2967296329696b3b293321063a8219893a782a687a386a931a8a39898a4) = box30314_5_gram16_run0 :=
  box30314_5_gram16_run0_eq

def box30314_5_gram16 : Tree 12 := .close 21 0x9231213031203210218782b6b2967296329696b3b293321063a8219893a782a687a386a931a8a39898a4
private theorem box30314_5_gram16_checked : box30314_5_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_5_gram16_run (by decide +kernel)

def box30314_5_gram14 : Tree 12 := .split 15 0xb29671a48194985353a7719586a97598a3985398a2958295a98591859184 9 10 (80208433900398) box30314_5_gram15 box30314_5_gram16
private theorem box30314_5_gram14_checked : box30314_5_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_5_gram14_run box30314_5_gram14_left_eq box30314_5_gram14_right_eq box30314_5_gram15_checked box30314_5_gram16_checked

def box30314_5_gram0 : Tree 12 := .split 0 0x0 8 9 (112494026408898) box30314_5_gram1 box30314_5_gram14
private theorem box30314_5_gram0_checked : box30314_5_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_5_start = true :=
  Tree.checkToFrom_split_eq box30314_5_gram0_run box30314_5_gram0_left_eq box30314_5_gram0_right_eq box30314_5_gram1_checked box30314_5_gram14_checked

def box30314_5 : CoherenceTree 12 := .box box30314_5_gram0

theorem box30314_5_checked : box30314_5.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30314_5_gram0)
    box30314_5_start_eq box30314_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
