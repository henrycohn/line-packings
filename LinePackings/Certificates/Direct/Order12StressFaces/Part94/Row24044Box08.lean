module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box24044_8_start : Option (Grid 12) := box24044_8_startRows.map Grid.ofRows
private theorem box24044_8_start_eq : (some (angleStart row24044Pattern row24044Cuts (208959985835573, 209329421742506))) = box24044_8_start := by decide +kernel

private def box24044_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_start.bind (run row24044Orientation.signs 7 0x805150212130321085b1b0412140))).map Grid.toRows)
private def box24044_8_gram0_run0 : Option (Grid 12) := box24044_8_gram0_run0Rows.map Grid.ofRows
private theorem box24044_8_gram0_run0_eq : (box24044_8_start.bind (run row24044Orientation.signs 7 0x805150212130321085b1b0412140)) = box24044_8_gram0_run0 := by decide +kernel

private theorem box24044_8_gram0_run : box24044_8_start.bind (run row24044Orientation.signs 7 0x805150212130321085b1b0412140) = box24044_8_gram0_run0 :=
  box24044_8_gram0_run0_eq

private def box24044_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram0_run0 0 0 3 11 (-121577964717461) false).map Grid.toRows)
private def box24044_8_gram0_left : Option (Grid 12) := box24044_8_gram0_leftRows.map Grid.ofRows
private theorem box24044_8_gram0_left_eq : splitChild? row24044Orientation.signs box24044_8_gram0_run0 0 0 3 11 (-121577964717461) false = box24044_8_gram0_left := by decide +kernel

private def box24044_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram0_run0 0 0 3 11 (-121577964717461) true).map Grid.toRows)
private def box24044_8_gram0_right : Option (Grid 12) := box24044_8_gram0_rightRows.map Grid.ofRows
private theorem box24044_8_gram0_right_eq : splitChild? row24044Orientation.signs box24044_8_gram0_run0 0 0 3 11 (-121577964717461) true = box24044_8_gram0_right := by decide +kernel

private def box24044_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram0_left.bind (run row24044Orientation.signs 4 0x53b150b1b0314321))).map Grid.toRows)
private def box24044_8_gram1_run0 : Option (Grid 12) := box24044_8_gram1_run0Rows.map Grid.ofRows
private theorem box24044_8_gram1_run0_eq : (box24044_8_gram0_left.bind (run row24044Orientation.signs 4 0x53b150b1b0314321)) = box24044_8_gram1_run0 := by decide +kernel

private theorem box24044_8_gram1_run : box24044_8_gram0_left.bind (run row24044Orientation.signs 4 0x53b150b1b0314321) = box24044_8_gram1_run0 :=
  box24044_8_gram1_run0_eq

private def box24044_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram1_run0 0 0 3 11 (-137565506191534) false).map Grid.toRows)
private def box24044_8_gram1_left : Option (Grid 12) := box24044_8_gram1_leftRows.map Grid.ofRows
private theorem box24044_8_gram1_left_eq : splitChild? row24044Orientation.signs box24044_8_gram1_run0 0 0 3 11 (-137565506191534) false = box24044_8_gram1_left := by decide +kernel

private def box24044_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram1_run0 0 0 3 11 (-137565506191534) true).map Grid.toRows)
private def box24044_8_gram1_right : Option (Grid 12) := box24044_8_gram1_rightRows.map Grid.ofRows
private theorem box24044_8_gram1_right_eq : splitChild? row24044Orientation.signs box24044_8_gram1_run0 0 0 3 11 (-137565506191534) true = box24044_8_gram1_right := by decide +kernel

private def box24044_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram1_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_8_gram2_run0 : Option (Grid 12) := box24044_8_gram2_run0Rows.map Grid.ofRows
private theorem box24044_8_gram2_run0_eq : (box24044_8_gram1_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_8_gram2_run0 := by decide +kernel

private theorem box24044_8_gram2_run : box24044_8_gram1_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_8_gram2_run0 :=
  box24044_8_gram2_run0_eq

def box24044_8_gram2 : Tree 12 := .close 1 0xb031
private theorem box24044_8_gram2_checked : box24044_8_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box24044_8_gram2_run (by decide +kernel)

private def box24044_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram1_right.bind (run row24044Orientation.signs 32 0x40515021213043213240213042534051432150213240213042532153405143215021324021304253405143215021324021309083425395434051432150213240213098b380b3b0834253215340513240))).map Grid.toRows)
private def box24044_8_gram3_run0 : Option (Grid 12) := box24044_8_gram3_run0Rows.map Grid.ofRows
private theorem box24044_8_gram3_run0_eq : (box24044_8_gram1_right.bind (run row24044Orientation.signs 32 0x40515021213043213240213042534051432150213240213042532153405143215021324021304253405143215021324021309083425395434051432150213240213098b380b3b0834253215340513240)) = box24044_8_gram3_run0 := by decide +kernel

private def box24044_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram3_run0.bind (run row24044Orientation.signs 8 0x40515021213043213240213042534051))).map Grid.toRows)
private def box24044_8_gram3_run32 : Option (Grid 12) := box24044_8_gram3_run32Rows.map Grid.ofRows
private theorem box24044_8_gram3_run32_eq : (box24044_8_gram3_run0.bind (run row24044Orientation.signs 8 0x40515021213043213240213042534051)) = box24044_8_gram3_run32 := by decide +kernel

private theorem box24044_8_gram3_run : box24044_8_gram1_right.bind (run row24044Orientation.signs 40 0x40515021213043213240213042534051432150213240213042532153405143215021324021304253405143215021324021309083425395434051432150213240213098b380b3b0834253215340513240) = box24044_8_gram3_run32 :=
  run_from_eq row24044Orientation.signs 32 8 0x40515021213043213240213042534051432150213240213042532153405143215021324021304253405143215021324021309083425395434051432150213240213098b380b3b0834253215340513240 box24044_8_gram3_run0_eq (box24044_8_gram3_run32_eq)

private def box24044_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram3_run32 0 0 3 11 (-129571735454498) false).map Grid.toRows)
private def box24044_8_gram3_left : Option (Grid 12) := box24044_8_gram3_leftRows.map Grid.ofRows
private theorem box24044_8_gram3_left_eq : splitChild? row24044Orientation.signs box24044_8_gram3_run32 0 0 3 11 (-129571735454498) false = box24044_8_gram3_left := by decide +kernel

private def box24044_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram3_run32 0 0 3 11 (-129571735454498) true).map Grid.toRows)
private def box24044_8_gram3_right : Option (Grid 12) := box24044_8_gram3_rightRows.map Grid.ofRows
private theorem box24044_8_gram3_right_eq : splitChild? row24044Orientation.signs box24044_8_gram3_run32 0 0 3 11 (-129571735454498) true = box24044_8_gram3_right := by decide +kernel

private def box24044_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram3_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_8_gram4_run0 : Option (Grid 12) := box24044_8_gram4_run0Rows.map Grid.ofRows
private theorem box24044_8_gram4_run0_eq : (box24044_8_gram3_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_8_gram4_run0 := by decide +kernel

private theorem box24044_8_gram4_run : box24044_8_gram3_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_8_gram4_run0 :=
  box24044_8_gram4_run0_eq

def box24044_8_gram4 : Tree 12 := .close 1 0xb031
private theorem box24044_8_gram4_checked : box24044_8_gram4.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box24044_8_gram4_run (by decide +kernel)

private def box24044_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram3_right.bind (run row24044Orientation.signs 32 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a4425321536072764274327032432194b064903240213074207385a87576a4425321537432703285b184b14051432194b06490324021307420a054849381939183908342532153703250b140514321502194b03240738598b391b381b380b3b0834253215353b1))).map Grid.toRows)
private def box24044_8_gram5_run0 : Option (Grid 12) := box24044_8_gram5_run0Rows.map Grid.ofRows
private theorem box24044_8_gram5_run0_eq : (box24044_8_gram3_right.bind (run row24044Orientation.signs 32 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a4425321536072764274327032432194b064903240213074207385a87576a4425321537432703285b184b14051432194b06490324021307420a054849381939183908342532153703250b140514321502194b03240738598b391b381b380b3b0834253215353b1)) = box24044_8_gram5_run0 := by decide +kernel

private def box24044_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram5_run0.bind (run row24044Orientation.signs 32 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a4425321536072764274327032432194b064903240213074207385a87576a44253215374327032))).map Grid.toRows)
private def box24044_8_gram5_run32 : Option (Grid 12) := box24044_8_gram5_run32Rows.map Grid.ofRows
private theorem box24044_8_gram5_run32_eq : (box24044_8_gram5_run0.bind (run row24044Orientation.signs 32 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a4425321536072764274327032432194b064903240213074207385a87576a44253215374327032)) = box24044_8_gram5_run32 := by decide +kernel

private def box24044_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram5_run32.bind (run row24044Orientation.signs 32 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a442532153607276427432703243216490324021307420))).map Grid.toRows)
private def box24044_8_gram5_run64 : Option (Grid 12) := box24044_8_gram5_run64Rows.map Grid.ofRows
private theorem box24044_8_gram5_run64_eq : (box24044_8_gram5_run32.bind (run row24044Orientation.signs 32 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a442532153607276427432703243216490324021307420)) = box24044_8_gram5_run64 := by decide +kernel

private def box24044_8_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram5_run64.bind (run row24044Orientation.signs 32 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a4425321536072))).map Grid.toRows)
private def box24044_8_gram5_run96 : Option (Grid 12) := box24044_8_gram5_run96Rows.map Grid.ofRows
private theorem box24044_8_gram5_run96_eq : (box24044_8_gram5_run64.bind (run row24044Orientation.signs 32 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a4425321536072)) = box24044_8_gram5_run96 := by decide +kernel

private def box24044_8_gram5_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram5_run96.bind (run row24044Orientation.signs 16 0x76a47094425360729762764274324321649032402130742076a4709442536072))).map Grid.toRows)
private def box24044_8_gram5_run128 : Option (Grid 12) := box24044_8_gram5_run128Rows.map Grid.ofRows
private theorem box24044_8_gram5_run128_eq : (box24044_8_gram5_run96.bind (run row24044Orientation.signs 16 0x76a47094425360729762764274324321649032402130742076a4709442536072)) = box24044_8_gram5_run128 := by decide +kernel

private theorem box24044_8_gram5_run : box24044_8_gram3_right.bind (run row24044Orientation.signs 144 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a4425321536072764274327032432194b064903240213074207385a87576a4425321537432703285b184b14051432194b06490324021307420a054849381939183908342532153703250b140514321502194b03240738598b391b381b380b3b0834253215353b1) = box24044_8_gram5_run128 :=
  run_from_eq row24044Orientation.signs 32 112 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a4425321536072764274327032432194b064903240213074207385a87576a4425321537432703285b184b14051432194b06490324021307420a054849381939183908342532153703250b140514321502194b03240738598b391b381b380b3b0834253215353b1 box24044_8_gram5_run0_eq (run_from_eq row24044Orientation.signs 32 80 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a4425321536072764274327032432194b064903240213074207385a87576a44253215374327032 box24044_8_gram5_run32_eq (run_from_eq row24044Orientation.signs 32 48 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a442532153607276427432703243216490324021307420 box24044_8_gram5_run64_eq (run_from_eq row24044Orientation.signs 32 16 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a4425321536072 box24044_8_gram5_run96_eq (box24044_8_gram5_run128_eq))))

private def box24044_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram5_run128 0 0 3 11 (-125574850085980) false).map Grid.toRows)
private def box24044_8_gram5_left : Option (Grid 12) := box24044_8_gram5_leftRows.map Grid.ofRows
private theorem box24044_8_gram5_left_eq : splitChild? row24044Orientation.signs box24044_8_gram5_run128 0 0 3 11 (-125574850085980) false = box24044_8_gram5_left := by decide +kernel

private def box24044_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram5_run128 0 0 3 11 (-125574850085980) true).map Grid.toRows)
private def box24044_8_gram5_right : Option (Grid 12) := box24044_8_gram5_rightRows.map Grid.ofRows
private theorem box24044_8_gram5_right_eq : splitChild? row24044Orientation.signs box24044_8_gram5_run128 0 0 3 11 (-125574850085980) true = box24044_8_gram5_right := by decide +kernel

private def box24044_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram5_left.bind (run row24044Orientation.signs 32 0xa943a372a962a342a24192403240a3b894a6a296a196a985a87585b498b395b391b3849395839283825342532153753253b143b140b1b03161b0b69064906190))).map Grid.toRows)
private def box24044_8_gram6_run0 : Option (Grid 12) := box24044_8_gram6_run0Rows.map Grid.ofRows
private theorem box24044_8_gram6_run0_eq : (box24044_8_gram5_left.bind (run row24044Orientation.signs 32 0xa943a372a962a342a24192403240a3b894a6a296a196a985a87585b498b395b391b3849395839283825342532153753253b143b140b1b03161b0b69064906190)) = box24044_8_gram6_run0 := by decide +kernel

private theorem box24044_8_gram6_run : box24044_8_gram5_left.bind (run row24044Orientation.signs 32 0xa943a372a962a342a24192403240a3b894a6a296a196a985a87585b498b395b391b3849395839283825342532153753253b143b140b1b03161b0b69064906190) = box24044_8_gram6_run0 :=
  box24044_8_gram6_run0_eq

def box24044_8_gram6 : Tree 12 := .close 32 0xa943a372a962a342a24192403240a3b894a6a296a196a985a87585b498b395b391b3849395839283825342532153753253b143b140b1b03161b0b69064906190
private theorem box24044_8_gram6_checked : box24044_8_gram6.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box24044_8_gram6_run (by decide +kernel)

private def box24044_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram5_right.bind (run row24044Orientation.signs 32 0xa96494b194a064a06490a960a940a097a9859785a875a894a09484939183607297627642753295b185b194b184b140516490a96032407420738576a4709481939283918390834253607297627642743285b1a0b150b1a091432194b06490a96092403240742064a7a087738576a4709498b382b391b381b3b083b2534253215360729762764253b1b25164907420))).map Grid.toRows)
private def box24044_8_gram7_run0 : Option (Grid 12) := box24044_8_gram7_run0Rows.map Grid.ofRows
private theorem box24044_8_gram7_run0_eq : (box24044_8_gram5_right.bind (run row24044Orientation.signs 32 0xa96494b194a064a06490a960a940a097a9859785a875a894a09484939183607297627642753295b185b194b184b140516490a96032407420738576a4709481939283918390834253607297627642743285b1a0b150b1a091432194b06490a96092403240742064a7a087738576a4709498b382b391b381b3b083b2534253215360729762764253b1b25164907420)) = box24044_8_gram7_run0 := by decide +kernel

private def box24044_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram7_run0.bind (run row24044Orientation.signs 32 0xa96494b194a064a06490a960a940a097a9859785a875a894a09484939183607297627642753295b185b194b184b140516490a96032407420738576a4709481939283918390834253607297627642))).map Grid.toRows)
private def box24044_8_gram7_run32 : Option (Grid 12) := box24044_8_gram7_run32Rows.map Grid.ofRows
private theorem box24044_8_gram7_run32_eq : (box24044_8_gram7_run0.bind (run row24044Orientation.signs 32 0xa96494b194a064a06490a960a940a097a9859785a875a894a09484939183607297627642753295b185b194b184b140516490a96032407420738576a4709481939283918390834253607297627642)) = box24044_8_gram7_run32 := by decide +kernel

private def box24044_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram7_run32.bind (run row24044Orientation.signs 7 0xa96494b194a064a06490a960a940))).map Grid.toRows)
private def box24044_8_gram7_run64 : Option (Grid 12) := box24044_8_gram7_run64Rows.map Grid.ofRows
private theorem box24044_8_gram7_run64_eq : (box24044_8_gram7_run32.bind (run row24044Orientation.signs 7 0xa96494b194a064a06490a960a940)) = box24044_8_gram7_run64 := by decide +kernel

private theorem box24044_8_gram7_run : box24044_8_gram5_right.bind (run row24044Orientation.signs 71 0xa96494b194a064a06490a960a940a097a9859785a875a894a09484939183607297627642753295b185b194b184b140516490a96032407420738576a4709481939283918390834253607297627642743285b1a0b150b1a091432194b06490a96092403240742064a7a087738576a4709498b382b391b381b3b083b2534253215360729762764253b1b25164907420) = box24044_8_gram7_run64 :=
  run_from_eq row24044Orientation.signs 32 39 0xa96494b194a064a06490a960a940a097a9859785a875a894a09484939183607297627642753295b185b194b184b140516490a96032407420738576a4709481939283918390834253607297627642743285b1a0b150b1a091432194b06490a96092403240742064a7a087738576a4709498b382b391b381b3b083b2534253215360729762764253b1b25164907420 box24044_8_gram7_run0_eq (run_from_eq row24044Orientation.signs 32 7 0xa96494b194a064a06490a960a940a097a9859785a875a894a09484939183607297627642753295b185b194b184b140516490a96032407420738576a4709481939283918390834253607297627642 box24044_8_gram7_run32_eq (box24044_8_gram7_run64_eq))

def box24044_8_gram7 : Tree 12 := .close 71 0xa96494b194a064a06490a960a940a097a9859785a875a894a09484939183607297627642753295b185b194b184b140516490a96032407420738576a4709481939283918390834253607297627642743285b1a0b150b1a091432194b06490a96092403240742064a7a087738576a4709498b382b391b381b3b083b2534253215360729762764253b1b25164907420
private theorem box24044_8_gram7_checked : box24044_8_gram7.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box24044_8_gram7_run (by decide +kernel)

def box24044_8_gram5 : Tree 12 := .split 144 0x76a47094425360729762764274324321649032402130742076a4709442536072976276424321649076a460727642743264909240324021307420a1b476a4ba84a9648493425360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a44253215360727642743270324321649032402130742076a4425321536072764274327032432194b064903240213074207385a87576a4425321537432703285b184b14051432194b06490324021307420a054849381939183908342532153703250b140514321502194b03240738598b391b381b380b3b0834253215353b1 3 11 (-125574850085980) box24044_8_gram6 box24044_8_gram7
private theorem box24044_8_gram5_checked : box24044_8_gram5.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box24044_8_gram5_run box24044_8_gram5_left_eq box24044_8_gram5_right_eq box24044_8_gram6_checked box24044_8_gram7_checked

def box24044_8_gram3 : Tree 12 := .split 40 0x40515021213043213240213042534051432150213240213042532153405143215021324021304253405143215021324021309083425395434051432150213240213098b380b3b0834253215340513240 3 11 (-129571735454498) box24044_8_gram4 box24044_8_gram5
private theorem box24044_8_gram3_checked : box24044_8_gram3.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box24044_8_gram3_run box24044_8_gram3_left_eq box24044_8_gram3_right_eq box24044_8_gram4_checked box24044_8_gram5_checked

def box24044_8_gram1 : Tree 12 := .split 4 0x53b150b1b0314321 3 11 (-137565506191534) box24044_8_gram2 box24044_8_gram3
private theorem box24044_8_gram1_checked : box24044_8_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box24044_8_gram1_run box24044_8_gram1_left_eq box24044_8_gram1_right_eq box24044_8_gram2_checked box24044_8_gram3_checked

private def box24044_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram0_right.bind (run row24044Orientation.signs 16 0x84323240405143212130b3548253425332404253b05143215021213032404321))).map Grid.toRows)
private def box24044_8_gram8_run0 : Option (Grid 12) := box24044_8_gram8_run0Rows.map Grid.ofRows
private theorem box24044_8_gram8_run0_eq : (box24044_8_gram0_right.bind (run row24044Orientation.signs 16 0x84323240405143212130b3548253425332404253b05143215021213032404321)) = box24044_8_gram8_run0 := by decide +kernel

private theorem box24044_8_gram8_run : box24044_8_gram0_right.bind (run row24044Orientation.signs 16 0x84323240405143212130b3548253425332404253b05143215021213032404321) = box24044_8_gram8_run0 :=
  box24044_8_gram8_run0_eq

private def box24044_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram8_run0 0 0 3 11 (-105211259609528) false).map Grid.toRows)
private def box24044_8_gram8_left : Option (Grid 12) := box24044_8_gram8_leftRows.map Grid.ofRows
private theorem box24044_8_gram8_left_eq : splitChild? row24044Orientation.signs box24044_8_gram8_run0 0 0 3 11 (-105211259609528) false = box24044_8_gram8_left := by decide +kernel

private def box24044_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram8_run0 0 0 3 11 (-105211259609528) true).map Grid.toRows)
private def box24044_8_gram8_right : Option (Grid 12) := box24044_8_gram8_rightRows.map Grid.ofRows
private theorem box24044_8_gram8_right_eq : splitChild? row24044Orientation.signs box24044_8_gram8_run0 0 0 3 11 (-105211259609528) true = box24044_8_gram8_right := by decide +kernel

private def box24044_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram8_left.bind (run row24044Orientation.signs 13 0xba84a185a875a05485b184b198b381b3b08380b1b05150212130))).map Grid.toRows)
private def box24044_8_gram9_run0 : Option (Grid 12) := box24044_8_gram9_run0Rows.map Grid.ofRows
private theorem box24044_8_gram9_run0_eq : (box24044_8_gram8_left.bind (run row24044Orientation.signs 13 0xba84a185a875a05485b184b198b381b3b08380b1b05150212130)) = box24044_8_gram9_run0 := by decide +kernel

private theorem box24044_8_gram9_run : box24044_8_gram8_left.bind (run row24044Orientation.signs 13 0xba84a185a875a05485b184b198b381b3b08380b1b05150212130) = box24044_8_gram9_run0 :=
  box24044_8_gram9_run0_eq

private def box24044_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram9_run0 0 0 3 11 (-113394612163495) false).map Grid.toRows)
private def box24044_8_gram9_left : Option (Grid 12) := box24044_8_gram9_leftRows.map Grid.ofRows
private theorem box24044_8_gram9_left_eq : splitChild? row24044Orientation.signs box24044_8_gram9_run0 0 0 3 11 (-113394612163495) false = box24044_8_gram9_left := by decide +kernel

private def box24044_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_8_gram9_run0 0 0 3 11 (-113394612163495) true).map Grid.toRows)
private def box24044_8_gram9_right : Option (Grid 12) := box24044_8_gram9_rightRows.map Grid.ofRows
private theorem box24044_8_gram9_right_eq : splitChild? row24044Orientation.signs box24044_8_gram9_run0 0 0 3 11 (-113394612163495) true = box24044_8_gram9_right := by decide +kernel

private def box24044_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram9_left.bind (run row24044Orientation.signs 32 0xa94294b0a9609240a087a296a2b5a985a87585b4a094ba8484939583928390838253425395437532703285b184b153b143b1405194b0a960a940b240324053104310a08798b381b380b39083a0b180b150b140b1b031))).map Grid.toRows)
private def box24044_8_gram10_run0 : Option (Grid 12) := box24044_8_gram10_run0Rows.map Grid.ofRows
private theorem box24044_8_gram10_run0_eq : (box24044_8_gram9_left.bind (run row24044Orientation.signs 32 0xa94294b0a9609240a087a296a2b5a985a87585b4a094ba8484939583928390838253425395437532703285b184b153b143b1405194b0a960a940b240324053104310a08798b381b380b39083a0b180b150b140b1b031)) = box24044_8_gram10_run0 := by decide +kernel

private def box24044_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram10_run0.bind (run row24044Orientation.signs 11 0xa94294b0a9609240a087a296a2b5a985a87585b4a094))).map Grid.toRows)
private def box24044_8_gram10_run32 : Option (Grid 12) := box24044_8_gram10_run32Rows.map Grid.ofRows
private theorem box24044_8_gram10_run32_eq : (box24044_8_gram10_run0.bind (run row24044Orientation.signs 11 0xa94294b0a9609240a087a296a2b5a985a87585b4a094)) = box24044_8_gram10_run32 := by decide +kernel

private theorem box24044_8_gram10_run : box24044_8_gram9_left.bind (run row24044Orientation.signs 43 0xa94294b0a9609240a087a296a2b5a985a87585b4a094ba8484939583928390838253425395437532703285b184b153b143b1405194b0a960a940b240324053104310a08798b381b380b39083a0b180b150b140b1b031) = box24044_8_gram10_run32 :=
  run_from_eq row24044Orientation.signs 32 11 0xa94294b0a9609240a087a296a2b5a985a87585b4a094ba8484939583928390838253425395437532703285b184b153b143b1405194b0a960a940b240324053104310a08798b381b380b39083a0b180b150b140b1b031 box24044_8_gram10_run0_eq (box24044_8_gram10_run32_eq)

def box24044_8_gram10 : Tree 12 := .close 43 0xa94294b0a9609240a087a296a2b5a985a87585b4a094ba8484939583928390838253425395437532703285b184b153b143b1405194b0a960a940b240324053104310a08798b381b380b39083a0b180b150b140b1b031
private theorem box24044_8_gram10_checked : box24044_8_gram10.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box24044_8_gram10_run (by decide +kernel)

private def box24044_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram9_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_8_gram11_run0 : Option (Grid 12) := box24044_8_gram11_run0Rows.map Grid.ofRows
private theorem box24044_8_gram11_run0_eq : (box24044_8_gram9_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_8_gram11_run0 := by decide +kernel

private theorem box24044_8_gram11_run : box24044_8_gram9_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_8_gram11_run0 :=
  box24044_8_gram11_run0_eq

def box24044_8_gram11 : Tree 12 := .close 1 0xb031
private theorem box24044_8_gram11_checked : box24044_8_gram11.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box24044_8_gram11_run (by decide +kernel)

def box24044_8_gram9 : Tree 12 := .split 13 0xba84a185a875a05485b184b198b381b3b08380b1b05150212130 3 11 (-113394612163495) box24044_8_gram10 box24044_8_gram11
private theorem box24044_8_gram9_checked : box24044_8_gram9.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box24044_8_gram9_run box24044_8_gram9_left_eq box24044_8_gram9_right_eq box24044_8_gram10_checked box24044_8_gram11_checked

private def box24044_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_8_gram8_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_8_gram12_run0 : Option (Grid 12) := box24044_8_gram12_run0Rows.map Grid.ofRows
private theorem box24044_8_gram12_run0_eq : (box24044_8_gram8_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_8_gram12_run0 := by decide +kernel

private theorem box24044_8_gram12_run : box24044_8_gram8_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_8_gram12_run0 :=
  box24044_8_gram12_run0_eq

def box24044_8_gram12 : Tree 12 := .close 1 0xb031
private theorem box24044_8_gram12_checked : box24044_8_gram12.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box24044_8_gram12_run (by decide +kernel)

def box24044_8_gram8 : Tree 12 := .split 16 0x84323240405143212130b3548253425332404253b05143215021213032404321 3 11 (-105211259609528) box24044_8_gram9 box24044_8_gram12
private theorem box24044_8_gram8_checked : box24044_8_gram8.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box24044_8_gram8_run box24044_8_gram8_left_eq box24044_8_gram8_right_eq box24044_8_gram9_checked box24044_8_gram12_checked

def box24044_8_gram0 : Tree 12 := .split 7 0x805150212130321085b1b0412140 3 11 (-121577964717461) box24044_8_gram1 box24044_8_gram8
private theorem box24044_8_gram0_checked : box24044_8_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_8_start = true :=
  Tree.checkToFrom_split_eq box24044_8_gram0_run box24044_8_gram0_left_eq box24044_8_gram0_right_eq box24044_8_gram1_checked box24044_8_gram8_checked

def box24044_8 : CoherenceTree 12 := .box box24044_8_gram0

theorem box24044_8_checked : box24044_8.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box24044_8_gram0)
    box24044_8_start_eq box24044_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
