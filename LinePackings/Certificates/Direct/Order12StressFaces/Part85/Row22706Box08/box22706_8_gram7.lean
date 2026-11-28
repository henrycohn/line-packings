module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds

/-! # Gram checks for row 22706 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram6_left.bind (run row22706Orientation.signs 24 0x3210b2a6a253b0626052654021303210b2a6a640a2537532a3416490605273514351a051805140518531215065405310))).map Grid.toRows)
private def box22706_8_gram7_run0 : Option (Grid 12) := box22706_8_gram7_run0Rows.map Grid.ofRows
private theorem box22706_8_gram7_run0_eq : (box22706_8_gram6_left.bind (run row22706Orientation.signs 24 0x3210b2a6a253b0626052654021303210b2a6a640a2537532a3416490605273514351a051805140518531215065405310)) = box22706_8_gram7_run0 := by decide +kernel

private theorem box22706_8_gram7_run : box22706_8_gram6_left.bind (run row22706Orientation.signs 24 0x3210b2a6a253b0626052654021303210b2a6a640a2537532a3416490605273514351a051805140518531215065405310) = box22706_8_gram7_run0 :=
  box22706_8_gram7_run0_eq

private def box22706_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram7_run0 0 0 4 5 (82978791692604) false).map Grid.toRows)
private def box22706_8_gram7_left : Option (Grid 12) := box22706_8_gram7_leftRows.map Grid.ofRows
private theorem box22706_8_gram7_left_eq : splitChild? row22706Orientation.signs box22706_8_gram7_run0 0 0 4 5 (82978791692604) false = box22706_8_gram7_left := by decide +kernel

private def box22706_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram7_run0 0 0 4 5 (82978791692604) true).map Grid.toRows)
private def box22706_8_gram7_right : Option (Grid 12) := box22706_8_gram7_rightRows.map Grid.ofRows
private theorem box22706_8_gram7_right_eq : splitChild? row22706Orientation.signs box22706_8_gram7_run0 0 0 4 5 (82978791692604) true = box22706_8_gram7_right := by decide +kernel

private def box22706_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram7_left.bind (run row22706Orientation.signs 27 0x6452649042604276647576546054753232a06490735490a3a253605276427532a051a34142314260a9404375a154a054435140516540))).map Grid.toRows)
private def box22706_8_gram8_run0 : Option (Grid 12) := box22706_8_gram8_run0Rows.map Grid.ofRows
private theorem box22706_8_gram8_run0_eq : (box22706_8_gram7_left.bind (run row22706Orientation.signs 27 0x6452649042604276647576546054753232a06490735490a3a253605276427532a051a34142314260a9404375a154a054435140516540)) = box22706_8_gram8_run0 := by decide +kernel

private theorem box22706_8_gram8_run : box22706_8_gram7_left.bind (run row22706Orientation.signs 27 0x6452649042604276647576546054753232a06490735490a3a253605276427532a051a34142314260a9404375a154a054435140516540) = box22706_8_gram8_run0 :=
  box22706_8_gram8_run0_eq

def box22706_8_gram8 : Tree 12 := .close 27 0x6452649042604276647576546054753232a06490735490a3a253605276427532a051a34142314260a9404375a154a054435140516540
private theorem box22706_8_gram8_checked : box22706_8_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram8_run (by decide +kernel)

private def box22706_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram7_right.bind (run row22706Orientation.signs 32 0xb485847585b4b584b5647532b4a032a06490b4608430a395847580b4b06490a3b083a253b3a2956260527532b4a092a032a06490b460a940b2a692a390a3b083a253b3a2a051a341a940a64065408430a154a05443514051))).map Grid.toRows)
private def box22706_8_gram9_run0 : Option (Grid 12) := box22706_8_gram9_run0Rows.map Grid.ofRows
private theorem box22706_8_gram9_run0_eq : (box22706_8_gram7_right.bind (run row22706Orientation.signs 32 0xb485847585b4b584b5647532b4a032a06490b4608430a395847580b4b06490a3b083a253b3a2956260527532b4a092a032a06490b460a940b2a692a390a3b083a253b3a2a051a341a940a64065408430a154a05443514051)) = box22706_8_gram9_run0 := by decide +kernel

private def box22706_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram9_run0.bind (run row22706Orientation.signs 12 0xb485847585b4b584b5647532b4a032a06490b4608430a395))).map Grid.toRows)
private def box22706_8_gram9_run32 : Option (Grid 12) := box22706_8_gram9_run32Rows.map Grid.ofRows
private theorem box22706_8_gram9_run32_eq : (box22706_8_gram9_run0.bind (run row22706Orientation.signs 12 0xb485847585b4b584b5647532b4a032a06490b4608430a395)) = box22706_8_gram9_run32 := by decide +kernel

private theorem box22706_8_gram9_run : box22706_8_gram7_right.bind (run row22706Orientation.signs 44 0xb485847585b4b584b5647532b4a032a06490b4608430a395847580b4b06490a3b083a253b3a2956260527532b4a092a032a06490b460a940b2a692a390a3b083a253b3a2a051a341a940a64065408430a154a05443514051) = box22706_8_gram9_run32 :=
  run_from_eq row22706Orientation.signs 32 12 0xb485847585b4b584b5647532b4a032a06490b4608430a395847580b4b06490a3b083a253b3a2956260527532b4a092a032a06490b460a940b2a692a390a3b083a253b3a2a051a341a940a64065408430a154a05443514051 box22706_8_gram9_run0_eq (box22706_8_gram9_run32_eq)

def box22706_8_gram9 : Tree 12 := .close 44 0xb485847585b4b584b5647532b4a032a06490b4608430a395847580b4b06490a3b083a253b3a2956260527532b4a092a032a06490b460a940b2a692a390a3b083a253b3a2a051a341a940a64065408430a154a05443514051
private theorem box22706_8_gram9_checked : box22706_8_gram9.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box22706_8_gram9_run (by decide +kernel)

def box22706_8_gram7 : Tree 12 := .split 24 0x3210b2a6a253b0626052654021303210b2a6a640a2537532a3416490605273514351a051805140518531215065405310 4 5 (82978791692604) box22706_8_gram8 box22706_8_gram9
theorem box22706_8_gram7_checked : box22706_8_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram7_run box22706_8_gram7_left_eq box22706_8_gram7_right_eq box22706_8_gram8_checked box22706_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
