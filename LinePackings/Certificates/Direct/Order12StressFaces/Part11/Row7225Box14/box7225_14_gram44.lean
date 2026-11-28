module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14.Bounds

/-! # Gram checks for row 7225 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_14_gram44_run : box7225_14_gram28_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram28_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram28_right

private def box7225_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram28_right 0 0 3 10 (-69601080167935) false).map Grid.toRows)
private def box7225_14_gram44_left : Option (Grid 12) := box7225_14_gram44_leftRows.map Grid.ofRows
private theorem box7225_14_gram44_left_eq : splitChild? row7225Orientation.signs box7225_14_gram28_right 0 0 3 10 (-69601080167935) false = box7225_14_gram44_left := by decide +kernel

private def box7225_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram28_right 0 0 3 10 (-69601080167935) true).map Grid.toRows)
private def box7225_14_gram44_right : Option (Grid 12) := box7225_14_gram44_rightRows.map Grid.ofRows
private theorem box7225_14_gram44_right_eq : splitChild? row7225Orientation.signs box7225_14_gram28_right 0 0 3 10 (-69601080167935) true = box7225_14_gram44_right := by decide +kernel

private def box7225_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram44_left.bind (run row7225Orientation.signs 32 0xa26565a3a673a653a253a25165212130321053a751a632a5a365a653a261a651a251752165212130321051a632a5a2617261a251725165212130321051a632a5a261a2516521213032a5a261a251a631a16375a3a673))).map Grid.toRows)
private def box7225_14_gram45_run0 : Option (Grid 12) := box7225_14_gram45_run0Rows.map Grid.ofRows
private theorem box7225_14_gram45_run0_eq : (box7225_14_gram44_left.bind (run row7225Orientation.signs 32 0xa26565a3a673a653a253a25165212130321053a751a632a5a365a653a261a651a251752165212130321051a632a5a2617261a251725165212130321051a632a5a261a2516521213032a5a261a251a631a16375a3a673)) = box7225_14_gram45_run0 := by decide +kernel

private def box7225_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram45_run0.bind (run row7225Orientation.signs 11 0xa26565a3a673a653a253a25165212130321053a751a6))).map Grid.toRows)
private def box7225_14_gram45_run32 : Option (Grid 12) := box7225_14_gram45_run32Rows.map Grid.ofRows
private theorem box7225_14_gram45_run32_eq : (box7225_14_gram45_run0.bind (run row7225Orientation.signs 11 0xa26565a3a673a653a253a25165212130321053a751a6)) = box7225_14_gram45_run32 := by decide +kernel

private theorem box7225_14_gram45_run : box7225_14_gram44_left.bind (run row7225Orientation.signs 43 0xa26565a3a673a653a253a25165212130321053a751a632a5a365a653a261a651a251752165212130321051a632a5a2617261a251725165212130321051a632a5a261a2516521213032a5a261a251a631a16375a3a673) = box7225_14_gram45_run32 :=
  run_from_eq row7225Orientation.signs 32 11 0xa26565a3a673a653a253a25165212130321053a751a632a5a365a653a261a651a251752165212130321051a632a5a2617261a251725165212130321051a632a5a261a2516521213032a5a261a251a631a16375a3a673 box7225_14_gram45_run0_eq (box7225_14_gram45_run32_eq)

def box7225_14_gram45 : Tree 12 := .close 43 0xa26565a3a673a653a253a25165212130321053a751a632a5a365a653a261a651a251752165212130321051a632a5a2617261a251725165212130321051a632a5a261a2516521213032a5a261a251a631a16375a3a673
private theorem box7225_14_gram45_checked : box7225_14_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram45_run (by decide +kernel)

private theorem box7225_14_gram46_run : box7225_14_gram44_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram44_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram44_right

private def box7225_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram44_right 0 0 0 5 (142399130095908) false).map Grid.toRows)
private def box7225_14_gram46_left : Option (Grid 12) := box7225_14_gram46_leftRows.map Grid.ofRows
private theorem box7225_14_gram46_left_eq : splitChild? row7225Orientation.signs box7225_14_gram44_right 0 0 0 5 (142399130095908) false = box7225_14_gram46_left := by decide +kernel

private def box7225_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram44_right 0 0 0 5 (142399130095908) true).map Grid.toRows)
private def box7225_14_gram46_right : Option (Grid 12) := box7225_14_gram46_rightRows.map Grid.ofRows
private theorem box7225_14_gram46_right_eq : splitChild? row7225Orientation.signs box7225_14_gram44_right 0 0 0 5 (142399130095908) true = box7225_14_gram46_right := by decide +kernel

private theorem box7225_14_gram47_run : box7225_14_gram46_left.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram46_left :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram46_left

private def box7225_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram46_left 0 0 3 5 (-51347244694185) false).map Grid.toRows)
private def box7225_14_gram47_left : Option (Grid 12) := box7225_14_gram47_leftRows.map Grid.ofRows
private theorem box7225_14_gram47_left_eq : splitChild? row7225Orientation.signs box7225_14_gram46_left 0 0 3 5 (-51347244694185) false = box7225_14_gram47_left := by decide +kernel

private def box7225_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram46_left 0 0 3 5 (-51347244694185) true).map Grid.toRows)
private def box7225_14_gram47_right : Option (Grid 12) := box7225_14_gram47_rightRows.map Grid.ofRows
private theorem box7225_14_gram47_right_eq : splitChild? row7225Orientation.signs box7225_14_gram46_left 0 0 3 5 (-51347244694185) true = box7225_14_gram47_right := by decide +kernel

private def box7225_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram47_left.bind (run row7225Orientation.signs 1 0x5163))).map Grid.toRows)
private def box7225_14_gram48_run0 : Option (Grid 12) := box7225_14_gram48_run0Rows.map Grid.ofRows
private theorem box7225_14_gram48_run0_eq : (box7225_14_gram47_left.bind (run row7225Orientation.signs 1 0x5163)) = box7225_14_gram48_run0 := by decide +kernel

private theorem box7225_14_gram48_run : box7225_14_gram47_left.bind (run row7225Orientation.signs 1 0x5163) = box7225_14_gram48_run0 :=
  box7225_14_gram48_run0_eq

private def box7225_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram48_run0 0 0 3 10 (-49189721213323) false).map Grid.toRows)
private def box7225_14_gram48_left : Option (Grid 12) := box7225_14_gram48_leftRows.map Grid.ofRows
private theorem box7225_14_gram48_left_eq : splitChild? row7225Orientation.signs box7225_14_gram48_run0 0 0 3 10 (-49189721213323) false = box7225_14_gram48_left := by decide +kernel

private def box7225_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram48_run0 0 0 3 10 (-49189721213323) true).map Grid.toRows)
private def box7225_14_gram48_right : Option (Grid 12) := box7225_14_gram48_rightRows.map Grid.ofRows
private theorem box7225_14_gram48_right_eq : splitChild? row7225Orientation.signs box7225_14_gram48_run0 0 0 3 10 (-49189721213323) true = box7225_14_gram48_right := by decide +kernel

private def box7225_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram48_left.bind (run row7225Orientation.signs 13 0x30626052321065a3a653652151702170a67376537251652175a3))).map Grid.toRows)
private def box7225_14_gram49_run0 : Option (Grid 12) := box7225_14_gram49_run0Rows.map Grid.ofRows
private theorem box7225_14_gram49_run0_eq : (box7225_14_gram48_left.bind (run row7225Orientation.signs 13 0x30626052321065a3a653652151702170a67376537251652175a3)) = box7225_14_gram49_run0 := by decide +kernel

private theorem box7225_14_gram49_run : box7225_14_gram48_left.bind (run row7225Orientation.signs 13 0x30626052321065a3a653652151702170a67376537251652175a3) = box7225_14_gram49_run0 :=
  box7225_14_gram49_run0_eq

def box7225_14_gram49 : Tree 12 := .close 13 0x30626052321065a3a653652151702170a67376537251652175a3
private theorem box7225_14_gram49_checked : box7225_14_gram49.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram49_run (by decide +kernel)

private def box7225_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box7225_14_gram50_run0 : Option (Grid 12) := box7225_14_gram50_run0Rows.map Grid.ofRows
private theorem box7225_14_gram50_run0_eq : (box7225_14_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673)) = box7225_14_gram50_run0 := by decide +kernel

private theorem box7225_14_gram50_run : box7225_14_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673) = box7225_14_gram50_run0 :=
  box7225_14_gram50_run0_eq

private def box7225_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram50_run0 0 0 0 5 (123462335456375) false).map Grid.toRows)
private def box7225_14_gram50_left : Option (Grid 12) := box7225_14_gram50_leftRows.map Grid.ofRows
private theorem box7225_14_gram50_left_eq : splitChild? row7225Orientation.signs box7225_14_gram50_run0 0 0 0 5 (123462335456375) false = box7225_14_gram50_left := by decide +kernel

private def box7225_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram50_run0 0 0 0 5 (123462335456375) true).map Grid.toRows)
private def box7225_14_gram50_right : Option (Grid 12) := box7225_14_gram50_rightRows.map Grid.ofRows
private theorem box7225_14_gram50_right_eq : splitChild? row7225Orientation.signs box7225_14_gram50_run0 0 0 0 5 (123462335456375) true = box7225_14_gram50_right := by decide +kernel

private theorem box7225_14_gram51_run : box7225_14_gram50_left.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram50_left :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram50_left

private def box7225_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram50_left 0 0 3 5 (-62631685911922) false).map Grid.toRows)
private def box7225_14_gram51_left : Option (Grid 12) := box7225_14_gram51_leftRows.map Grid.ofRows
private theorem box7225_14_gram51_left_eq : splitChild? row7225Orientation.signs box7225_14_gram50_left 0 0 3 5 (-62631685911922) false = box7225_14_gram51_left := by decide +kernel

private def box7225_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram50_left 0 0 3 5 (-62631685911922) true).map Grid.toRows)
private def box7225_14_gram51_right : Option (Grid 12) := box7225_14_gram51_rightRows.map Grid.ofRows
private theorem box7225_14_gram51_right_eq : splitChild? row7225Orientation.signs box7225_14_gram50_left 0 0 3 5 (-62631685911922) true = box7225_14_gram51_right := by decide +kernel

private def box7225_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram51_left.bind (run row7225Orientation.signs 5 0x32616153405151835163))).map Grid.toRows)
private def box7225_14_gram52_run0 : Option (Grid 12) := box7225_14_gram52_run0Rows.map Grid.ofRows
private theorem box7225_14_gram52_run0_eq : (box7225_14_gram51_left.bind (run row7225Orientation.signs 5 0x32616153405151835163)) = box7225_14_gram52_run0 := by decide +kernel

private theorem box7225_14_gram52_run : box7225_14_gram51_left.bind (run row7225Orientation.signs 5 0x32616153405151835163) = box7225_14_gram52_run0 :=
  box7225_14_gram52_run0_eq

private def box7225_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram52_run0 0 0 3 10 (-38984041736017) false).map Grid.toRows)
private def box7225_14_gram52_left : Option (Grid 12) := box7225_14_gram52_leftRows.map Grid.ofRows
private theorem box7225_14_gram52_left_eq : splitChild? row7225Orientation.signs box7225_14_gram52_run0 0 0 3 10 (-38984041736017) false = box7225_14_gram52_left := by decide +kernel

private def box7225_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram52_run0 0 0 3 10 (-38984041736017) true).map Grid.toRows)
private def box7225_14_gram52_right : Option (Grid 12) := box7225_14_gram52_rightRows.map Grid.ofRows
private theorem box7225_14_gram52_right_eq : splitChild? row7225Orientation.signs box7225_14_gram52_run0 0 0 3 10 (-38984041736017) true = box7225_14_gram52_right := by decide +kernel

private def box7225_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram52_left.bind (run row7225Orientation.signs 32 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365b08484a354a372614351725140316521432154a042a0b480b57051702170a2506130321084a6b06564a340a37183b083708360838673b5738073a0637063a65361536053b06260527261725142516431403165215170217072504310b3a8b8a7b3a7b586b28687a386a375a365a3a673a853a653a05372514031652121304310))).map Grid.toRows)
private def box7225_14_gram53_run0 : Option (Grid 12) := box7225_14_gram53_run0Rows.map Grid.ofRows
private theorem box7225_14_gram53_run0_eq : (box7225_14_gram52_left.bind (run row7225Orientation.signs 32 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365b08484a354a372614351725140316521432154a042a0b480b57051702170a2506130321084a6b06564a340a37183b083708360838673b5738073a0637063a65361536053b06260527261725142516431403165215170217072504310b3a8b8a7b3a7b586b28687a386a375a365a3a673a853a653a05372514031652121304310)) = box7225_14_gram53_run0 := by decide +kernel

private def box7225_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram53_run0.bind (run row7225Orientation.signs 32 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365b08484a354a372614351725140316521432154a042a0b480b57051702170a2506130321084a6b06564a340a37183b083708360838673b5738073a0637063a653))).map Grid.toRows)
private def box7225_14_gram53_run32 : Option (Grid 12) := box7225_14_gram53_run32Rows.map Grid.ofRows
private theorem box7225_14_gram53_run32_eq : (box7225_14_gram53_run0.bind (run row7225Orientation.signs 32 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365b08484a354a372614351725140316521432154a042a0b480b57051702170a2506130321084a6b06564a340a37183b083708360838673b5738073a0637063a653)) = box7225_14_gram53_run32 := by decide +kernel

private def box7225_14_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram53_run32.bind (run row7225Orientation.signs 15 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365))).map Grid.toRows)
private def box7225_14_gram53_run64 : Option (Grid 12) := box7225_14_gram53_run64Rows.map Grid.ofRows
private theorem box7225_14_gram53_run64_eq : (box7225_14_gram53_run32.bind (run row7225Orientation.signs 15 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365)) = box7225_14_gram53_run64 := by decide +kernel

private theorem box7225_14_gram53_run : box7225_14_gram52_left.bind (run row7225Orientation.signs 79 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365b08484a354a372614351725140316521432154a042a0b480b57051702170a2506130321084a6b06564a340a37183b083708360838673b5738073a0637063a65361536053b06260527261725142516431403165215170217072504310b3a8b8a7b3a7b586b28687a386a375a365a3a673a853a653a05372514031652121304310) = box7225_14_gram53_run64 :=
  run_from_eq row7225Orientation.signs 32 47 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365b08484a354a372614351725140316521432154a042a0b480b57051702170a2506130321084a6b06564a340a37183b083708360838673b5738073a0637063a65361536053b06260527261725142516431403165215170217072504310b3a8b8a7b3a7b586b28687a386a375a365a3a673a853a653a05372514031652121304310 box7225_14_gram53_run0_eq (run_from_eq row7225Orientation.signs 32 15 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365b08484a354a372614351725140316521432154a042a0b480b57051702170a2506130321084a6b06564a340a37183b083708360838673b5738073a0637063a653 box7225_14_gram53_run32_eq (box7225_14_gram53_run64_eq))

def box7225_14_gram53 : Tree 12 := .close 79 0x65b464a354a3b5737563a653b543435165212170b4506450b586b086b365b08484a354a372614351725140316521432154a042a0b480b57051702170a2506130321084a6b06564a340a37183b083708360838673b5738073a0637063a65361536053b06260527261725142516431403165215170217072504310b3a8b8a7b3a7b586b28687a386a375a365a3a673a853a653a05372514031652121304310
private theorem box7225_14_gram53_checked : box7225_14_gram53.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram53_run (by decide +kernel)

private def box7225_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram52_right.bind (run row7225Orientation.signs 15 0xb573b0634251403143104210b3a8b8a7b3a7b18787a375a3a85340314310))).map Grid.toRows)
private def box7225_14_gram54_run0 : Option (Grid 12) := box7225_14_gram54_run0Rows.map Grid.ofRows
private theorem box7225_14_gram54_run0_eq : (box7225_14_gram52_right.bind (run row7225Orientation.signs 15 0xb573b0634251403143104210b3a8b8a7b3a7b18787a375a3a85340314310)) = box7225_14_gram54_run0 := by decide +kernel

private theorem box7225_14_gram54_run : box7225_14_gram52_right.bind (run row7225Orientation.signs 15 0xb573b0634251403143104210b3a8b8a7b3a7b18787a375a3a85340314310) = box7225_14_gram54_run0 :=
  box7225_14_gram54_run0_eq

private def box7225_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram54_run0 0 0 0 5 (113993938136608) false).map Grid.toRows)
private def box7225_14_gram54_left : Option (Grid 12) := box7225_14_gram54_leftRows.map Grid.ofRows
private theorem box7225_14_gram54_left_eq : splitChild? row7225Orientation.signs box7225_14_gram54_run0 0 0 0 5 (113993938136608) false = box7225_14_gram54_left := by decide +kernel

private def box7225_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram54_run0 0 0 0 5 (113993938136608) true).map Grid.toRows)
private def box7225_14_gram54_right : Option (Grid 12) := box7225_14_gram54_rightRows.map Grid.ofRows
private theorem box7225_14_gram54_right_eq : splitChild? row7225Orientation.signs box7225_14_gram54_run0 0 0 0 5 (113993938136608) true = box7225_14_gram54_right := by decide +kernel

private def box7225_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram54_left.bind (run row7225Orientation.signs 26 0xb065b05454a3b563b4536053b54354a14031652143214230213043103210b365a153615342513251405140316521432121505130))).map Grid.toRows)
private def box7225_14_gram55_run0 : Option (Grid 12) := box7225_14_gram55_run0Rows.map Grid.ofRows
private theorem box7225_14_gram55_run0_eq : (box7225_14_gram54_left.bind (run row7225Orientation.signs 26 0xb065b05454a3b563b4536053b54354a14031652143214230213043103210b365a153615342513251405140316521432121505130)) = box7225_14_gram55_run0 := by decide +kernel

private theorem box7225_14_gram55_run : box7225_14_gram54_left.bind (run row7225Orientation.signs 26 0xb065b05454a3b563b4536053b54354a14031652143214230213043103210b365a153615342513251405140316521432121505130) = box7225_14_gram55_run0 :=
  box7225_14_gram55_run0_eq

def box7225_14_gram55 : Tree 12 := .close 26 0xb065b05454a3b563b4536053b54354a14031652143214230213043103210b365a153615342513251405140316521432121505130
private theorem box7225_14_gram55_checked : box7225_14_gram55.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram55_run (by decide +kernel)

private def box7225_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram54_right.bind (run row7225Orientation.signs 22 0xb165b15454a34351b541b450b5a7b086b16554a3ba73b57354104310b3656053605240516521215051305120))).map Grid.toRows)
private def box7225_14_gram56_run0 : Option (Grid 12) := box7225_14_gram56_run0Rows.map Grid.ofRows
private theorem box7225_14_gram56_run0_eq : (box7225_14_gram54_right.bind (run row7225Orientation.signs 22 0xb165b15454a34351b541b450b5a7b086b16554a3ba73b57354104310b3656053605240516521215051305120)) = box7225_14_gram56_run0 := by decide +kernel

private theorem box7225_14_gram56_run : box7225_14_gram54_right.bind (run row7225Orientation.signs 22 0xb165b15454a34351b541b450b5a7b086b16554a3ba73b57354104310b3656053605240516521215051305120) = box7225_14_gram56_run0 :=
  box7225_14_gram56_run0_eq

def box7225_14_gram56 : Tree 12 := .close 22 0xb165b15454a34351b541b450b5a7b086b16554a3ba73b57354104310b3656053605240516521215051305120
private theorem box7225_14_gram56_checked : box7225_14_gram56.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram56_run (by decide +kernel)

def box7225_14_gram54 : Tree 12 := .split 15 0xb573b0634251403143104210b3a8b8a7b3a7b18787a375a3a85340314310 0 5 (113993938136608) box7225_14_gram55 box7225_14_gram56
private theorem box7225_14_gram54_checked : box7225_14_gram54.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram54_run box7225_14_gram54_left_eq box7225_14_gram54_right_eq box7225_14_gram55_checked box7225_14_gram56_checked

def box7225_14_gram52 : Tree 12 := .split 5 0x32616153405151835163 3 10 (-38984041736017) box7225_14_gram53 box7225_14_gram54
private theorem box7225_14_gram52_checked : box7225_14_gram52.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram52_run box7225_14_gram52_left_eq box7225_14_gram52_right_eq box7225_14_gram53_checked box7225_14_gram54_checked

private def box7225_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram51_right.bind (run row7225Orientation.signs 7 0x2053321032502130325121505130))).map Grid.toRows)
private def box7225_14_gram57_run0 : Option (Grid 12) := box7225_14_gram57_run0Rows.map Grid.ofRows
private theorem box7225_14_gram57_run0_eq : (box7225_14_gram51_right.bind (run row7225Orientation.signs 7 0x2053321032502130325121505130)) = box7225_14_gram57_run0 := by decide +kernel

private theorem box7225_14_gram57_run : box7225_14_gram51_right.bind (run row7225Orientation.signs 7 0x2053321032502130325121505130) = box7225_14_gram57_run0 :=
  box7225_14_gram57_run0_eq

def box7225_14_gram57 : Tree 12 := .close 7 0x2053321032502130325121505130
private theorem box7225_14_gram57_checked : box7225_14_gram57.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram57_run (by decide +kernel)

def box7225_14_gram51 : Tree 12 := .split 0 0x0 3 5 (-62631685911922) box7225_14_gram52 box7225_14_gram57
private theorem box7225_14_gram51_checked : box7225_14_gram51.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram51_run box7225_14_gram51_left_eq box7225_14_gram51_right_eq box7225_14_gram52_checked box7225_14_gram57_checked

private def box7225_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram50_right.bind (run row7225Orientation.signs 8 0xa250873090737063a053605272515120))).map Grid.toRows)
private def box7225_14_gram58_run0 : Option (Grid 12) := box7225_14_gram58_run0Rows.map Grid.ofRows
private theorem box7225_14_gram58_run0_eq : (box7225_14_gram50_right.bind (run row7225Orientation.signs 8 0xa250873090737063a053605272515120)) = box7225_14_gram58_run0 := by decide +kernel

private theorem box7225_14_gram58_run : box7225_14_gram50_right.bind (run row7225Orientation.signs 8 0xa250873090737063a053605272515120) = box7225_14_gram58_run0 :=
  box7225_14_gram58_run0_eq

private def box7225_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram58_run0 0 0 3 5 (-62631685911922) false).map Grid.toRows)
private def box7225_14_gram58_left : Option (Grid 12) := box7225_14_gram58_leftRows.map Grid.ofRows
private theorem box7225_14_gram58_left_eq : splitChild? row7225Orientation.signs box7225_14_gram58_run0 0 0 3 5 (-62631685911922) false = box7225_14_gram58_left := by decide +kernel

private def box7225_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram58_run0 0 0 3 5 (-62631685911922) true).map Grid.toRows)
private def box7225_14_gram58_right : Option (Grid 12) := box7225_14_gram58_rightRows.map Grid.ofRows
private theorem box7225_14_gram58_right_eq : splitChild? row7225Orientation.signs box7225_14_gram58_run0 0 0 3 5 (-62631685911922) true = box7225_14_gram58_right := by decide +kernel

private def box7225_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram58_left.bind (run row7225Orientation.signs 32 0xb16551b4b15454a3b571b4514351b54165212170b450b086b165b19454a375638653b57172614351725140316521432154a042a0b48091702170b16590a4a063a6538453726172514251405140316521432142a09780a25021304310b187b586b086a285826590a4a983b5735163a063a653865376538153326142514051613065203210b3a8b8a75163a85361536053b06221707530))).map Grid.toRows)
private def box7225_14_gram59_run0 : Option (Grid 12) := box7225_14_gram59_run0Rows.map Grid.ofRows
private theorem box7225_14_gram59_run0_eq : (box7225_14_gram58_left.bind (run row7225Orientation.signs 32 0xb16551b4b15454a3b571b4514351b54165212170b450b086b165b19454a375638653b57172614351725140316521432154a042a0b48091702170b16590a4a063a6538453726172514251405140316521432142a09780a25021304310b187b586b086a285826590a4a983b5735163a063a653865376538153326142514051613065203210b3a8b8a75163a85361536053b06221707530)) = box7225_14_gram59_run0 := by decide +kernel

private def box7225_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram59_run0.bind (run row7225Orientation.signs 32 0xb16551b4b15454a3b571b4514351b54165212170b450b086b165b19454a375638653b57172614351725140316521432154a042a0b48091702170b16590a4a063a6538453726172514251405140316521432142a09780))).map Grid.toRows)
private def box7225_14_gram59_run32 : Option (Grid 12) := box7225_14_gram59_run32Rows.map Grid.ofRows
private theorem box7225_14_gram59_run32_eq : (box7225_14_gram59_run0.bind (run row7225Orientation.signs 32 0xb16551b4b15454a3b571b4514351b54165212170b450b086b165b19454a375638653b57172614351725140316521432154a042a0b48091702170b16590a4a063a6538453726172514251405140316521432142a09780)) = box7225_14_gram59_run32 := by decide +kernel

private def box7225_14_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram59_run32.bind (run row7225Orientation.signs 11 0xb16551b4b15454a3b571b4514351b54165212170b450))).map Grid.toRows)
private def box7225_14_gram59_run64 : Option (Grid 12) := box7225_14_gram59_run64Rows.map Grid.ofRows
private theorem box7225_14_gram59_run64_eq : (box7225_14_gram59_run32.bind (run row7225Orientation.signs 11 0xb16551b4b15454a3b571b4514351b54165212170b450)) = box7225_14_gram59_run64 := by decide +kernel

private theorem box7225_14_gram59_run : box7225_14_gram58_left.bind (run row7225Orientation.signs 75 0xb16551b4b15454a3b571b4514351b54165212170b450b086b165b19454a375638653b57172614351725140316521432154a042a0b48091702170b16590a4a063a6538453726172514251405140316521432142a09780a25021304310b187b586b086a285826590a4a983b5735163a063a653865376538153326142514051613065203210b3a8b8a75163a85361536053b06221707530) = box7225_14_gram59_run64 :=
  run_from_eq row7225Orientation.signs 32 43 0xb16551b4b15454a3b571b4514351b54165212170b450b086b165b19454a375638653b57172614351725140316521432154a042a0b48091702170b16590a4a063a6538453726172514251405140316521432142a09780a25021304310b187b586b086a285826590a4a983b5735163a063a653865376538153326142514051613065203210b3a8b8a75163a85361536053b06221707530 box7225_14_gram59_run0_eq (run_from_eq row7225Orientation.signs 32 11 0xb16551b4b15454a3b571b4514351b54165212170b450b086b165b19454a375638653b57172614351725140316521432154a042a0b48091702170b16590a4a063a6538453726172514251405140316521432142a09780 box7225_14_gram59_run32_eq (box7225_14_gram59_run64_eq))

def box7225_14_gram59 : Tree 12 := .close 75 0xb16551b4b15454a3b571b4514351b54165212170b450b086b165b19454a375638653b57172614351725140316521432154a042a0b48091702170b16590a4a063a6538453726172514251405140316521432142a09780a25021304310b187b586b086a285826590a4a983b5735163a063a653865376538153326142514051613065203210b3a8b8a75163a85361536053b06221707530
private theorem box7225_14_gram59_checked : box7225_14_gram59.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram59_run (by decide +kernel)

private def box7225_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram58_right.bind (run row7225Orientation.signs 19 0xb36576536521b380b570b086b062b8a7b28682a5a2533210217072507251217075a3a8536053))).map Grid.toRows)
private def box7225_14_gram60_run0 : Option (Grid 12) := box7225_14_gram60_run0Rows.map Grid.ofRows
private theorem box7225_14_gram60_run0_eq : (box7225_14_gram58_right.bind (run row7225Orientation.signs 19 0xb36576536521b380b570b086b062b8a7b28682a5a2533210217072507251217075a3a8536053)) = box7225_14_gram60_run0 := by decide +kernel

private theorem box7225_14_gram60_run : box7225_14_gram58_right.bind (run row7225Orientation.signs 19 0xb36576536521b380b570b086b062b8a7b28682a5a2533210217072507251217075a3a8536053) = box7225_14_gram60_run0 :=
  box7225_14_gram60_run0_eq

private def box7225_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram60_run0 0 0 3 10 (-38984041736017) false).map Grid.toRows)
private def box7225_14_gram60_left : Option (Grid 12) := box7225_14_gram60_leftRows.map Grid.ofRows
private theorem box7225_14_gram60_left_eq : splitChild? row7225Orientation.signs box7225_14_gram60_run0 0 0 3 10 (-38984041736017) false = box7225_14_gram60_left := by decide +kernel

private def box7225_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram60_run0 0 0 3 10 (-38984041736017) true).map Grid.toRows)
private def box7225_14_gram60_right : Option (Grid 12) := box7225_14_gram60_rightRows.map Grid.ofRows
private theorem box7225_14_gram60_right_eq : splitChild? row7225Orientation.signs box7225_14_gram60_run0 0 0 3 10 (-38984041736017) true = box7225_14_gram60_right := by decide +kernel

private def box7225_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram60_left.bind (run row7225Orientation.signs 4 0x605265a3a673a653))).map Grid.toRows)
private def box7225_14_gram61_run0 : Option (Grid 12) := box7225_14_gram61_run0Rows.map Grid.ofRows
private theorem box7225_14_gram61_run0_eq : (box7225_14_gram60_left.bind (run row7225Orientation.signs 4 0x605265a3a673a653)) = box7225_14_gram61_run0 := by decide +kernel

private theorem box7225_14_gram61_run : box7225_14_gram60_left.bind (run row7225Orientation.signs 4 0x605265a3a673a653) = box7225_14_gram61_run0 :=
  box7225_14_gram61_run0_eq

def box7225_14_gram61 : Tree 12 := .close 4 0x605265a3a673a653
private theorem box7225_14_gram61_checked : box7225_14_gram61.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram61_run (by decide +kernel)

private def box7225_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram60_right.bind (run row7225Orientation.signs 32 0xb651b5416521217051b661b5b165b15454a372614351652151702170b450b5a7b586b08654a37183ba7386737653b153726140316521432187b054a042a0217043103210b086a285b365826540a3b083a063765372614251403165215170217072504310a6b7b8a7b3a787a375a340a3ba73a063a853a653))).map Grid.toRows)
private def box7225_14_gram62_run0 : Option (Grid 12) := box7225_14_gram62_run0Rows.map Grid.ofRows
private theorem box7225_14_gram62_run0_eq : (box7225_14_gram60_right.bind (run row7225Orientation.signs 32 0xb651b5416521217051b661b5b165b15454a372614351652151702170b450b5a7b586b08654a37183ba7386737653b153726140316521432187b054a042a0217043103210b086a285b365826540a3b083a063765372614251403165215170217072504310a6b7b8a7b3a787a375a340a3ba73a063a853a653)) = box7225_14_gram62_run0 := by decide +kernel

private def box7225_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram62_run0.bind (run row7225Orientation.signs 28 0xb651b5416521217051b661b5b165b15454a372614351652151702170b450b5a7b586b08654a37183ba7386737653b1537261403165214321))).map Grid.toRows)
private def box7225_14_gram62_run32 : Option (Grid 12) := box7225_14_gram62_run32Rows.map Grid.ofRows
private theorem box7225_14_gram62_run32_eq : (box7225_14_gram62_run0.bind (run row7225Orientation.signs 28 0xb651b5416521217051b661b5b165b15454a372614351652151702170b450b5a7b586b08654a37183ba7386737653b1537261403165214321)) = box7225_14_gram62_run32 := by decide +kernel

private theorem box7225_14_gram62_run : box7225_14_gram60_right.bind (run row7225Orientation.signs 60 0xb651b5416521217051b661b5b165b15454a372614351652151702170b450b5a7b586b08654a37183ba7386737653b153726140316521432187b054a042a0217043103210b086a285b365826540a3b083a063765372614251403165215170217072504310a6b7b8a7b3a787a375a340a3ba73a063a853a653) = box7225_14_gram62_run32 :=
  run_from_eq row7225Orientation.signs 32 28 0xb651b5416521217051b661b5b165b15454a372614351652151702170b450b5a7b586b08654a37183ba7386737653b153726140316521432187b054a042a0217043103210b086a285b365826540a3b083a063765372614251403165215170217072504310a6b7b8a7b3a787a375a340a3ba73a063a853a653 box7225_14_gram62_run0_eq (box7225_14_gram62_run32_eq)

def box7225_14_gram62 : Tree 12 := .close 60 0xb651b5416521217051b661b5b165b15454a372614351652151702170b450b5a7b586b08654a37183ba7386737653b153726140316521432187b054a042a0217043103210b086a285b365826540a3b083a063765372614251403165215170217072504310a6b7b8a7b3a787a375a340a3ba73a063a853a653
private theorem box7225_14_gram62_checked : box7225_14_gram62.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram62_run (by decide +kernel)

def box7225_14_gram60 : Tree 12 := .split 19 0xb36576536521b380b570b086b062b8a7b28682a5a2533210217072507251217075a3a8536053 3 10 (-38984041736017) box7225_14_gram61 box7225_14_gram62
private theorem box7225_14_gram60_checked : box7225_14_gram60.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram60_run box7225_14_gram60_left_eq box7225_14_gram60_right_eq box7225_14_gram61_checked box7225_14_gram62_checked

def box7225_14_gram58 : Tree 12 := .split 8 0xa250873090737063a053605272515120 3 5 (-62631685911922) box7225_14_gram59 box7225_14_gram60
private theorem box7225_14_gram58_checked : box7225_14_gram58.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram58_run box7225_14_gram58_left_eq box7225_14_gram58_right_eq box7225_14_gram59_checked box7225_14_gram60_checked

def box7225_14_gram50 : Tree 12 := .split 2 0x75a3a673 0 5 (123462335456375) box7225_14_gram51 box7225_14_gram58
private theorem box7225_14_gram50_checked : box7225_14_gram50.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram50_run box7225_14_gram50_left_eq box7225_14_gram50_right_eq box7225_14_gram51_checked box7225_14_gram58_checked

def box7225_14_gram48 : Tree 12 := .split 1 0x5163 3 10 (-49189721213323) box7225_14_gram49 box7225_14_gram50
private theorem box7225_14_gram48_checked : box7225_14_gram48.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram48_run box7225_14_gram48_left_eq box7225_14_gram48_right_eq box7225_14_gram49_checked box7225_14_gram50_checked

private theorem box7225_14_gram63_run : box7225_14_gram47_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram47_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram47_right

private def box7225_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram47_right 0 0 3 10 (-49189721213323) false).map Grid.toRows)
private def box7225_14_gram63_left : Option (Grid 12) := box7225_14_gram63_leftRows.map Grid.ofRows
private theorem box7225_14_gram63_left_eq : splitChild? row7225Orientation.signs box7225_14_gram47_right 0 0 3 10 (-49189721213323) false = box7225_14_gram63_left := by decide +kernel

private def box7225_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram47_right 0 0 3 10 (-49189721213323) true).map Grid.toRows)
private def box7225_14_gram63_right : Option (Grid 12) := box7225_14_gram63_rightRows.map Grid.ofRows
private theorem box7225_14_gram63_right_eq : splitChild? row7225Orientation.signs box7225_14_gram47_right 0 0 3 10 (-49189721213323) true = box7225_14_gram63_right := by decide +kernel

private def box7225_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram63_left.bind (run row7225Orientation.signs 7 0x61525132217065737251517075a3))).map Grid.toRows)
private def box7225_14_gram64_run0 : Option (Grid 12) := box7225_14_gram64_run0Rows.map Grid.ofRows
private theorem box7225_14_gram64_run0_eq : (box7225_14_gram63_left.bind (run row7225Orientation.signs 7 0x61525132217065737251517075a3)) = box7225_14_gram64_run0 := by decide +kernel

private theorem box7225_14_gram64_run : box7225_14_gram63_left.bind (run row7225Orientation.signs 7 0x61525132217065737251517075a3) = box7225_14_gram64_run0 :=
  box7225_14_gram64_run0_eq

def box7225_14_gram64 : Tree 12 := .close 7 0x61525132217065737251517075a3
private theorem box7225_14_gram64_checked : box7225_14_gram64.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram64_run (by decide +kernel)

private def box7225_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram63_right.bind (run row7225Orientation.signs 4 0x5170b3a775a3a673))).map Grid.toRows)
private def box7225_14_gram65_run0 : Option (Grid 12) := box7225_14_gram65_run0Rows.map Grid.ofRows
private theorem box7225_14_gram65_run0_eq : (box7225_14_gram63_right.bind (run row7225Orientation.signs 4 0x5170b3a775a3a673)) = box7225_14_gram65_run0 := by decide +kernel

private theorem box7225_14_gram65_run : box7225_14_gram63_right.bind (run row7225Orientation.signs 4 0x5170b3a775a3a673) = box7225_14_gram65_run0 :=
  box7225_14_gram65_run0_eq

private def box7225_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram65_run0 0 0 0 5 (123462335456375) false).map Grid.toRows)
private def box7225_14_gram65_left : Option (Grid 12) := box7225_14_gram65_leftRows.map Grid.ofRows
private theorem box7225_14_gram65_left_eq : splitChild? row7225Orientation.signs box7225_14_gram65_run0 0 0 0 5 (123462335456375) false = box7225_14_gram65_left := by decide +kernel

private def box7225_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram65_run0 0 0 0 5 (123462335456375) true).map Grid.toRows)
private def box7225_14_gram65_right : Option (Grid 12) := box7225_14_gram65_rightRows.map Grid.ofRows
private theorem box7225_14_gram65_right_eq : splitChild? row7225Orientation.signs box7225_14_gram65_run0 0 0 0 5 (123462335456375) true = box7225_14_gram65_right := by decide +kernel

private def box7225_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram65_left.bind (run row7225Orientation.signs 5 0x53203210215332515130))).map Grid.toRows)
private def box7225_14_gram66_run0 : Option (Grid 12) := box7225_14_gram66_run0Rows.map Grid.ofRows
private theorem box7225_14_gram66_run0_eq : (box7225_14_gram65_left.bind (run row7225Orientation.signs 5 0x53203210215332515130)) = box7225_14_gram66_run0 := by decide +kernel

private theorem box7225_14_gram66_run : box7225_14_gram65_left.bind (run row7225Orientation.signs 5 0x53203210215332515130) = box7225_14_gram66_run0 :=
  box7225_14_gram66_run0_eq

def box7225_14_gram66 : Tree 12 := .close 5 0x53203210215332515130
private theorem box7225_14_gram66_checked : box7225_14_gram66.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram66_run (by decide +kernel)

private def box7225_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram65_right.bind (run row7225Orientation.signs 32 0x54b354a3b57375634351652121303210b36554a3b583b5736153513232516521432142a0213054103210b365b5737563a063a653a25360324251325140514031652121707250513043103210a05372617251405151702170a250a0637063a653a0536052725165215120))).map Grid.toRows)
private def box7225_14_gram67_run0 : Option (Grid 12) := box7225_14_gram67_run0Rows.map Grid.ofRows
private theorem box7225_14_gram67_run0_eq : (box7225_14_gram65_right.bind (run row7225Orientation.signs 32 0x54b354a3b57375634351652121303210b36554a3b583b5736153513232516521432142a0213054103210b365b5737563a063a653a25360324251325140514031652121707250513043103210a05372617251405151702170a250a0637063a653a0536052725165215120)) = box7225_14_gram67_run0 := by decide +kernel

private def box7225_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram67_run0.bind (run row7225Orientation.signs 21 0x54b354a3b57375634351652121303210b36554a3b583b5736153513232516521432142a0213054103210))).map Grid.toRows)
private def box7225_14_gram67_run32 : Option (Grid 12) := box7225_14_gram67_run32Rows.map Grid.ofRows
private theorem box7225_14_gram67_run32_eq : (box7225_14_gram67_run0.bind (run row7225Orientation.signs 21 0x54b354a3b57375634351652121303210b36554a3b583b5736153513232516521432142a0213054103210)) = box7225_14_gram67_run32 := by decide +kernel

private theorem box7225_14_gram67_run : box7225_14_gram65_right.bind (run row7225Orientation.signs 53 0x54b354a3b57375634351652121303210b36554a3b583b5736153513232516521432142a0213054103210b365b5737563a063a653a25360324251325140514031652121707250513043103210a05372617251405151702170a250a0637063a653a0536052725165215120) = box7225_14_gram67_run32 :=
  run_from_eq row7225Orientation.signs 32 21 0x54b354a3b57375634351652121303210b36554a3b583b5736153513232516521432142a0213054103210b365b5737563a063a653a25360324251325140514031652121707250513043103210a05372617251405151702170a250a0637063a653a0536052725165215120 box7225_14_gram67_run0_eq (box7225_14_gram67_run32_eq)

def box7225_14_gram67 : Tree 12 := .close 53 0x54b354a3b57375634351652121303210b36554a3b583b5736153513232516521432142a0213054103210b365b5737563a063a653a25360324251325140514031652121707250513043103210a05372617251405151702170a250a0637063a653a0536052725165215120
private theorem box7225_14_gram67_checked : box7225_14_gram67.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram67_run (by decide +kernel)

def box7225_14_gram65 : Tree 12 := .split 4 0x5170b3a775a3a673 0 5 (123462335456375) box7225_14_gram66 box7225_14_gram67
private theorem box7225_14_gram65_checked : box7225_14_gram65.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram65_run box7225_14_gram65_left_eq box7225_14_gram65_right_eq box7225_14_gram66_checked box7225_14_gram67_checked

def box7225_14_gram63 : Tree 12 := .split 0 0x0 3 10 (-49189721213323) box7225_14_gram64 box7225_14_gram65
private theorem box7225_14_gram63_checked : box7225_14_gram63.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram63_run box7225_14_gram63_left_eq box7225_14_gram63_right_eq box7225_14_gram64_checked box7225_14_gram65_checked

def box7225_14_gram47 : Tree 12 := .split 0 0x0 3 5 (-51347244694185) box7225_14_gram48 box7225_14_gram63
private theorem box7225_14_gram47_checked : box7225_14_gram47.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram47_run box7225_14_gram47_left_eq box7225_14_gram47_right_eq box7225_14_gram48_checked box7225_14_gram63_checked

private def box7225_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram46_right.bind (run row7225Orientation.signs 32 0xb165b1a4a163a653b453ba71b57175216521432154a042a05160a250723061302130532043103210a6b7b365b165a165a063ba53a65350626032b5714251405140317521652143703260516072307130613021303210a6b7b365706350626032ba7172613261213061203210b165a1536521b5707530213076b8b187b0865163b870326087306130806370635063b062a052605265215120))).map Grid.toRows)
private def box7225_14_gram68_run0 : Option (Grid 12) := box7225_14_gram68_run0Rows.map Grid.ofRows
private theorem box7225_14_gram68_run0_eq : (box7225_14_gram46_right.bind (run row7225Orientation.signs 32 0xb165b1a4a163a653b453ba71b57175216521432154a042a05160a250723061302130532043103210a6b7b365b165a165a063ba53a65350626032b5714251405140317521652143703260516072307130613021303210a6b7b365706350626032ba7172613261213061203210b165a1536521b5707530213076b8b187b0865163b870326087306130806370635063b062a052605265215120)) = box7225_14_gram68_run0 := by decide +kernel

private def box7225_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram68_run0.bind (run row7225Orientation.signs 32 0xb165b1a4a163a653b453ba71b57175216521432154a042a05160a250723061302130532043103210a6b7b365b165a165a063ba53a65350626032b5714251405140317521652143703260516072307130613021303210a6b7))).map Grid.toRows)
private def box7225_14_gram68_run32 : Option (Grid 12) := box7225_14_gram68_run32Rows.map Grid.ofRows
private theorem box7225_14_gram68_run32_eq : (box7225_14_gram68_run0.bind (run row7225Orientation.signs 32 0xb165b1a4a163a653b453ba71b57175216521432154a042a05160a250723061302130532043103210a6b7b365b165a165a063ba53a65350626032b5714251405140317521652143703260516072307130613021303210a6b7)) = box7225_14_gram68_run32 := by decide +kernel

private def box7225_14_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram68_run32.bind (run row7225Orientation.signs 12 0xb165b1a4a163a653b453ba71b57175216521432154a042a0))).map Grid.toRows)
private def box7225_14_gram68_run64 : Option (Grid 12) := box7225_14_gram68_run64Rows.map Grid.ofRows
private theorem box7225_14_gram68_run64_eq : (box7225_14_gram68_run32.bind (run row7225Orientation.signs 12 0xb165b1a4a163a653b453ba71b57175216521432154a042a0)) = box7225_14_gram68_run64 := by decide +kernel

private theorem box7225_14_gram68_run : box7225_14_gram46_right.bind (run row7225Orientation.signs 76 0xb165b1a4a163a653b453ba71b57175216521432154a042a05160a250723061302130532043103210a6b7b365b165a165a063ba53a65350626032b5714251405140317521652143703260516072307130613021303210a6b7b365706350626032ba7172613261213061203210b165a1536521b5707530213076b8b187b0865163b870326087306130806370635063b062a052605265215120) = box7225_14_gram68_run64 :=
  run_from_eq row7225Orientation.signs 32 44 0xb165b1a4a163a653b453ba71b57175216521432154a042a05160a250723061302130532043103210a6b7b365b165a165a063ba53a65350626032b5714251405140317521652143703260516072307130613021303210a6b7b365706350626032ba7172613261213061203210b165a1536521b5707530213076b8b187b0865163b870326087306130806370635063b062a052605265215120 box7225_14_gram68_run0_eq (run_from_eq row7225Orientation.signs 32 12 0xb165b1a4a163a653b453ba71b57175216521432154a042a05160a250723061302130532043103210a6b7b365b165a165a063ba53a65350626032b5714251405140317521652143703260516072307130613021303210a6b7 box7225_14_gram68_run32_eq (box7225_14_gram68_run64_eq))

def box7225_14_gram68 : Tree 12 := .close 76 0xb165b1a4a163a653b453ba71b57175216521432154a042a05160a250723061302130532043103210a6b7b365b165a165a063ba53a65350626032b5714251405140317521652143703260516072307130613021303210a6b7b365706350626032ba7172613261213061203210b165a1536521b5707530213076b8b187b0865163b870326087306130806370635063b062a052605265215120
private theorem box7225_14_gram68_checked : box7225_14_gram68.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram68_run (by decide +kernel)

def box7225_14_gram46 : Tree 12 := .split 0 0x0 0 5 (142399130095908) box7225_14_gram47 box7225_14_gram68
private theorem box7225_14_gram46_checked : box7225_14_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram46_run box7225_14_gram46_left_eq box7225_14_gram46_right_eq box7225_14_gram47_checked box7225_14_gram68_checked

def box7225_14_gram44 : Tree 12 := .split 0 0x0 3 10 (-69601080167935) box7225_14_gram45 box7225_14_gram46
theorem box7225_14_gram44_checked : box7225_14_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram44_run box7225_14_gram44_left_eq box7225_14_gram44_right_eq box7225_14_gram45_checked box7225_14_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
