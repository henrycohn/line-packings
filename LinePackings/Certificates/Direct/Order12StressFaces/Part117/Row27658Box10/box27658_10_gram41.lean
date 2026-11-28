module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram40_left.bind (run row27658Orientation.signs 8 0x73203210213032102130321021303270))).map Grid.toRows)
private def box27658_10_gram41_run0 : Option (Grid 12) := box27658_10_gram41_run0Rows.map Grid.ofRows
private theorem box27658_10_gram41_run0_eq : (box27658_10_gram40_left.bind (run row27658Orientation.signs 8 0x73203210213032102130321021303270)) = box27658_10_gram41_run0 := by decide +kernel

private theorem box27658_10_gram41_run : box27658_10_gram40_left.bind (run row27658Orientation.signs 8 0x73203210213032102130321021303270) = box27658_10_gram41_run0 :=
  box27658_10_gram41_run0_eq

private def box27658_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram41_run0 0 0 1 7 (-92325316922573) false).map Grid.toRows)
private def box27658_10_gram41_left : Option (Grid 12) := box27658_10_gram41_leftRows.map Grid.ofRows
private theorem box27658_10_gram41_left_eq : splitChild? row27658Orientation.signs box27658_10_gram41_run0 0 0 1 7 (-92325316922573) false = box27658_10_gram41_left := by decide +kernel

private def box27658_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram41_run0 0 0 1 7 (-92325316922573) true).map Grid.toRows)
private def box27658_10_gram41_right : Option (Grid 12) := box27658_10_gram41_rightRows.map Grid.ofRows
private theorem box27658_10_gram41_right_eq : splitChild? row27658Orientation.signs box27658_10_gram41_run0 0 0 1 7 (-92325316922573) true = box27658_10_gram41_right := by decide +kernel

private theorem box27658_10_gram42_run : box27658_10_gram41_left.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram41_left :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram41_left

private def box27658_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram41_left 0 0 0 7 (46685152228993) false).map Grid.toRows)
private def box27658_10_gram42_left : Option (Grid 12) := box27658_10_gram42_leftRows.map Grid.ofRows
private theorem box27658_10_gram42_left_eq : splitChild? row27658Orientation.signs box27658_10_gram41_left 0 0 0 7 (46685152228993) false = box27658_10_gram42_left := by decide +kernel

private def box27658_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram41_left 0 0 0 7 (46685152228993) true).map Grid.toRows)
private def box27658_10_gram42_right : Option (Grid 12) := box27658_10_gram42_rightRows.map Grid.ofRows
private theorem box27658_10_gram42_right_eq : splitChild? row27658Orientation.signs box27658_10_gram41_left 0 0 0 7 (46685152228993) true = box27658_10_gram42_right := by decide +kernel

private def box27658_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram42_left.bind (run row27658Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27658_10_gram43_run0 : Option (Grid 12) := box27658_10_gram43_run0Rows.map Grid.ofRows
private theorem box27658_10_gram43_run0_eq : (box27658_10_gram42_left.bind (run row27658Orientation.signs 2 0x73207310)) = box27658_10_gram43_run0 := by decide +kernel

private theorem box27658_10_gram43_run : box27658_10_gram42_left.bind (run row27658Orientation.signs 2 0x73207310) = box27658_10_gram43_run0 :=
  box27658_10_gram43_run0_eq

def box27658_10_gram43 : Tree 12 := .close 2 0x73207310
private theorem box27658_10_gram43_checked : box27658_10_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram43_run (by decide +kernel)

private def box27658_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram42_right.bind (run row27658Orientation.signs 8 0x50735321502173203210213032707310))).map Grid.toRows)
private def box27658_10_gram44_run0 : Option (Grid 12) := box27658_10_gram44_run0Rows.map Grid.ofRows
private theorem box27658_10_gram44_run0_eq : (box27658_10_gram42_right.bind (run row27658Orientation.signs 8 0x50735321502173203210213032707310)) = box27658_10_gram44_run0 := by decide +kernel

private theorem box27658_10_gram44_run : box27658_10_gram42_right.bind (run row27658Orientation.signs 8 0x50735321502173203210213032707310) = box27658_10_gram44_run0 :=
  box27658_10_gram44_run0_eq

private def box27658_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram44_run0 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27658_10_gram44_left : Option (Grid 12) := box27658_10_gram44_leftRows.map Grid.ofRows
private theorem box27658_10_gram44_left_eq : splitChild? row27658Orientation.signs box27658_10_gram44_run0 0 0 1 7 (-103645249932293) false = box27658_10_gram44_left := by decide +kernel

private def box27658_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram44_run0 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27658_10_gram44_right : Option (Grid 12) := box27658_10_gram44_rightRows.map Grid.ofRows
private theorem box27658_10_gram44_right_eq : splitChild? row27658Orientation.signs box27658_10_gram44_run0 0 0 1 7 (-103645249932293) true = box27658_10_gram44_right := by decide +kernel

private def box27658_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram44_left.bind (run row27658Orientation.signs 13 0x90539540b083807390539540b384a45140514350531054715071))).map Grid.toRows)
private def box27658_10_gram45_run0 : Option (Grid 12) := box27658_10_gram45_run0Rows.map Grid.ofRows
private theorem box27658_10_gram45_run0_eq : (box27658_10_gram44_left.bind (run row27658Orientation.signs 13 0x90539540b083807390539540b384a45140514350531054715071)) = box27658_10_gram45_run0 := by decide +kernel

private theorem box27658_10_gram45_run : box27658_10_gram44_left.bind (run row27658Orientation.signs 13 0x90539540b083807390539540b384a45140514350531054715071) = box27658_10_gram45_run0 :=
  box27658_10_gram45_run0_eq

private def box27658_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram45_run0 0 0 0 7 (58575734706966) false).map Grid.toRows)
private def box27658_10_gram45_left : Option (Grid 12) := box27658_10_gram45_leftRows.map Grid.ofRows
private theorem box27658_10_gram45_left_eq : splitChild? row27658Orientation.signs box27658_10_gram45_run0 0 0 0 7 (58575734706966) false = box27658_10_gram45_left := by decide +kernel

private def box27658_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram45_run0 0 0 0 7 (58575734706966) true).map Grid.toRows)
private def box27658_10_gram45_right : Option (Grid 12) := box27658_10_gram45_rightRows.map Grid.ofRows
private theorem box27658_10_gram45_right_eq : splitChild? row27658Orientation.signs box27658_10_gram45_run0 0 0 0 7 (58575734706966) true = box27658_10_gram45_right := by decide +kernel

private def box27658_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram45_left.bind (run row27658Orientation.signs 1 0x5170))).map Grid.toRows)
private def box27658_10_gram46_run0 : Option (Grid 12) := box27658_10_gram46_run0Rows.map Grid.ofRows
private theorem box27658_10_gram46_run0_eq : (box27658_10_gram45_left.bind (run row27658Orientation.signs 1 0x5170)) = box27658_10_gram46_run0 := by decide +kernel

private theorem box27658_10_gram46_run : box27658_10_gram45_left.bind (run row27658Orientation.signs 1 0x5170) = box27658_10_gram46_run0 :=
  box27658_10_gram46_run0_eq

def box27658_10_gram46 : Tree 12 := .close 1 0x5170
private theorem box27658_10_gram46_checked : box27658_10_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram46_run (by decide +kernel)

private def box27658_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram45_right.bind (run row27658Orientation.signs 32 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296b184b084819390738073925391526132b281527198708470927082709170a4509740b54095402130732053103210b184b08481938073925390539152a05252715021984095402130732053103210b193925390535021b2909870847095402130531032109175b084807390538271527180715021327091702170974095407310))).map Grid.toRows)
private def box27658_10_gram47_run0 : Option (Grid 12) := box27658_10_gram47_run0Rows.map Grid.ofRows
private theorem box27658_10_gram47_run0_eq : (box27658_10_gram45_right.bind (run row27658Orientation.signs 32 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296b184b084819390738073925391526132b281527198708470927082709170a4509740b54095402130732053103210b184b08481938073925390539152a05252715021984095402130732053103210b193925390535021b2909870847095402130531032109175b084807390538271527180715021327091702170974095407310)) = box27658_10_gram47_run0 := by decide +kernel

private def box27658_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram47_run0.bind (run row27658Orientation.signs 32 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296b184b084819390738073925391526132b281527198708470927082709170a4509740b54095402130732053103210b184b08481938073925390539152a0525271))).map Grid.toRows)
private def box27658_10_gram47_run32 : Option (Grid 12) := box27658_10_gram47_run32Rows.map Grid.ofRows
private theorem box27658_10_gram47_run32_eq : (box27658_10_gram47_run0.bind (run row27658Orientation.signs 32 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296b184b084819390738073925391526132b281527198708470927082709170a4509740b54095402130732053103210b184b08481938073925390539152a0525271)) = box27658_10_gram47_run32 := by decide +kernel

private def box27658_10_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram47_run32.bind (run row27658Orientation.signs 32 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296))).map Grid.toRows)
private def box27658_10_gram47_run64 : Option (Grid 12) := box27658_10_gram47_run64Rows.map Grid.ofRows
private theorem box27658_10_gram47_run64_eq : (box27658_10_gram47_run32.bind (run row27658Orientation.signs 32 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296)) = box27658_10_gram47_run64 := by decide +kernel

private def box27658_10_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram47_run64.bind (run row27658Orientation.signs 26 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265))).map Grid.toRows)
private def box27658_10_gram47_run96 : Option (Grid 12) := box27658_10_gram47_run96Rows.map Grid.ofRows
private theorem box27658_10_gram47_run96_eq : (box27658_10_gram47_run64.bind (run row27658Orientation.signs 26 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265)) = box27658_10_gram47_run96 := by decide +kernel

private theorem box27658_10_gram47_run : box27658_10_gram45_right.bind (run row27658Orientation.signs 122 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296b184b084819390738073925391526132b281527198708470927082709170a4509740b54095402130732053103210b184b08481938073925390539152a05252715021984095402130732053103210b193925390535021b2909870847095402130531032109175b084807390538271527180715021327091702170974095407310) = box27658_10_gram47_run96 :=
  run_from_eq row27658Orientation.signs 32 90 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296b184b084819390738073925391526132b281527198708470927082709170a4509740b54095402130732053103210b184b08481938073925390539152a05252715021984095402130732053103210b193925390535021b2909870847095402130531032109175b084807390538271527180715021327091702170974095407310 box27658_10_gram47_run0_eq (run_from_eq row27658Orientation.signs 32 58 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296b184b084819390738073925391526132b281527198708470927082709170a4509740b54095402130732053103210b184b08481938073925390539152a0525271 box27658_10_gram47_run32_eq (run_from_eq row27658Orientation.signs 32 26 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296 box27658_10_gram47_run64_eq (box27658_10_gram47_run96_eq)))

private def box27658_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram47_run96 0 0 1 7 (-109305216437153) false).map Grid.toRows)
private def box27658_10_gram47_left : Option (Grid 12) := box27658_10_gram47_leftRows.map Grid.ofRows
private theorem box27658_10_gram47_left_eq : splitChild? row27658Orientation.signs box27658_10_gram47_run96 0 0 1 7 (-109305216437153) false = box27658_10_gram47_left := by decide +kernel

private def box27658_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram47_run96 0 0 1 7 (-109305216437153) true).map Grid.toRows)
private def box27658_10_gram47_right : Option (Grid 12) := box27658_10_gram47_rightRows.map Grid.ofRows
private theorem box27658_10_gram47_right_eq : splitChild? row27658Orientation.signs box27658_10_gram47_run96 0 0 1 7 (-109305216437153) true = box27658_10_gram47_right := by decide +kernel

private def box27658_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram47_left.bind (run row27658Orientation.signs 31 0x10a5a165a065a0b4b08465939562635260526532405153418470a450435095405310321065baa0b4b0849073807392535471527180715071b62121707310))).map Grid.toRows)
private def box27658_10_gram48_run0 : Option (Grid 12) := box27658_10_gram48_run0Rows.map Grid.ofRows
private theorem box27658_10_gram48_run0_eq : (box27658_10_gram47_left.bind (run row27658Orientation.signs 31 0x10a5a165a065a0b4b08465939562635260526532405153418470a450435095405310321065baa0b4b0849073807392535471527180715071b62121707310)) = box27658_10_gram48_run0 := by decide +kernel

private theorem box27658_10_gram48_run : box27658_10_gram47_left.bind (run row27658Orientation.signs 31 0x10a5a165a065a0b4b08465939562635260526532405153418470a450435095405310321065baa0b4b0849073807392535471527180715071b62121707310) = box27658_10_gram48_run0 :=
  box27658_10_gram48_run0_eq

def box27658_10_gram48 : Tree 12 := .close 31 0x10a5a165a065a0b4b08465939562635260526532405153418470a450435095405310321065baa0b4b0849073807392535471527180715071b62121707310
private theorem box27658_10_gram48_checked : box27658_10_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram48_run (by decide +kernel)

private def box27658_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram47_right.bind (run row27658Orientation.signs 20 0x956395626352953253105210321065ba63959265b592b2818271527150719541b621502191702170))).map Grid.toRows)
private def box27658_10_gram49_run0 : Option (Grid 12) := box27658_10_gram49_run0Rows.map Grid.ofRows
private theorem box27658_10_gram49_run0_eq : (box27658_10_gram47_right.bind (run row27658Orientation.signs 20 0x956395626352953253105210321065ba63959265b592b2818271527150719541b621502191702170)) = box27658_10_gram49_run0 := by decide +kernel

private theorem box27658_10_gram49_run : box27658_10_gram47_right.bind (run row27658Orientation.signs 20 0x956395626352953253105210321065ba63959265b592b2818271527150719541b621502191702170) = box27658_10_gram49_run0 :=
  box27658_10_gram49_run0_eq

def box27658_10_gram49 : Tree 12 := .close 20 0x956395626352953253105210321065ba63959265b592b2818271527150719541b621502191702170
private theorem box27658_10_gram49_checked : box27658_10_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram49_run (by decide +kernel)

def box27658_10_gram47 : Tree 12 := .split 122 0x65bab29692656132b281b62165bab29663959265b184819391526132b281b62198708270974065bab2966395b540954065ba9265b62165bab2969265b184b0848193907380739253915261526132b2819740b5409540213073205310321065bab62150219870847082709170b296b281b621b296b184b084819390738073925391526132b281527198708470927082709170a4509740b54095402130732053103210b184b08481938073925390539152a05252715021984095402130732053103210b193925390535021b2909870847095402130531032109175b084807390538271527180715021327091702170974095407310 1 7 (-109305216437153) box27658_10_gram48 box27658_10_gram49
private theorem box27658_10_gram47_checked : box27658_10_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram47_run box27658_10_gram47_left_eq box27658_10_gram47_right_eq box27658_10_gram48_checked box27658_10_gram49_checked

def box27658_10_gram45 : Tree 12 := .split 13 0x90539540b083807390539540b384a45140514350531054715071 0 7 (58575734706966) box27658_10_gram46 box27658_10_gram47
private theorem box27658_10_gram45_checked : box27658_10_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram45_run box27658_10_gram45_left_eq box27658_10_gram45_right_eq box27658_10_gram46_checked box27658_10_gram47_checked

private def box27658_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram44_right.bind (run row27658Orientation.signs 32 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584b0848593819398738573827391738073a05261325071705140518541b6218470547032709170a45098409740b5409540b140713021307320731053103210b296b284b084807392536132b281a4514251705140515021b690b2908470b1709540213053105210b084b08382738073a05260525471827152715071407132707310))).map Grid.toRows)
private def box27658_10_gram50_run0 : Option (Grid 12) := box27658_10_gram50_run0Rows.map Grid.ofRows
private theorem box27658_10_gram50_run0_eq : (box27658_10_gram44_right.bind (run row27658Orientation.signs 32 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584b0848593819398738573827391738073a05261325071705140518541b6218470547032709170a45098409740b5409540b140713021307320731053103210b296b284b084807392536132b281a4514251705140515021b690b2908470b1709540213053105210b084b08382738073a05260525471827152715071407132707310)) = box27658_10_gram50_run0 := by decide +kernel

private def box27658_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram50_run0.bind (run row27658Orientation.signs 32 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584b0848593819398738573827391738073a05261325071705140518541b6218470547032709170a45098409740b5409540b140713021307320731053103210b296))).map Grid.toRows)
private def box27658_10_gram50_run32 : Option (Grid 12) := box27658_10_gram50_run32Rows.map Grid.ofRows
private theorem box27658_10_gram50_run32_eq : (box27658_10_gram50_run0.bind (run row27658Orientation.signs 32 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584b0848593819398738573827391738073a05261325071705140518541b6218470547032709170a45098409740b5409540b140713021307320731053103210b296)) = box27658_10_gram50_run32 := by decide +kernel

private def box27658_10_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram50_run32.bind (run row27658Orientation.signs 20 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584))).map Grid.toRows)
private def box27658_10_gram50_run64 : Option (Grid 12) := box27658_10_gram50_run64Rows.map Grid.ofRows
private theorem box27658_10_gram50_run64_eq : (box27658_10_gram50_run32.bind (run row27658Orientation.signs 20 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584)) = box27658_10_gram50_run64 := by decide +kernel

private theorem box27658_10_gram50_run : box27658_10_gram44_right.bind (run row27658Orientation.signs 84 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584b0848593819398738573827391738073a05261325071705140518541b6218470547032709170a45098409740b5409540b140713021307320731053103210b296b284b084807392536132b281a4514251705140515021b690b2908470b1709540213053105210b084b08382738073a05260525471827152715071407132707310) = box27658_10_gram50_run64 :=
  run_from_eq row27658Orientation.signs 32 52 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584b0848593819398738573827391738073a05261325071705140518541b6218470547032709170a45098409740b5409540b140713021307320731053103210b296b284b084807392536132b281a4514251705140515021b690b2908470b1709540213053105210b084b08382738073a05260525471827152715071407132707310 box27658_10_gram50_run0_eq (run_from_eq row27658Orientation.signs 32 20 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584b0848593819398738573827391738073a05261325071705140518541b6218470547032709170a45098409740b5409540b140713021307320731053103210b296 box27658_10_gram50_run32_eq (box27658_10_gram50_run64_eq))

def box27658_10_gram50 : Tree 12 := .close 84 0x86a5a8b48573653285418621847054703270a450a84021307320731053105210321065baa0b4b584b0848593819398738573827391738073a05261325071705140518541b6218470547032709170a45098409740b5409540b140713021307320731053103210b296b284b084807392536132b281a4514251705140515021b690b2908470b1709540213053105210b084b08382738073a05260525471827152715071407132707310
private theorem box27658_10_gram50_checked : box27658_10_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram50_run (by decide +kernel)

def box27658_10_gram44 : Tree 12 := .split 8 0x50735321502173203210213032707310 1 7 (-103645249932293) box27658_10_gram45 box27658_10_gram50
private theorem box27658_10_gram44_checked : box27658_10_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram44_run box27658_10_gram44_left_eq box27658_10_gram44_right_eq box27658_10_gram45_checked box27658_10_gram50_checked

def box27658_10_gram42 : Tree 12 := .split 0 0x0 0 7 (46685152228993) box27658_10_gram43 box27658_10_gram44
private theorem box27658_10_gram42_checked : box27658_10_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram42_run box27658_10_gram42_left_eq box27658_10_gram42_right_eq box27658_10_gram43_checked box27658_10_gram44_checked

private def box27658_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram41_right.bind (run row27658Orientation.signs 9 0x703171307320731032107031213032707310))).map Grid.toRows)
private def box27658_10_gram51_run0 : Option (Grid 12) := box27658_10_gram51_run0Rows.map Grid.ofRows
private theorem box27658_10_gram51_run0_eq : (box27658_10_gram41_right.bind (run row27658Orientation.signs 9 0x703171307320731032107031213032707310)) = box27658_10_gram51_run0 := by decide +kernel

private theorem box27658_10_gram51_run : box27658_10_gram41_right.bind (run row27658Orientation.signs 9 0x703171307320731032107031213032707310) = box27658_10_gram51_run0 :=
  box27658_10_gram51_run0_eq

def box27658_10_gram51 : Tree 12 := .close 9 0x703171307320731032107031213032707310
private theorem box27658_10_gram51_checked : box27658_10_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram51_run (by decide +kernel)

def box27658_10_gram41 : Tree 12 := .split 8 0x73203210213032102130321021303270 1 7 (-92325316922573) box27658_10_gram42 box27658_10_gram51
theorem box27658_10_gram41_checked : box27658_10_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram41_run box27658_10_gram41_left_eq box27658_10_gram41_right_eq box27658_10_gram42_checked box27658_10_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
