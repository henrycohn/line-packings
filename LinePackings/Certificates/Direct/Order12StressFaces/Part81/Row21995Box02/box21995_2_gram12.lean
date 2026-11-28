module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

/-! # Gram checks for row 21995 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_2_gram12_run : box21995_2_gram11_left.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram11_left :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram11_left

private def box21995_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram11_left 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box21995_2_gram12_left : Option (Grid 12) := box21995_2_gram12_leftRows.map Grid.ofRows
private theorem box21995_2_gram12_left_eq : splitChild? row21995Orientation.signs box21995_2_gram11_left 0 0 0 5 (183316780378975) false = box21995_2_gram12_left := by decide +kernel

private def box21995_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram11_left 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box21995_2_gram12_right : Option (Grid 12) := box21995_2_gram12_rightRows.map Grid.ofRows
private theorem box21995_2_gram12_right_eq : splitChild? row21995Orientation.signs box21995_2_gram11_left 0 0 0 5 (183316780378975) true = box21995_2_gram12_right := by decide +kernel

private def box21995_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram12_left.bind (run row21995Orientation.signs 17 0x738521532130321075322130321086b973852153b690b49021303210b05121505310))).map Grid.toRows)
private def box21995_2_gram13_run0 : Option (Grid 12) := box21995_2_gram13_run0Rows.map Grid.ofRows
private theorem box21995_2_gram13_run0_eq : (box21995_2_gram12_left.bind (run row21995Orientation.signs 17 0x738521532130321075322130321086b973852153b690b49021303210b05121505310)) = box21995_2_gram13_run0 := by decide +kernel

private theorem box21995_2_gram13_run : box21995_2_gram12_left.bind (run row21995Orientation.signs 17 0x738521532130321075322130321086b973852153b690b49021303210b05121505310) = box21995_2_gram13_run0 :=
  box21995_2_gram13_run0_eq

private def box21995_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram13_run0 0 0 1 11 (74860611466206) false).map Grid.toRows)
private def box21995_2_gram13_left : Option (Grid 12) := box21995_2_gram13_leftRows.map Grid.ofRows
private theorem box21995_2_gram13_left_eq : splitChild? row21995Orientation.signs box21995_2_gram13_run0 0 0 1 11 (74860611466206) false = box21995_2_gram13_left := by decide +kernel

private def box21995_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram13_run0 0 0 1 11 (74860611466206) true).map Grid.toRows)
private def box21995_2_gram13_right : Option (Grid 12) := box21995_2_gram13_rightRows.map Grid.ofRows
private theorem box21995_2_gram13_right_eq : splitChild? row21995Orientation.signs box21995_2_gram13_run0 0 0 1 11 (74860611466206) true = box21995_2_gram13_right := by decide +kernel

private def box21995_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram13_left.bind (run row21995Orientation.signs 32 0x41baa1b8a1b4a854a5b184b154b1b4518451b46054b1548184514051b49084baa8b784b6a1b454b1b7814051b690b490b46071857153753286b154b1b05161b0))).map Grid.toRows)
private def box21995_2_gram14_run0 : Option (Grid 12) := box21995_2_gram14_run0Rows.map Grid.ofRows
private theorem box21995_2_gram14_run0_eq : (box21995_2_gram13_left.bind (run row21995Orientation.signs 32 0x41baa1b8a1b4a854a5b184b154b1b4518451b46054b1548184514051b49084baa8b784b6a1b454b1b7814051b690b490b46071857153753286b154b1b05161b0)) = box21995_2_gram14_run0 := by decide +kernel

private theorem box21995_2_gram14_run : box21995_2_gram13_left.bind (run row21995Orientation.signs 32 0x41baa1b8a1b4a854a5b184b154b1b4518451b46054b1548184514051b49084baa8b784b6a1b454b1b7814051b690b490b46071857153753286b154b1b05161b0) = box21995_2_gram14_run0 :=
  box21995_2_gram14_run0_eq

def box21995_2_gram14 : Tree 12 := .close 32 0x41baa1b8a1b4a854a5b184b154b1b4518451b46054b1548184514051b49084baa8b784b6a1b454b1b7814051b690b490b46071857153753286b154b1b05161b0
private theorem box21995_2_gram14_checked : box21995_2_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram14_run (by decide +kernel)

private def box21995_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram13_right.bind (run row21995Orientation.signs 32 0x405154b15481b490946084ba4051b490946054b154814051b490946084ba54b14051b490946054b14051b490946054818451405184baa8b754b1b781b49094607153405173857185753254b184b67385753286b161b0b490b4607385b7627652753265b1b251b05161b021303210))).map Grid.toRows)
private def box21995_2_gram15_run0 : Option (Grid 12) := box21995_2_gram15_run0Rows.map Grid.ofRows
private theorem box21995_2_gram15_run0_eq : (box21995_2_gram13_right.bind (run row21995Orientation.signs 32 0x405154b15481b490946084ba4051b490946054b154814051b490946084ba54b14051b490946054b14051b490946054818451405184baa8b754b1b781b49094607153405173857185753254b184b67385753286b161b0b490b4607385b7627652753265b1b251b05161b021303210)) = box21995_2_gram15_run0 := by decide +kernel

private def box21995_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram15_run0.bind (run row21995Orientation.signs 23 0x405154b15481b490946084ba4051b490946054b154814051b490946084ba54b14051b490946054b14051b4909460))).map Grid.toRows)
private def box21995_2_gram15_run32 : Option (Grid 12) := box21995_2_gram15_run32Rows.map Grid.ofRows
private theorem box21995_2_gram15_run32_eq : (box21995_2_gram15_run0.bind (run row21995Orientation.signs 23 0x405154b15481b490946084ba4051b490946054b154814051b490946084ba54b14051b490946054b14051b4909460)) = box21995_2_gram15_run32 := by decide +kernel

private theorem box21995_2_gram15_run : box21995_2_gram13_right.bind (run row21995Orientation.signs 55 0x405154b15481b490946084ba4051b490946054b154814051b490946084ba54b14051b490946054b14051b490946054818451405184baa8b754b1b781b49094607153405173857185753254b184b67385753286b161b0b490b4607385b7627652753265b1b251b05161b021303210) = box21995_2_gram15_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x405154b15481b490946084ba4051b490946054b154814051b490946084ba54b14051b490946054b14051b490946054818451405184baa8b754b1b781b49094607153405173857185753254b184b67385753286b161b0b490b4607385b7627652753265b1b251b05161b021303210 box21995_2_gram15_run0_eq (box21995_2_gram15_run32_eq)

private def box21995_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram15_run32 0 0 0 5 (172527075138806) false).map Grid.toRows)
private def box21995_2_gram15_left : Option (Grid 12) := box21995_2_gram15_leftRows.map Grid.ofRows
private theorem box21995_2_gram15_left_eq : splitChild? row21995Orientation.signs box21995_2_gram15_run32 0 0 0 5 (172527075138806) false = box21995_2_gram15_left := by decide +kernel

private def box21995_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram15_run32 0 0 0 5 (172527075138806) true).map Grid.toRows)
private def box21995_2_gram15_right : Option (Grid 12) := box21995_2_gram15_rightRows.map Grid.ofRows
private theorem box21995_2_gram15_right_eq : splitChild? row21995Orientation.signs box21995_2_gram15_run32 0 0 0 5 (172527075138806) true = box21995_2_gram15_right := by decide +kernel

private def box21995_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram15_left.bind (run row21995Orientation.signs 28 0x74b1b781b4717451b741b4a0b490946074baa0877185a094715380537053a0b2b73275327451b351b251b0514051b4909460325021505310))).map Grid.toRows)
private def box21995_2_gram16_run0 : Option (Grid 12) := box21995_2_gram16_run0Rows.map Grid.ofRows
private theorem box21995_2_gram16_run0_eq : (box21995_2_gram15_left.bind (run row21995Orientation.signs 28 0x74b1b781b4717451b741b4a0b490946074baa0877185a094715380537053a0b2b73275327451b351b251b0514051b4909460325021505310)) = box21995_2_gram16_run0 := by decide +kernel

private theorem box21995_2_gram16_run : box21995_2_gram15_left.bind (run row21995Orientation.signs 28 0x74b1b781b4717451b741b4a0b490946074baa0877185a094715380537053a0b2b73275327451b351b251b0514051b4909460325021505310) = box21995_2_gram16_run0 :=
  box21995_2_gram16_run0_eq

def box21995_2_gram16 : Tree 12 := .close 28 0x74b1b781b4717451b741b4a0b490946074baa0877185a094715380537053a0b2b73275327451b351b251b0514051b4909460325021505310
private theorem box21995_2_gram16_checked : box21995_2_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram16_run (by decide +kernel)

private def box21995_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram15_right.bind (run row21995Orientation.signs 23 0xa87171baa8b7a194a1647132b781a6b091b061b094603210a0877385715380537053a0b27132b251b05121505310))).map Grid.toRows)
private def box21995_2_gram17_run0 : Option (Grid 12) := box21995_2_gram17_run0Rows.map Grid.ofRows
private theorem box21995_2_gram17_run0_eq : (box21995_2_gram15_right.bind (run row21995Orientation.signs 23 0xa87171baa8b7a194a1647132b781a6b091b061b094603210a0877385715380537053a0b27132b251b05121505310)) = box21995_2_gram17_run0 := by decide +kernel

private theorem box21995_2_gram17_run : box21995_2_gram15_right.bind (run row21995Orientation.signs 23 0xa87171baa8b7a194a1647132b781a6b091b061b094603210a0877385715380537053a0b27132b251b05121505310) = box21995_2_gram17_run0 :=
  box21995_2_gram17_run0_eq

def box21995_2_gram17 : Tree 12 := .close 23 0xa87171baa8b7a194a1647132b781a6b091b061b094603210a0877385715380537053a0b27132b251b05121505310
private theorem box21995_2_gram17_checked : box21995_2_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram17_run (by decide +kernel)

def box21995_2_gram15 : Tree 12 := .split 55 0x405154b15481b490946084ba4051b490946054b154814051b490946084ba54b14051b490946054b14051b490946054818451405184baa8b754b1b781b49094607153405173857185753254b184b67385753286b161b0b490b4607385b7627652753265b1b251b05161b021303210 0 5 (172527075138806) box21995_2_gram16 box21995_2_gram17
private theorem box21995_2_gram15_checked : box21995_2_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram15_run box21995_2_gram15_left_eq box21995_2_gram15_right_eq box21995_2_gram16_checked box21995_2_gram17_checked

def box21995_2_gram13 : Tree 12 := .split 17 0x738521532130321075322130321086b973852153b690b49021303210b05121505310 1 11 (74860611466206) box21995_2_gram14 box21995_2_gram15
private theorem box21995_2_gram13_checked : box21995_2_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram13_run box21995_2_gram13_left_eq box21995_2_gram13_right_eq box21995_2_gram14_checked box21995_2_gram15_checked

private def box21995_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram12_right.bind (run row21995Orientation.signs 4 0x3210215321505310))).map Grid.toRows)
private def box21995_2_gram18_run0 : Option (Grid 12) := box21995_2_gram18_run0Rows.map Grid.ofRows
private theorem box21995_2_gram18_run0_eq : (box21995_2_gram12_right.bind (run row21995Orientation.signs 4 0x3210215321505310)) = box21995_2_gram18_run0 := by decide +kernel

private theorem box21995_2_gram18_run : box21995_2_gram12_right.bind (run row21995Orientation.signs 4 0x3210215321505310) = box21995_2_gram18_run0 :=
  box21995_2_gram18_run0_eq

private def box21995_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram18_run0 0 0 1 11 (74860611466206) false).map Grid.toRows)
private def box21995_2_gram18_left : Option (Grid 12) := box21995_2_gram18_leftRows.map Grid.ofRows
private theorem box21995_2_gram18_left_eq : splitChild? row21995Orientation.signs box21995_2_gram18_run0 0 0 1 11 (74860611466206) false = box21995_2_gram18_left := by decide +kernel

private def box21995_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram18_run0 0 0 1 11 (74860611466206) true).map Grid.toRows)
private def box21995_2_gram18_right : Option (Grid 12) := box21995_2_gram18_rightRows.map Grid.ofRows
private theorem box21995_2_gram18_right_eq : splitChild? row21995Orientation.signs box21995_2_gram18_run0 0 0 1 11 (74860611466206) true = box21995_2_gram18_right := by decide +kernel

private def box21995_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram18_left.bind (run row21995Orientation.signs 9 0x738575327385753273857532b690b310b051))).map Grid.toRows)
private def box21995_2_gram19_run0 : Option (Grid 12) := box21995_2_gram19_run0Rows.map Grid.ofRows
private theorem box21995_2_gram19_run0_eq : (box21995_2_gram18_left.bind (run row21995Orientation.signs 9 0x738575327385753273857532b690b310b051)) = box21995_2_gram19_run0 := by decide +kernel

private theorem box21995_2_gram19_run : box21995_2_gram18_left.bind (run row21995Orientation.signs 9 0x738575327385753273857532b690b310b051) = box21995_2_gram19_run0 :=
  box21995_2_gram19_run0_eq

private def box21995_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram19_run0 0 0 0 5 (194106485619143) false).map Grid.toRows)
private def box21995_2_gram19_left : Option (Grid 12) := box21995_2_gram19_leftRows.map Grid.ofRows
private theorem box21995_2_gram19_left_eq : splitChild? row21995Orientation.signs box21995_2_gram19_run0 0 0 0 5 (194106485619143) false = box21995_2_gram19_left := by decide +kernel

private def box21995_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram19_run0 0 0 0 5 (194106485619143) true).map Grid.toRows)
private def box21995_2_gram19_right : Option (Grid 12) := box21995_2_gram19_rightRows.map Grid.ofRows
private theorem box21995_2_gram19_right_eq : splitChild? row21995Orientation.signs box21995_2_gram19_run0 0 0 0 5 (194106485619143) true = box21995_2_gram19_right := by decide +kernel

private def box21995_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram19_left.bind (run row21995Orientation.signs 32 0xa194a164a6b19460a1b8a8b7a1b4a132b7814051a3b8a8b7a28771537132b7815481845184baa8b784b673857532713254b1b781b4607385825371537532713286b191b061b0b690b310321086b97385a3b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_2_gram20_run0 : Option (Grid 12) := box21995_2_gram20_run0Rows.map Grid.ofRows
private theorem box21995_2_gram20_run0_eq : (box21995_2_gram19_left.bind (run row21995Orientation.signs 32 0xa194a164a6b19460a1b8a8b7a1b4a132b7814051a3b8a8b7a28771537132b7815481845184baa8b784b673857532713254b1b781b4607385825371537532713286b191b061b0b690b310321086b97385a3b27532b351b251b051325021505310)) = box21995_2_gram20_run0 := by decide +kernel

private def box21995_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram20_run0.bind (run row21995Orientation.signs 16 0xa194a164a6b19460a1b8a8b7a1b4a132b7814051a3b8a8b7a28771537132b781))).map Grid.toRows)
private def box21995_2_gram20_run32 : Option (Grid 12) := box21995_2_gram20_run32Rows.map Grid.ofRows
private theorem box21995_2_gram20_run32_eq : (box21995_2_gram20_run0.bind (run row21995Orientation.signs 16 0xa194a164a6b19460a1b8a8b7a1b4a132b7814051a3b8a8b7a28771537132b781)) = box21995_2_gram20_run32 := by decide +kernel

private theorem box21995_2_gram20_run : box21995_2_gram19_left.bind (run row21995Orientation.signs 48 0xa194a164a6b19460a1b8a8b7a1b4a132b7814051a3b8a8b7a28771537132b7815481845184baa8b784b673857532713254b1b781b4607385825371537532713286b191b061b0b690b310321086b97385a3b27532b351b251b051325021505310) = box21995_2_gram20_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa194a164a6b19460a1b8a8b7a1b4a132b7814051a3b8a8b7a28771537132b7815481845184baa8b784b673857532713254b1b781b4607385825371537532713286b191b061b0b690b310321086b97385a3b27532b351b251b051325021505310 box21995_2_gram20_run0_eq (box21995_2_gram20_run32_eq)

def box21995_2_gram20 : Tree 12 := .close 48 0xa194a164a6b19460a1b8a8b7a1b4a132b7814051a3b8a8b7a28771537132b7815481845184baa8b784b673857532713254b1b781b4607385825371537532713286b191b061b0b690b310321086b97385a3b27532b351b251b051325021505310
private theorem box21995_2_gram20_checked : box21995_2_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram20_run (by decide +kernel)

private def box21995_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram19_right.bind (run row21995Orientation.signs 32 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a8b771532153a3b2a1327132a2b1b781b2513210a3b87385a1b471532153a8b2a3b27532b251b460b720321073858253215375327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_2_gram21_run0 : Option (Grid 12) := box21995_2_gram21_run0Rows.map Grid.ofRows
private theorem box21995_2_gram21_run0_eq : (box21995_2_gram19_right.bind (run row21995Orientation.signs 32 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a8b771532153a3b2a1327132a2b1b781b2513210a3b87385a1b471532153a8b2a3b27532b251b460b720321073858253215375327132b351b251b051325021505310)) = box21995_2_gram21_run0 := by decide +kernel

private def box21995_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram21_run0.bind (run row21995Orientation.signs 10 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a8b7))).map Grid.toRows)
private def box21995_2_gram21_run32 : Option (Grid 12) := box21995_2_gram21_run32Rows.map Grid.ofRows
private theorem box21995_2_gram21_run32_eq : (box21995_2_gram21_run0.bind (run row21995Orientation.signs 10 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a8b7)) = box21995_2_gram21_run32 := by decide +kernel

private theorem box21995_2_gram21_run : box21995_2_gram19_right.bind (run row21995Orientation.signs 42 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a8b771532153a3b2a1327132a2b1b781b2513210a3b87385a1b471532153a8b2a3b27532b251b460b720321073858253215375327132b351b251b051325021505310) = box21995_2_gram21_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a8b771532153a3b2a1327132a2b1b781b2513210a3b87385a1b471532153a8b2a3b27532b251b460b720321073858253215375327132b351b251b051325021505310 box21995_2_gram21_run0_eq (box21995_2_gram21_run32_eq)

def box21995_2_gram21 : Tree 12 := .close 42 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a8b771532153a3b2a1327132a2b1b781b2513210a3b87385a1b471532153a8b2a3b27532b251b460b720321073858253215375327132b351b251b051325021505310
private theorem box21995_2_gram21_checked : box21995_2_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram21_run (by decide +kernel)

def box21995_2_gram19 : Tree 12 := .split 9 0x738575327385753273857532b690b310b051 0 5 (194106485619143) box21995_2_gram20 box21995_2_gram21
private theorem box21995_2_gram19_checked : box21995_2_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram19_run box21995_2_gram19_left_eq box21995_2_gram19_right_eq box21995_2_gram20_checked box21995_2_gram21_checked

private def box21995_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram18_right.bind (run row21995Orientation.signs 8 0x738575327385753273857532b690b051))).map Grid.toRows)
private def box21995_2_gram22_run0 : Option (Grid 12) := box21995_2_gram22_run0Rows.map Grid.ofRows
private theorem box21995_2_gram22_run0_eq : (box21995_2_gram18_right.bind (run row21995Orientation.signs 8 0x738575327385753273857532b690b051)) = box21995_2_gram22_run0 := by decide +kernel

private theorem box21995_2_gram22_run : box21995_2_gram18_right.bind (run row21995Orientation.signs 8 0x738575327385753273857532b690b051) = box21995_2_gram22_run0 :=
  box21995_2_gram22_run0_eq

private def box21995_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram22_run0 0 0 0 5 (194106485619143) false).map Grid.toRows)
private def box21995_2_gram22_left : Option (Grid 12) := box21995_2_gram22_leftRows.map Grid.ofRows
private theorem box21995_2_gram22_left_eq : splitChild? row21995Orientation.signs box21995_2_gram22_run0 0 0 0 5 (194106485619143) false = box21995_2_gram22_left := by decide +kernel

private def box21995_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram22_run0 0 0 0 5 (194106485619143) true).map Grid.toRows)
private def box21995_2_gram22_right : Option (Grid 12) := box21995_2_gram22_rightRows.map Grid.ofRows
private theorem box21995_2_gram22_right_eq : splitChild? row21995Orientation.signs box21995_2_gram22_run0 0 0 0 5 (194106485619143) true = box21995_2_gram22_right := by decide +kernel

private def box21995_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram22_left.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1b7815481405174baa8b784a7738571537532713274b154b1b7815481b46074baa8b784a7738571537532713274b1b78184517451405174baa8b784b6738571537532713254b17491b781b460738597837153976276527532713286b165b192b091b061b0b690321086b992b6738598b3b7627532b351b251b051325021505310))).map Grid.toRows)
private def box21995_2_gram23_run0 : Option (Grid 12) := box21995_2_gram23_run0Rows.map Grid.ofRows
private theorem box21995_2_gram23_run0_eq : (box21995_2_gram22_left.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1b7815481405174baa8b784a7738571537532713274b154b1b7815481b46074baa8b784a7738571537532713274b1b78184517451405174baa8b784b6738571537532713254b17491b781b460738597837153976276527532713286b165b192b091b061b0b690321086b992b6738598b3b7627532b351b251b051325021505310)) = box21995_2_gram23_run0 := by decide +kernel

private def box21995_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram23_run0.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1b7815481405174baa8b784a7738571537532713274b154b1b7815481b46074baa8b784a7738571537532713274b1b78184517451405174baa8b784b673857153))).map Grid.toRows)
private def box21995_2_gram23_run32 : Option (Grid 12) := box21995_2_gram23_run32Rows.map Grid.ofRows
private theorem box21995_2_gram23_run32_eq : (box21995_2_gram23_run0.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1b7815481405174baa8b784a7738571537532713274b154b1b7815481b46074baa8b784a7738571537532713274b1b78184517451405174baa8b784b673857153)) = box21995_2_gram23_run32 := by decide +kernel

private def box21995_2_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram23_run32.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1))).map Grid.toRows)
private def box21995_2_gram23_run64 : Option (Grid 12) := box21995_2_gram23_run64Rows.map Grid.ofRows
private theorem box21995_2_gram23_run64_eq : (box21995_2_gram23_run32.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1)) = box21995_2_gram23_run64 := by decide +kernel

private def box21995_2_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram23_run64.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b7))).map Grid.toRows)
private def box21995_2_gram23_run96 : Option (Grid 12) := box21995_2_gram23_run96Rows.map Grid.ofRows
private theorem box21995_2_gram23_run96_eq : (box21995_2_gram23_run64.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b7)) = box21995_2_gram23_run96 := by decide +kernel

private def box21995_2_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram23_run96.bind (run row21995Orientation.signs 6 0x41baa1b8a8b7a187a1b471b4))).map Grid.toRows)
private def box21995_2_gram23_run128 : Option (Grid 12) := box21995_2_gram23_run128Rows.map Grid.ofRows
private theorem box21995_2_gram23_run128_eq : (box21995_2_gram23_run96.bind (run row21995Orientation.signs 6 0x41baa1b8a8b7a187a1b471b4)) = box21995_2_gram23_run128 := by decide +kernel

private theorem box21995_2_gram23_run : box21995_2_gram22_left.bind (run row21995Orientation.signs 134 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1b7815481405174baa8b784a7738571537532713274b154b1b7815481b46074baa8b784a7738571537532713274b1b78184517451405174baa8b784b6738571537532713254b17491b781b460738597837153976276527532713286b165b192b091b061b0b690321086b992b6738598b3b7627532b351b251b051325021505310) = box21995_2_gram23_run128 :=
  run_from_eq row21995Orientation.signs 32 102 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1b7815481405174baa8b784a7738571537532713274b154b1b7815481b46074baa8b784a7738571537532713274b1b78184517451405174baa8b784b6738571537532713254b17491b781b460738597837153976276527532713286b165b192b091b061b0b690321086b992b6738598b3b7627532b351b251b051325021505310 box21995_2_gram23_run0_eq (run_from_eq row21995Orientation.signs 32 70 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1b7815481405174baa8b784a7738571537532713274b154b1b7815481b46074baa8b784a7738571537532713274b1b78184517451405174baa8b784b673857153 box21995_2_gram23_run32_eq (run_from_eq row21995Orientation.signs 32 38 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1 box21995_2_gram23_run64_eq (run_from_eq row21995Orientation.signs 32 6 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b7 box21995_2_gram23_run96_eq (box21995_2_gram23_run128_eq))))

def box21995_2_gram23 : Tree 12 := .close 134 0x41baa1b8a8b7a187a1b471b4b7a4a854745354b15481b4514351b46074ba84a74375a8547453a5b154b15481845143514051b46074ba84a7a1b4745354b1b781548143514051b46074baa8b784a773857532713254b1b78154817451405143b0b46074baa8b784a7738571537532713254b1b781548174514051b46074baa8b784a7738571537532713274b1b7815481405174baa8b784a7738571537532713274b154b1b7815481b46074baa8b784a7738571537532713274b1b78184517451405174baa8b784b6738571537532713254b17491b781b460738597837153976276527532713286b165b192b091b061b0b690321086b992b6738598b3b7627532b351b251b051325021505310
private theorem box21995_2_gram23_checked : box21995_2_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram23_run (by decide +kernel)

private def box21995_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram22_right.bind (run row21995Orientation.signs 26 0x71323210a3b873852153a8b275327385753232107385a1b421537532b46032107385825321537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_2_gram24_run0 : Option (Grid 12) := box21995_2_gram24_run0Rows.map Grid.ofRows
private theorem box21995_2_gram24_run0_eq : (box21995_2_gram22_right.bind (run row21995Orientation.signs 26 0x71323210a3b873852153a8b275327385753232107385a1b421537532b46032107385825321537532b351b251b051325021505310)) = box21995_2_gram24_run0 := by decide +kernel

private theorem box21995_2_gram24_run : box21995_2_gram22_right.bind (run row21995Orientation.signs 26 0x71323210a3b873852153a8b275327385753232107385a1b421537532b46032107385825321537532b351b251b051325021505310) = box21995_2_gram24_run0 :=
  box21995_2_gram24_run0_eq

private def box21995_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram24_run0 0 0 1 11 (80771319620438) false).map Grid.toRows)
private def box21995_2_gram24_left : Option (Grid 12) := box21995_2_gram24_leftRows.map Grid.ofRows
private theorem box21995_2_gram24_left_eq : splitChild? row21995Orientation.signs box21995_2_gram24_run0 0 0 1 11 (80771319620438) false = box21995_2_gram24_left := by decide +kernel

private def box21995_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram24_run0 0 0 1 11 (80771319620438) true).map Grid.toRows)
private def box21995_2_gram24_right : Option (Grid 12) := box21995_2_gram24_rightRows.map Grid.ofRows
private theorem box21995_2_gram24_right_eq : splitChild? row21995Orientation.signs box21995_2_gram24_run0 0 0 1 11 (80771319620438) true = box21995_2_gram24_right := by decide +kernel

private def box21995_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram24_left.bind (run row21995Orientation.signs 32 0xa18771a4a194a164a85474537532a1327132a5b154b1a3b1a2b1849154814351a6b091b0b490946074baa3b884a77385a164a0b3849390837453a8b27532a13254b1a2b1435143b061b0b690a690b46074baa3b87385a1b498b3a0b382538053a8b2a3b2a0b27532a13285b154b1a3b1a2b1b781b351b251b051))).map Grid.toRows)
private def box21995_2_gram25_run0 : Option (Grid 12) := box21995_2_gram25_run0Rows.map Grid.ofRows
private theorem box21995_2_gram25_run0_eq : (box21995_2_gram24_left.bind (run row21995Orientation.signs 32 0xa18771a4a194a164a85474537532a1327132a5b154b1a3b1a2b1849154814351a6b091b0b490946074baa3b884a77385a164a0b3849390837453a8b27532a13254b1a2b1435143b061b0b690a690b46074baa3b87385a1b498b3a0b382538053a8b2a3b2a0b27532a13285b154b1a3b1a2b1b781b351b251b051)) = box21995_2_gram25_run0 := by decide +kernel

private def box21995_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram25_run0.bind (run row21995Orientation.signs 29 0xa18771a4a194a164a85474537532a1327132a5b154b1a3b1a2b1849154814351a6b091b0b490946074baa3b884a77385a164a0b3849390837453))).map Grid.toRows)
private def box21995_2_gram25_run32 : Option (Grid 12) := box21995_2_gram25_run32Rows.map Grid.ofRows
private theorem box21995_2_gram25_run32_eq : (box21995_2_gram25_run0.bind (run row21995Orientation.signs 29 0xa18771a4a194a164a85474537532a1327132a5b154b1a3b1a2b1849154814351a6b091b0b490946074baa3b884a77385a164a0b3849390837453)) = box21995_2_gram25_run32 := by decide +kernel

private theorem box21995_2_gram25_run : box21995_2_gram24_left.bind (run row21995Orientation.signs 61 0xa18771a4a194a164a85474537532a1327132a5b154b1a3b1a2b1849154814351a6b091b0b490946074baa3b884a77385a164a0b3849390837453a8b27532a13254b1a2b1435143b061b0b690a690b46074baa3b87385a1b498b3a0b382538053a8b2a3b2a0b27532a13285b154b1a3b1a2b1b781b351b251b051) = box21995_2_gram25_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xa18771a4a194a164a85474537532a1327132a5b154b1a3b1a2b1849154814351a6b091b0b490946074baa3b884a77385a164a0b3849390837453a8b27532a13254b1a2b1435143b061b0b690a690b46074baa3b87385a1b498b3a0b382538053a8b2a3b2a0b27532a13285b154b1a3b1a2b1b781b351b251b051 box21995_2_gram25_run0_eq (box21995_2_gram25_run32_eq)

def box21995_2_gram25 : Tree 12 := .close 61 0xa18771a4a194a164a85474537532a1327132a5b154b1a3b1a2b1849154814351a6b091b0b490946074baa3b884a77385a164a0b3849390837453a8b27532a13254b1a2b1435143b061b0b690a690b46074baa3b87385a1b498b3a0b382538053a8b2a3b2a0b27532a13285b154b1a3b1a2b1b781b351b251b051
private theorem box21995_2_gram25_checked : box21995_2_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram25_run (by decide +kernel)

private def box21995_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram24_right.bind (run row21995Orientation.signs 30 0xa1b8a18771a4a194a1647453a132a3b1a2b1a891435191b0a690946074baa3b8a164908354b1b78143b061b0a69098b3a0b38053a0b2b351b251b051))).map Grid.toRows)
private def box21995_2_gram26_run0 : Option (Grid 12) := box21995_2_gram26_run0Rows.map Grid.ofRows
private theorem box21995_2_gram26_run0_eq : (box21995_2_gram24_right.bind (run row21995Orientation.signs 30 0xa1b8a18771a4a194a1647453a132a3b1a2b1a891435191b0a690946074baa3b8a164908354b1b78143b061b0a69098b3a0b38053a0b2b351b251b051)) = box21995_2_gram26_run0 := by decide +kernel

private theorem box21995_2_gram26_run : box21995_2_gram24_right.bind (run row21995Orientation.signs 30 0xa1b8a18771a4a194a1647453a132a3b1a2b1a891435191b0a690946074baa3b8a164908354b1b78143b061b0a69098b3a0b38053a0b2b351b251b051) = box21995_2_gram26_run0 :=
  box21995_2_gram26_run0_eq

def box21995_2_gram26 : Tree 12 := .close 30 0xa1b8a18771a4a194a1647453a132a3b1a2b1a891435191b0a690946074baa3b8a164908354b1b78143b061b0a69098b3a0b38053a0b2b351b251b051
private theorem box21995_2_gram26_checked : box21995_2_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram26_run (by decide +kernel)

def box21995_2_gram24 : Tree 12 := .split 26 0x71323210a3b873852153a8b275327385753232107385a1b421537532b46032107385825321537532b351b251b051325021505310 1 11 (80771319620438) box21995_2_gram25 box21995_2_gram26
private theorem box21995_2_gram24_checked : box21995_2_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram24_run box21995_2_gram24_left_eq box21995_2_gram24_right_eq box21995_2_gram25_checked box21995_2_gram26_checked

def box21995_2_gram22 : Tree 12 := .split 8 0x738575327385753273857532b690b051 0 5 (194106485619143) box21995_2_gram23 box21995_2_gram24
private theorem box21995_2_gram22_checked : box21995_2_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram22_run box21995_2_gram22_left_eq box21995_2_gram22_right_eq box21995_2_gram23_checked box21995_2_gram24_checked

def box21995_2_gram18 : Tree 12 := .split 4 0x3210215321505310 1 11 (74860611466206) box21995_2_gram19 box21995_2_gram22
private theorem box21995_2_gram18_checked : box21995_2_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram18_run box21995_2_gram18_left_eq box21995_2_gram18_right_eq box21995_2_gram19_checked box21995_2_gram22_checked

def box21995_2_gram12 : Tree 12 := .split 0 0x0 0 5 (183316780378975) box21995_2_gram13 box21995_2_gram18
theorem box21995_2_gram12_checked : box21995_2_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram12_run box21995_2_gram12_left_eq box21995_2_gram12_right_eq box21995_2_gram13_checked box21995_2_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
