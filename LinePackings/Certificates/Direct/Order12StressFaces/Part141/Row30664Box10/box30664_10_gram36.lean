module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box10.Bounds

/-! # Gram checks for row 30664 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30664_10_gram36_run : box30664_10_gram0_right.bind (run row30664Orientation.signs 0 0x0) = box30664_10_gram0_right :=
  run_from_zero row30664Orientation.signs 0 box30664_10_gram0_right

private def box30664_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram0_right 0 0 9 11 (-135275485099232) false).map Grid.toRows)
private def box30664_10_gram36_left : Option (Grid 12) := box30664_10_gram36_leftRows.map Grid.ofRows
private theorem box30664_10_gram36_left_eq : splitChild? row30664Orientation.signs box30664_10_gram0_right 0 0 9 11 (-135275485099232) false = box30664_10_gram36_left := by decide +kernel

private def box30664_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram0_right 0 0 9 11 (-135275485099232) true).map Grid.toRows)
private def box30664_10_gram36_right : Option (Grid 12) := box30664_10_gram36_rightRows.map Grid.ofRows
private theorem box30664_10_gram36_right_eq : splitChild? row30664Orientation.signs box30664_10_gram0_right 0 0 9 11 (-135275485099232) true = box30664_10_gram36_right := by decide +kernel

private def box30664_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram36_left.bind (run row30664Orientation.signs 1 0xb596))).map Grid.toRows)
private def box30664_10_gram37_run0 : Option (Grid 12) := box30664_10_gram37_run0Rows.map Grid.ofRows
private theorem box30664_10_gram37_run0_eq : (box30664_10_gram36_left.bind (run row30664Orientation.signs 1 0xb596)) = box30664_10_gram37_run0 := by decide +kernel

private theorem box30664_10_gram37_run : box30664_10_gram36_left.bind (run row30664Orientation.signs 1 0xb596) = box30664_10_gram37_run0 :=
  box30664_10_gram37_run0_eq

private def box30664_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram37_run0 0 0 6 7 (163640562402261) false).map Grid.toRows)
private def box30664_10_gram37_left : Option (Grid 12) := box30664_10_gram37_leftRows.map Grid.ofRows
private theorem box30664_10_gram37_left_eq : splitChild? row30664Orientation.signs box30664_10_gram37_run0 0 0 6 7 (163640562402261) false = box30664_10_gram37_left := by decide +kernel

private def box30664_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram37_run0 0 0 6 7 (163640562402261) true).map Grid.toRows)
private def box30664_10_gram37_right : Option (Grid 12) := box30664_10_gram37_rightRows.map Grid.ofRows
private theorem box30664_10_gram37_right_eq : splitChild? row30664Orientation.signs box30664_10_gram37_run0 0 0 6 7 (163640562402261) true = box30664_10_gram37_right := by decide +kernel

private def box30664_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram37_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_10_gram38_run0 : Option (Grid 12) := box30664_10_gram38_run0Rows.map Grid.ofRows
private theorem box30664_10_gram38_run0_eq : (box30664_10_gram37_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_10_gram38_run0 := by decide +kernel

private theorem box30664_10_gram38_run : box30664_10_gram37_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_10_gram38_run0 :=
  box30664_10_gram38_run0_eq

private def box30664_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram38_run0 0 0 9 11 (-172117735467403) false).map Grid.toRows)
private def box30664_10_gram38_left : Option (Grid 12) := box30664_10_gram38_leftRows.map Grid.ofRows
private theorem box30664_10_gram38_left_eq : splitChild? row30664Orientation.signs box30664_10_gram38_run0 0 0 9 11 (-172117735467403) false = box30664_10_gram38_left := by decide +kernel

private def box30664_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram38_run0 0 0 9 11 (-172117735467403) true).map Grid.toRows)
private def box30664_10_gram38_right : Option (Grid 12) := box30664_10_gram38_rightRows.map Grid.ofRows
private theorem box30664_10_gram38_right_eq : splitChild? row30664Orientation.signs box30664_10_gram38_run0 0 0 9 11 (-172117735467403) true = box30664_10_gram38_right := by decide +kernel

private def box30664_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram38_left.bind (run row30664Orientation.signs 9 0x64b7b473b07273b67092a6b9b3a997b6b596))).map Grid.toRows)
private def box30664_10_gram39_run0 : Option (Grid 12) := box30664_10_gram39_run0Rows.map Grid.ofRows
private theorem box30664_10_gram39_run0_eq : (box30664_10_gram38_left.bind (run row30664Orientation.signs 9 0x64b7b473b07273b67092a6b9b3a997b6b596)) = box30664_10_gram39_run0 := by decide +kernel

private theorem box30664_10_gram39_run : box30664_10_gram38_left.bind (run row30664Orientation.signs 9 0x64b7b473b07273b67092a6b9b3a997b6b596) = box30664_10_gram39_run0 :=
  box30664_10_gram39_run0_eq

private def box30664_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram39_run0 0 0 6 7 (140980850685605) false).map Grid.toRows)
private def box30664_10_gram39_left : Option (Grid 12) := box30664_10_gram39_leftRows.map Grid.ofRows
private theorem box30664_10_gram39_left_eq : splitChild? row30664Orientation.signs box30664_10_gram39_run0 0 0 6 7 (140980850685605) false = box30664_10_gram39_left := by decide +kernel

private def box30664_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram39_run0 0 0 6 7 (140980850685605) true).map Grid.toRows)
private def box30664_10_gram39_right : Option (Grid 12) := box30664_10_gram39_rightRows.map Grid.ofRows
private theorem box30664_10_gram39_right_eq : splitChild? row30664Orientation.signs box30664_10_gram39_run0 0 0 6 7 (140980850685605) true = box30664_10_gram39_right := by decide +kernel

private def box30664_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram39_left.bind (run row30664Orientation.signs 8 0x409264b742b7b492a7b692b6b2765276))).map Grid.toRows)
private def box30664_10_gram40_run0 : Option (Grid 12) := box30664_10_gram40_run0Rows.map Grid.ofRows
private theorem box30664_10_gram40_run0_eq : (box30664_10_gram39_left.bind (run row30664Orientation.signs 8 0x409264b742b7b492a7b692b6b2765276)) = box30664_10_gram40_run0 := by decide +kernel

private theorem box30664_10_gram40_run : box30664_10_gram39_left.bind (run row30664Orientation.signs 8 0x409264b742b7b492a7b692b6b2765276) = box30664_10_gram40_run0 :=
  box30664_10_gram40_run0_eq

private def box30664_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram40_run0 0 0 9 11 (-190538860651488) false).map Grid.toRows)
private def box30664_10_gram40_left : Option (Grid 12) := box30664_10_gram40_leftRows.map Grid.ofRows
private theorem box30664_10_gram40_left_eq : splitChild? row30664Orientation.signs box30664_10_gram40_run0 0 0 9 11 (-190538860651488) false = box30664_10_gram40_left := by decide +kernel

private def box30664_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram40_run0 0 0 9 11 (-190538860651488) true).map Grid.toRows)
private def box30664_10_gram40_right : Option (Grid 12) := box30664_10_gram40_rightRows.map Grid.ofRows
private theorem box30664_10_gram40_right_eq : splitChild? row30664Orientation.signs box30664_10_gram40_run0 0 0 9 11 (-190538860651488) true = box30664_10_gram40_right := by decide +kernel

private def box30664_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram40_left.bind (run row30664Orientation.signs 23 0x504173b6a0b521944092b052504163a942b7b4a7a7b5a6b57194a76454baa6b9b3a9649797b675b652b6b596b093))).map Grid.toRows)
private def box30664_10_gram41_run0 : Option (Grid 12) := box30664_10_gram41_run0Rows.map Grid.ofRows
private theorem box30664_10_gram41_run0_eq : (box30664_10_gram40_left.bind (run row30664Orientation.signs 23 0x504173b6a0b521944092b052504163a942b7b4a7a7b5a6b57194a76454baa6b9b3a9649797b675b652b6b596b093)) = box30664_10_gram41_run0 := by decide +kernel

private theorem box30664_10_gram41_run : box30664_10_gram40_left.bind (run row30664Orientation.signs 23 0x504173b6a0b521944092b052504163a942b7b4a7a7b5a6b57194a76454baa6b9b3a9649797b675b652b6b596b093) = box30664_10_gram41_run0 :=
  box30664_10_gram41_run0_eq

private def box30664_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram41_run0 0 0 6 7 (129650994827277) false).map Grid.toRows)
private def box30664_10_gram41_left : Option (Grid 12) := box30664_10_gram41_leftRows.map Grid.ofRows
private theorem box30664_10_gram41_left_eq : splitChild? row30664Orientation.signs box30664_10_gram41_run0 0 0 6 7 (129650994827277) false = box30664_10_gram41_left := by decide +kernel

private def box30664_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram41_run0 0 0 6 7 (129650994827277) true).map Grid.toRows)
private def box30664_10_gram41_right : Option (Grid 12) := box30664_10_gram41_rightRows.map Grid.ofRows
private theorem box30664_10_gram41_right_eq : splitChild? row30664Orientation.signs box30664_10_gram41_run0 0 0 6 7 (129650994827277) true = box30664_10_gram41_right := by decide +kernel

private def box30664_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram41_left.bind (run row30664Orientation.signs 32 0x1042425140512190916521946143549250924092945261529052524150415421219043ba42b7916561435492b452615254212190312064b742b792b652b632b64376b276))).map Grid.toRows)
private def box30664_10_gram42_run0 : Option (Grid 12) := box30664_10_gram42_run0Rows.map Grid.ofRows
private theorem box30664_10_gram42_run0_eq : (box30664_10_gram41_left.bind (run row30664Orientation.signs 32 0x1042425140512190916521946143549250924092945261529052524150415421219043ba42b7916561435492b452615254212190312064b742b792b652b632b64376b276)) = box30664_10_gram42_run0 := by decide +kernel

private def box30664_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram42_run0.bind (run row30664Orientation.signs 2 0x10424251))).map Grid.toRows)
private def box30664_10_gram42_run32 : Option (Grid 12) := box30664_10_gram42_run32Rows.map Grid.ofRows
private theorem box30664_10_gram42_run32_eq : (box30664_10_gram42_run0.bind (run row30664Orientation.signs 2 0x10424251)) = box30664_10_gram42_run32 := by decide +kernel

private theorem box30664_10_gram42_run : box30664_10_gram41_left.bind (run row30664Orientation.signs 34 0x1042425140512190916521946143549250924092945261529052524150415421219043ba42b7916561435492b452615254212190312064b742b792b652b632b64376b276) = box30664_10_gram42_run32 :=
  run_from_eq row30664Orientation.signs 32 2 0x1042425140512190916521946143549250924092945261529052524150415421219043ba42b7916561435492b452615254212190312064b742b792b652b632b64376b276 box30664_10_gram42_run0_eq (box30664_10_gram42_run32_eq)

def box30664_10_gram42 : Tree 12 := .close 34 0x1042425140512190916521946143549250924092945261529052524150415421219043ba42b7916561435492b452615254212190312064b742b792b652b632b64376b276
private theorem box30664_10_gram42_checked : box30664_10_gram42.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram42_run (by decide +kernel)

private def box30664_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram41_right.bind (run row30664Orientation.signs 32 0x90525042405152415421219054ba42b7b4a7a7b521b59165b174a76490b36143a592719250926152b05252902190a2303120a2b964b7649797b675b6a2b692b652b632b64376b276))).map Grid.toRows)
private def box30664_10_gram43_run0 : Option (Grid 12) := box30664_10_gram43_run0Rows.map Grid.ofRows
private theorem box30664_10_gram43_run0_eq : (box30664_10_gram41_right.bind (run row30664Orientation.signs 32 0x90525042405152415421219054ba42b7b4a7a7b521b59165b174a76490b36143a592719250926152b05252902190a2303120a2b964b7649797b675b6a2b692b652b632b64376b276)) = box30664_10_gram43_run0 := by decide +kernel

private def box30664_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram43_run0.bind (run row30664Orientation.signs 4 0x9052504240515241))).map Grid.toRows)
private def box30664_10_gram43_run32 : Option (Grid 12) := box30664_10_gram43_run32Rows.map Grid.ofRows
private theorem box30664_10_gram43_run32_eq : (box30664_10_gram43_run0.bind (run row30664Orientation.signs 4 0x9052504240515241)) = box30664_10_gram43_run32 := by decide +kernel

private theorem box30664_10_gram43_run : box30664_10_gram41_right.bind (run row30664Orientation.signs 36 0x90525042405152415421219054ba42b7b4a7a7b521b59165b174a76490b36143a592719250926152b05252902190a2303120a2b964b7649797b675b6a2b692b652b632b64376b276) = box30664_10_gram43_run32 :=
  run_from_eq row30664Orientation.signs 32 4 0x90525042405152415421219054ba42b7b4a7a7b521b59165b174a76490b36143a592719250926152b05252902190a2303120a2b964b7649797b675b6a2b692b652b632b64376b276 box30664_10_gram43_run0_eq (box30664_10_gram43_run32_eq)

def box30664_10_gram43 : Tree 12 := .close 36 0x90525042405152415421219054ba42b7b4a7a7b521b59165b174a76490b36143a592719250926152b05252902190a2303120a2b964b7649797b675b6a2b692b652b632b64376b276
private theorem box30664_10_gram43_checked : box30664_10_gram43.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram43_run (by decide +kernel)

def box30664_10_gram41 : Tree 12 := .split 23 0x504173b6a0b521944092b052504163a942b7b4a7a7b5a6b57194a76454baa6b9b3a9649797b675b652b6b596b093 6 7 (129650994827277) box30664_10_gram42 box30664_10_gram43
private theorem box30664_10_gram41_checked : box30664_10_gram41.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram41_run box30664_10_gram41_left_eq box30664_10_gram41_right_eq box30664_10_gram42_checked box30664_10_gram43_checked

private def box30664_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram40_right.bind (run row30664Orientation.signs 25 0x5290521092b6b265219450929452915250415421529021909120219450924092504194ba54baa5b942b792b652b6b596b492))).map Grid.toRows)
private def box30664_10_gram44_run0 : Option (Grid 12) := box30664_10_gram44_run0Rows.map Grid.ofRows
private theorem box30664_10_gram44_run0_eq : (box30664_10_gram40_right.bind (run row30664Orientation.signs 25 0x5290521092b6b265219450929452915250415421529021909120219450924092504194ba54baa5b942b792b652b6b596b492)) = box30664_10_gram44_run0 := by decide +kernel

private theorem box30664_10_gram44_run : box30664_10_gram40_right.bind (run row30664Orientation.signs 25 0x5290521092b6b265219450929452915250415421529021909120219450924092504194ba54baa5b942b792b652b6b596b492) = box30664_10_gram44_run0 :=
  box30664_10_gram44_run0_eq

def box30664_10_gram44 : Tree 12 := .close 25 0x5290521092b6b265219450929452915250415421529021909120219450924092504194ba54baa5b942b792b652b6b596b492
private theorem box30664_10_gram44_checked : box30664_10_gram44.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram44_run (by decide +kernel)

def box30664_10_gram40 : Tree 12 := .split 8 0x409264b742b7b492a7b692b6b2765276 9 11 (-190538860651488) box30664_10_gram41 box30664_10_gram44
private theorem box30664_10_gram40_checked : box30664_10_gram40.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram40_run box30664_10_gram40_left_eq box30664_10_gram40_right_eq box30664_10_gram41_checked box30664_10_gram44_checked

private def box30664_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram39_right.bind (run row30664Orientation.signs 32 0x504154966473b14340923120b175329471942194736494baa2b742b7b4a74376a7b5a7647092b0525041219054ba64b7a7b697b675b673b692b652b6b496b2766473))).map Grid.toRows)
private def box30664_10_gram45_run0 : Option (Grid 12) := box30664_10_gram45_run0Rows.map Grid.ofRows
private theorem box30664_10_gram45_run0_eq : (box30664_10_gram39_right.bind (run row30664Orientation.signs 32 0x504154966473b14340923120b175329471942194736494baa2b742b7b4a74376a7b5a7647092b0525041219054ba64b7a7b697b675b673b692b652b6b496b2766473)) = box30664_10_gram45_run0 := by decide +kernel

private def box30664_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram45_run0.bind (run row30664Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30664_10_gram45_run32 : Option (Grid 12) := box30664_10_gram45_run32Rows.map Grid.ofRows
private theorem box30664_10_gram45_run32_eq : (box30664_10_gram45_run0.bind (run row30664Orientation.signs 1 0x5041)) = box30664_10_gram45_run32 := by decide +kernel

private theorem box30664_10_gram45_run : box30664_10_gram39_right.bind (run row30664Orientation.signs 33 0x504154966473b14340923120b175329471942194736494baa2b742b7b4a74376a7b5a7647092b0525041219054ba64b7a7b697b675b673b692b652b6b496b2766473) = box30664_10_gram45_run32 :=
  run_from_eq row30664Orientation.signs 32 1 0x504154966473b14340923120b175329471942194736494baa2b742b7b4a74376a7b5a7647092b0525041219054ba64b7a7b697b675b673b692b652b6b496b2766473 box30664_10_gram45_run0_eq (box30664_10_gram45_run32_eq)

private def box30664_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram45_run32 0 0 9 11 (-190538860651488) false).map Grid.toRows)
private def box30664_10_gram45_left : Option (Grid 12) := box30664_10_gram45_leftRows.map Grid.ofRows
private theorem box30664_10_gram45_left_eq : splitChild? row30664Orientation.signs box30664_10_gram45_run32 0 0 9 11 (-190538860651488) false = box30664_10_gram45_left := by decide +kernel

private def box30664_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram45_run32 0 0 9 11 (-190538860651488) true).map Grid.toRows)
private def box30664_10_gram45_right : Option (Grid 12) := box30664_10_gram45_rightRows.map Grid.ofRows
private theorem box30664_10_gram45_right_eq : splitChild? row30664Orientation.signs box30664_10_gram45_run32 0 0 9 11 (-190538860651488) true = box30664_10_gram45_right := by decide +kernel

private def box30664_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram45_left.bind (run row30664Orientation.signs 32 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b05252b150412190b23043bab4a773b692b632b6549661b521b5b07591656394a764326464b390a36473b1436143504131b0b23094ba43ba63a9b4a773b6a7b5a6b561b5b175b075639432947194a7643264a6b3a0b3b0a3b143719270924092b05231b0219094ba43baa6b9b3a9a097509797b675b692b652b6b596b093b192b092))).map Grid.toRows)
private def box30664_10_gram46_run0 : Option (Grid 12) := box30664_10_gram46_run0Rows.map Grid.ofRows
private theorem box30664_10_gram46_run0_eq : (box30664_10_gram45_left.bind (run row30664Orientation.signs 32 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b05252b150412190b23043bab4a773b692b632b6549661b521b5b07591656394a764326464b390a36473b1436143504131b0b23094ba43ba63a9b4a773b6a7b5a6b561b5b175b075639432947194a7643264a6b3a0b3b0a3b143719270924092b05231b0219094ba43baa6b9b3a9a097509797b675b692b652b6b596b093b192b092)) = box30664_10_gram46_run0 := by decide +kernel

private def box30664_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram46_run0.bind (run row30664Orientation.signs 32 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b05252b150412190b23043bab4a773b692b632b6549661b521b5b07591656394a764326464b390a36473b1436143504131b0b23094ba43ba63a9b4a773b6a7b5a6b5))).map Grid.toRows)
private def box30664_10_gram46_run32 : Option (Grid 12) := box30664_10_gram46_run32Rows.map Grid.ofRows
private theorem box30664_10_gram46_run32_eq : (box30664_10_gram46_run0.bind (run row30664Orientation.signs 32 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b05252b150412190b23043bab4a773b692b632b6549661b521b5b07591656394a764326464b390a36473b1436143504131b0b23094ba43ba63a9b4a773b6a7b5a6b5)) = box30664_10_gram46_run32 := by decide +kernel

private def box30664_10_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram46_run32.bind (run row30664Orientation.signs 16 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b052))).map Grid.toRows)
private def box30664_10_gram46_run64 : Option (Grid 12) := box30664_10_gram46_run64Rows.map Grid.ofRows
private theorem box30664_10_gram46_run64_eq : (box30664_10_gram46_run32.bind (run row30664Orientation.signs 16 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b052)) = box30664_10_gram46_run64 := by decide +kernel

private theorem box30664_10_gram46_run : box30664_10_gram45_left.bind (run row30664Orientation.signs 80 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b05252b150412190b23043bab4a773b692b632b6549661b521b5b07591656394a764326464b390a36473b1436143504131b0b23094ba43ba63a9b4a773b6a7b5a6b561b5b175b075639432947194a7643264a6b3a0b3b0a3b143719270924092b05231b0219094ba43baa6b9b3a9a097509797b675b692b652b6b596b093b192b092) = box30664_10_gram46_run64 :=
  run_from_eq row30664Orientation.signs 32 48 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b05252b150412190b23043bab4a773b692b632b6549661b521b5b07591656394a764326464b390a36473b1436143504131b0b23094ba43ba63a9b4a773b6a7b5a6b561b5b175b075639432947194a7643264a6b3a0b3b0a3b143719270924092b05231b0219094ba43baa6b9b3a9a097509797b675b692b652b6b596b093b192b092 box30664_10_gram46_run0_eq (run_from_eq row30664Orientation.signs 32 16 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b05252b150412190b23043bab4a773b692b632b6549661b521b5b07591656394a764326464b390a36473b1436143504131b0b23094ba43ba63a9b4a773b6a7b5a6b5 box30664_10_gram46_run32_eq (box30664_10_gram46_run64_eq))

def box30664_10_gram46 : Tree 12 := .close 80 0x76424251219042b7b4a792b6549621b59165a764a6b364b390b364736152b05252b150412190b23043bab4a773b692b632b6549661b521b5b07591656394a764326464b390a36473b1436143504131b0b23094ba43ba63a9b4a773b6a7b5a6b561b5b175b075639432947194a7643264a6b3a0b3b0a3b143719270924092b05231b0219094ba43baa6b9b3a9a097509797b675b692b652b6b596b093b192b092
private theorem box30664_10_gram46_checked : box30664_10_gram46.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram46_run (by decide +kernel)

private def box30664_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram45_right.bind (run row30664Orientation.signs 24 0x432032a9a2b742b7b4a7b2a792b6a7b5b294a2943294a76494a2b492405194baa6b9a2b954b7509797b675b692b6b596))).map Grid.toRows)
private def box30664_10_gram47_run0 : Option (Grid 12) := box30664_10_gram47_run0Rows.map Grid.ofRows
private theorem box30664_10_gram47_run0_eq : (box30664_10_gram45_right.bind (run row30664Orientation.signs 24 0x432032a9a2b742b7b4a7b2a792b6a7b5b294a2943294a76494a2b492405194baa6b9a2b954b7509797b675b692b6b596)) = box30664_10_gram47_run0 := by decide +kernel

private theorem box30664_10_gram47_run : box30664_10_gram45_right.bind (run row30664Orientation.signs 24 0x432032a9a2b742b7b4a7b2a792b6a7b5b294a2943294a76494a2b492405194baa6b9a2b954b7509797b675b692b6b596) = box30664_10_gram47_run0 :=
  box30664_10_gram47_run0_eq

def box30664_10_gram47 : Tree 12 := .close 24 0x432032a9a2b742b7b4a7b2a792b6a7b5b294a2943294a76494a2b492405194baa6b9a2b954b7509797b675b692b6b596
private theorem box30664_10_gram47_checked : box30664_10_gram47.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram47_run (by decide +kernel)

def box30664_10_gram45 : Tree 12 := .split 33 0x504154966473b14340923120b175329471942194736494baa2b742b7b4a74376a7b5a7647092b0525041219054ba64b7a7b697b675b673b692b652b6b496b2766473 9 11 (-190538860651488) box30664_10_gram46 box30664_10_gram47
private theorem box30664_10_gram45_checked : box30664_10_gram45.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram45_run box30664_10_gram45_left_eq box30664_10_gram45_right_eq box30664_10_gram46_checked box30664_10_gram47_checked

def box30664_10_gram39 : Tree 12 := .split 9 0x64b7b473b07273b67092a6b9b3a997b6b596 6 7 (140980850685605) box30664_10_gram40 box30664_10_gram45
private theorem box30664_10_gram39_checked : box30664_10_gram39.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram39_run box30664_10_gram39_left_eq box30664_10_gram39_right_eq box30664_10_gram40_checked box30664_10_gram45_checked

private def box30664_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram38_right.bind (run row30664Orientation.signs 32 0x51b66195b185618581b3b153b143914353b1439191203120b4a7439773b692b632b6a7b581b5b1a4b2942194a17463a953b875a842b7b4a792b6a8b5a7b5a6b5a794b294a1947194a792b49294baa2b9b3a942b797b675b6a2b692b6b596b294b492))).map Grid.toRows)
private def box30664_10_gram48_run0 : Option (Grid 12) := box30664_10_gram48_run0Rows.map Grid.ofRows
private theorem box30664_10_gram48_run0_eq : (box30664_10_gram38_right.bind (run row30664Orientation.signs 32 0x51b66195b185618581b3b153b143914353b1439191203120b4a7439773b692b632b6a7b581b5b1a4b2942194a17463a953b875a842b7b4a792b6a8b5a7b5a6b5a794b294a1947194a792b49294baa2b9b3a942b797b675b6a2b692b6b596b294b492)) = box30664_10_gram48_run0 := by decide +kernel

private def box30664_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram48_run0.bind (run row30664Orientation.signs 17 0x51b66195b185618581b3b153b143914353b1439191203120b4a7439773b692b632b6))).map Grid.toRows)
private def box30664_10_gram48_run32 : Option (Grid 12) := box30664_10_gram48_run32Rows.map Grid.ofRows
private theorem box30664_10_gram48_run32_eq : (box30664_10_gram48_run0.bind (run row30664Orientation.signs 17 0x51b66195b185618581b3b153b143914353b1439191203120b4a7439773b692b632b6)) = box30664_10_gram48_run32 := by decide +kernel

private theorem box30664_10_gram48_run : box30664_10_gram38_right.bind (run row30664Orientation.signs 49 0x51b66195b185618581b3b153b143914353b1439191203120b4a7439773b692b632b6a7b581b5b1a4b2942194a17463a953b875a842b7b4a792b6a8b5a7b5a6b5a794b294a1947194a792b49294baa2b9b3a942b797b675b6a2b692b6b596b294b492) = box30664_10_gram48_run32 :=
  run_from_eq row30664Orientation.signs 32 17 0x51b66195b185618581b3b153b143914353b1439191203120b4a7439773b692b632b6a7b581b5b1a4b2942194a17463a953b875a842b7b4a792b6a8b5a7b5a6b5a794b294a1947194a792b49294baa2b9b3a942b797b675b6a2b692b6b596b294b492 box30664_10_gram48_run0_eq (box30664_10_gram48_run32_eq)

def box30664_10_gram48 : Tree 12 := .close 49 0x51b66195b185618581b3b153b143914353b1439191203120b4a7439773b692b632b6a7b581b5b1a4b2942194a17463a953b875a842b7b4a792b6a8b5a7b5a6b5a794b294a1947194a792b49294baa2b9b3a942b797b675b6a2b692b6b596b294b492
private theorem box30664_10_gram48_checked : box30664_10_gram48.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram48_run (by decide +kernel)

def box30664_10_gram38 : Tree 12 := .split 1 0xb276 9 11 (-172117735467403) box30664_10_gram39 box30664_10_gram48
private theorem box30664_10_gram38_checked : box30664_10_gram38.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram38_run box30664_10_gram38_left_eq box30664_10_gram38_right_eq box30664_10_gram39_checked box30664_10_gram48_checked

private def box30664_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram37_right.bind (run row30664Orientation.signs 32 0x63b46394b36464b3b46394a263a9a2b76487438773868476b276a7b57695a6946394a6748674a7649764736464b38463b24394a263a9b4a74297648775b6b59643868476a2b5a6943294b974a674a7649264846364b7a2b76487b2765276769597a4846364b7b4a7a7b58675976575b6))).map Grid.toRows)
private def box30664_10_gram49_run0 : Option (Grid 12) := box30664_10_gram49_run0Rows.map Grid.ofRows
private theorem box30664_10_gram49_run0_eq : (box30664_10_gram37_right.bind (run row30664Orientation.signs 32 0x63b46394b36464b3b46394a263a9a2b76487438773868476b276a7b57695a6946394a6748674a7649764736464b38463b24394a263a9b4a74297648775b6b59643868476a2b5a6943294b974a674a7649264846364b7a2b76487b2765276769597a4846364b7b4a7a7b58675976575b6)) = box30664_10_gram49_run0 := by decide +kernel

private def box30664_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram49_run0.bind (run row30664Orientation.signs 24 0x63b46394b36464b3b46394a263a9a2b76487438773868476b276a7b57695a6946394a6748674a7649764736464b38463))).map Grid.toRows)
private def box30664_10_gram49_run32 : Option (Grid 12) := box30664_10_gram49_run32Rows.map Grid.ofRows
private theorem box30664_10_gram49_run32_eq : (box30664_10_gram49_run0.bind (run row30664Orientation.signs 24 0x63b46394b36464b3b46394a263a9a2b76487438773868476b276a7b57695a6946394a6748674a7649764736464b38463)) = box30664_10_gram49_run32 := by decide +kernel

private theorem box30664_10_gram49_run : box30664_10_gram37_right.bind (run row30664Orientation.signs 56 0x63b46394b36464b3b46394a263a9a2b76487438773868476b276a7b57695a6946394a6748674a7649764736464b38463b24394a263a9b4a74297648775b6b59643868476a2b5a6943294b974a674a7649264846364b7a2b76487b2765276769597a4846364b7b4a7a7b58675976575b6) = box30664_10_gram49_run32 :=
  run_from_eq row30664Orientation.signs 32 24 0x63b46394b36464b3b46394a263a9a2b76487438773868476b276a7b57695a6946394a6748674a7649764736464b38463b24394a263a9b4a74297648775b6b59643868476a2b5a6943294b974a674a7649264846364b7a2b76487b2765276769597a4846364b7b4a7a7b58675976575b6 box30664_10_gram49_run0_eq (box30664_10_gram49_run32_eq)

def box30664_10_gram49 : Tree 12 := .close 56 0x63b46394b36464b3b46394a263a9a2b76487438773868476b276a7b57695a6946394a6748674a7649764736464b38463b24394a263a9b4a74297648775b6b59643868476a2b5a6943294b974a674a7649264846364b7a2b76487b2765276769597a4846364b7b4a7a7b58675976575b6
private theorem box30664_10_gram49_checked : box30664_10_gram49.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram49_run (by decide +kernel)

def box30664_10_gram37 : Tree 12 := .split 1 0xb596 6 7 (163640562402261) box30664_10_gram38 box30664_10_gram49
private theorem box30664_10_gram37_checked : box30664_10_gram37.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram37_run box30664_10_gram37_left_eq box30664_10_gram37_right_eq box30664_10_gram38_checked box30664_10_gram49_checked

private def box30664_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram36_right.bind (run row30664Orientation.signs 32 0xb487b4968476b8958695b9856473846376ba94ba64baa6b943b9b4a76497438797b673b6b596847698b5a7b5b3a5b985a7647683a58364baa6b953b963a96497a7b697b675b673b6b5968695b98563859853b492a6b953b9))).map Grid.toRows)
private def box30664_10_gram50_run0 : Option (Grid 12) := box30664_10_gram50_run0Rows.map Grid.ofRows
private theorem box30664_10_gram50_run0_eq : (box30664_10_gram36_right.bind (run row30664Orientation.signs 32 0xb487b4968476b8958695b9856473846376ba94ba64baa6b943b9b4a76497438797b673b6b596847698b5a7b5b3a5b985a7647683a58364baa6b953b963a96497a7b697b675b673b6b5968695b98563859853b492a6b953b9)) = box30664_10_gram50_run0 := by decide +kernel

private def box30664_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram50_run0.bind (run row30664Orientation.signs 12 0xb487b4968476b8958695b9856473846376ba94ba64baa6b9))).map Grid.toRows)
private def box30664_10_gram50_run32 : Option (Grid 12) := box30664_10_gram50_run32Rows.map Grid.ofRows
private theorem box30664_10_gram50_run32_eq : (box30664_10_gram50_run0.bind (run row30664Orientation.signs 12 0xb487b4968476b8958695b9856473846376ba94ba64baa6b9)) = box30664_10_gram50_run32 := by decide +kernel

private theorem box30664_10_gram50_run : box30664_10_gram36_right.bind (run row30664Orientation.signs 44 0xb487b4968476b8958695b9856473846376ba94ba64baa6b943b9b4a76497438797b673b6b596847698b5a7b5b3a5b985a7647683a58364baa6b953b963a96497a7b697b675b673b6b5968695b98563859853b492a6b953b9) = box30664_10_gram50_run32 :=
  run_from_eq row30664Orientation.signs 32 12 0xb487b4968476b8958695b9856473846376ba94ba64baa6b943b9b4a76497438797b673b6b596847698b5a7b5b3a5b985a7647683a58364baa6b953b963a96497a7b697b675b673b6b5968695b98563859853b492a6b953b9 box30664_10_gram50_run0_eq (box30664_10_gram50_run32_eq)

def box30664_10_gram50 : Tree 12 := .close 44 0xb487b4968476b8958695b9856473846376ba94ba64baa6b943b9b4a76497438797b673b6b596847698b5a7b5b3a5b985a7647683a58364baa6b953b963a96497a7b697b675b673b6b5968695b98563859853b492a6b953b9
private theorem box30664_10_gram50_checked : box30664_10_gram50.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram50_run (by decide +kernel)

def box30664_10_gram36 : Tree 12 := .split 0 0x0 9 11 (-135275485099232) box30664_10_gram37 box30664_10_gram50
theorem box30664_10_gram36_checked : box30664_10_gram36.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram36_run box30664_10_gram36_left_eq box30664_10_gram36_right_eq box30664_10_gram37_checked box30664_10_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
