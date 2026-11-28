module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.Bounds

/-! # Gram checks for row 17479 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_15_gram8_left.bind (run row17479Orientation.signs 5 0x9540a0519460a1544051))).map Grid.toRows)
private def box17479_15_gram9_run0 : Option (Grid 12) := box17479_15_gram9_run0Rows.map Grid.ofRows
private theorem box17479_15_gram9_run0_eq : (box17479_15_gram8_left.bind (run row17479Orientation.signs 5 0x9540a0519460a1544051)) = box17479_15_gram9_run0 := by decide +kernel

private theorem box17479_15_gram9_run : box17479_15_gram8_left.bind (run row17479Orientation.signs 5 0x9540a0519460a1544051) = box17479_15_gram9_run0 :=
  box17479_15_gram9_run0_eq

private def box17479_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_15_gram9_run0 0 0 0 5 (95368152781448) false).map Grid.toRows)
private def box17479_15_gram9_left : Option (Grid 12) := box17479_15_gram9_leftRows.map Grid.ofRows
private theorem box17479_15_gram9_left_eq : splitChild? row17479Orientation.signs box17479_15_gram9_run0 0 0 0 5 (95368152781448) false = box17479_15_gram9_left := by decide +kernel

private def box17479_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_15_gram9_run0 0 0 0 5 (95368152781448) true).map Grid.toRows)
private def box17479_15_gram9_right : Option (Grid 12) := box17479_15_gram9_rightRows.map Grid.ofRows
private theorem box17479_15_gram9_right_eq : splitChild? row17479Orientation.signs box17479_15_gram9_run0 0 0 0 5 (95368152781448) true = box17479_15_gram9_right := by decide +kernel

private def box17479_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_15_gram9_left.bind (run row17479Orientation.signs 32 0x9351953195609150531051b953b8b598b9a797a5b985a5b4b3a4b1a4b154a1549853905375929832b581ba51b54192314321956053b897a5a395a195a5b4b1a492539053b543ba51a195b3a4b543b382b581ba514251432195609750a150915081302130a395a09570958093985390538032b58142519560975032109053a043956021304310321042539053605240519560a35021505310))).map Grid.toRows)
private def box17479_15_gram10_run0 : Option (Grid 12) := box17479_15_gram10_run0Rows.map Grid.ofRows
private theorem box17479_15_gram10_run0_eq : (box17479_15_gram9_left.bind (run row17479Orientation.signs 32 0x9351953195609150531051b953b8b598b9a797a5b985a5b4b3a4b1a4b154a1549853905375929832b581ba51b54192314321956053b897a5a395a195a5b4b1a492539053b543ba51a195b3a4b543b382b581ba514251432195609750a150915081302130a395a09570958093985390538032b58142519560975032109053a043956021304310321042539053605240519560a35021505310)) = box17479_15_gram10_run0 := by decide +kernel

private def box17479_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_15_gram10_run0.bind (run row17479Orientation.signs 32 0x9351953195609150531051b953b8b598b9a797a5b985a5b4b3a4b1a4b154a1549853905375929832b581ba51b54192314321956053b897a5a395a195a5b4b1a492539053b543ba51a195b3a4b543b382b581ba5142514321))).map Grid.toRows)
private def box17479_15_gram10_run32 : Option (Grid 12) := box17479_15_gram10_run32Rows.map Grid.ofRows
private theorem box17479_15_gram10_run32_eq : (box17479_15_gram10_run0.bind (run row17479Orientation.signs 32 0x9351953195609150531051b953b8b598b9a797a5b985a5b4b3a4b1a4b154a1549853905375929832b581ba51b54192314321956053b897a5a395a195a5b4b1a492539053b543ba51a195b3a4b543b382b581ba5142514321)) = box17479_15_gram10_run32 := by decide +kernel

private def box17479_15_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_15_gram10_run32.bind (run row17479Orientation.signs 12 0x9351953195609150531051b953b8b598b9a797a5b985a5b4))).map Grid.toRows)
private def box17479_15_gram10_run64 : Option (Grid 12) := box17479_15_gram10_run64Rows.map Grid.ofRows
private theorem box17479_15_gram10_run64_eq : (box17479_15_gram10_run32.bind (run row17479Orientation.signs 12 0x9351953195609150531051b953b8b598b9a797a5b985a5b4)) = box17479_15_gram10_run64 := by decide +kernel

private theorem box17479_15_gram10_run : box17479_15_gram9_left.bind (run row17479Orientation.signs 76 0x9351953195609150531051b953b8b598b9a797a5b985a5b4b3a4b1a4b154a1549853905375929832b581ba51b54192314321956053b897a5a395a195a5b4b1a492539053b543ba51a195b3a4b543b382b581ba514251432195609750a150915081302130a395a09570958093985390538032b58142519560975032109053a043956021304310321042539053605240519560a35021505310) = box17479_15_gram10_run64 :=
  run_from_eq row17479Orientation.signs 32 44 0x9351953195609150531051b953b8b598b9a797a5b985a5b4b3a4b1a4b154a1549853905375929832b581ba51b54192314321956053b897a5a395a195a5b4b1a492539053b543ba51a195b3a4b543b382b581ba514251432195609750a150915081302130a395a09570958093985390538032b58142519560975032109053a043956021304310321042539053605240519560a35021505310 box17479_15_gram10_run0_eq (run_from_eq row17479Orientation.signs 32 12 0x9351953195609150531051b953b8b598b9a797a5b985a5b4b3a4b1a4b154a1549853905375929832b581ba51b54192314321956053b897a5a395a195a5b4b1a492539053b543ba51a195b3a4b543b382b581ba5142514321 box17479_15_gram10_run32_eq (box17479_15_gram10_run64_eq))

def box17479_15_gram10 : Tree 12 := .close 76 0x9351953195609150531051b953b8b598b9a797a5b985a5b4b3a4b1a4b154a1549853905375929832b581ba51b54192314321956053b897a5a395a195a5b4b1a492539053b543ba51a195b3a4b543b382b581ba514251432195609750a150915081302130a395a09570958093985390538032b58142519560975032109053a043956021304310321042539053605240519560a35021505310
private theorem box17479_15_gram10_checked : box17479_15_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box17479_15_gram10_run (by decide +kernel)

private def box17479_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_15_gram9_right.bind (run row17479Orientation.signs 15 0x935195315390956091509053905195609150905395609053605295605310))).map Grid.toRows)
private def box17479_15_gram11_run0 : Option (Grid 12) := box17479_15_gram11_run0Rows.map Grid.ofRows
private theorem box17479_15_gram11_run0_eq : (box17479_15_gram9_right.bind (run row17479Orientation.signs 15 0x935195315390956091509053905195609150905395609053605295605310)) = box17479_15_gram11_run0 := by decide +kernel

private theorem box17479_15_gram11_run : box17479_15_gram9_right.bind (run row17479Orientation.signs 15 0x935195315390956091509053905195609150905395609053605295605310) = box17479_15_gram11_run0 :=
  box17479_15_gram11_run0_eq

def box17479_15_gram11 : Tree 12 := .close 15 0x935195315390956091509053905195609150905395609053605295605310
private theorem box17479_15_gram11_checked : box17479_15_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box17479_15_gram11_run (by decide +kernel)

def box17479_15_gram9 : Tree 12 := .split 5 0x9540a0519460a1544051 0 5 (95368152781448) box17479_15_gram10 box17479_15_gram11
theorem box17479_15_gram9_checked : box17479_15_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box17479_15_gram9_run box17479_15_gram9_left_eq box17479_15_gram9_right_eq box17479_15_gram10_checked box17479_15_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
