module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.Bounds

/-! # Gram checks for row 30251 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram1_left.bind (run row30251Orientation.signs 1 0x6153))).map Grid.toRows)
private def box30251_4_gram2_run0 : Option (Grid 12) := box30251_4_gram2_run0Rows.map Grid.ofRows
private theorem box30251_4_gram2_run0_eq : (box30251_4_gram1_left.bind (run row30251Orientation.signs 1 0x6153)) = box30251_4_gram2_run0 := by decide +kernel

private theorem box30251_4_gram2_run : box30251_4_gram1_left.bind (run row30251Orientation.signs 1 0x6153) = box30251_4_gram2_run0 :=
  box30251_4_gram2_run0_eq

private def box30251_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram2_run0 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box30251_4_gram2_left : Option (Grid 12) := box30251_4_gram2_leftRows.map Grid.ofRows
private theorem box30251_4_gram2_left_eq : splitChild? row30251Orientation.signs box30251_4_gram2_run0 0 0 3 10 (-111770001300544) false = box30251_4_gram2_left := by decide +kernel

private def box30251_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram2_run0 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box30251_4_gram2_right : Option (Grid 12) := box30251_4_gram2_rightRows.map Grid.ofRows
private theorem box30251_4_gram2_right_eq : splitChild? row30251Orientation.signs box30251_4_gram2_run0 0 0 3 10 (-111770001300544) true = box30251_4_gram2_right := by decide +kernel

private theorem box30251_4_gram3_run : box30251_4_gram2_left.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram2_left :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram2_left

private def box30251_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram2_left 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box30251_4_gram3_left : Option (Grid 12) := box30251_4_gram3_leftRows.map Grid.ofRows
private theorem box30251_4_gram3_left_eq : splitChild? row30251Orientation.signs box30251_4_gram2_left 0 0 0 5 (64837470614226) false = box30251_4_gram3_left := by decide +kernel

private def box30251_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram2_left 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box30251_4_gram3_right : Option (Grid 12) := box30251_4_gram3_rightRows.map Grid.ofRows
private theorem box30251_4_gram3_right_eq : splitChild? row30251Orientation.signs box30251_4_gram2_left 0 0 0 5 (64837470614226) true = box30251_4_gram3_right := by decide +kernel

private def box30251_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram3_left.bind (run row30251Orientation.signs 11 0x513053a7753053a75021215075305021215050212150))).map Grid.toRows)
private def box30251_4_gram4_run0 : Option (Grid 12) := box30251_4_gram4_run0Rows.map Grid.ofRows
private theorem box30251_4_gram4_run0_eq : (box30251_4_gram3_left.bind (run row30251Orientation.signs 11 0x513053a7753053a75021215075305021215050212150)) = box30251_4_gram4_run0 := by decide +kernel

private theorem box30251_4_gram4_run : box30251_4_gram3_left.bind (run row30251Orientation.signs 11 0x513053a7753053a75021215075305021215050212150) = box30251_4_gram4_run0 :=
  box30251_4_gram4_run0_eq

def box30251_4_gram4 : Tree 12 := .close 11 0x513053a7753053a75021215075305021215050212150
private theorem box30251_4_gram4_checked : box30251_4_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram4_run (by decide +kernel)

private def box30251_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram3_right.bind (run row30251Orientation.signs 8 0x53a7a37553617530612053a760537530))).map Grid.toRows)
private def box30251_4_gram5_run0 : Option (Grid 12) := box30251_4_gram5_run0Rows.map Grid.ofRows
private theorem box30251_4_gram5_run0_eq : (box30251_4_gram3_right.bind (run row30251Orientation.signs 8 0x53a7a37553617530612053a760537530)) = box30251_4_gram5_run0 := by decide +kernel

private theorem box30251_4_gram5_run : box30251_4_gram3_right.bind (run row30251Orientation.signs 8 0x53a7a37553617530612053a760537530) = box30251_4_gram5_run0 :=
  box30251_4_gram5_run0_eq

def box30251_4_gram5 : Tree 12 := .close 8 0x53a7a37553617530612053a760537530
private theorem box30251_4_gram5_checked : box30251_4_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram5_run (by decide +kernel)

def box30251_4_gram3 : Tree 12 := .split 0 0x0 0 5 (64837470614226) box30251_4_gram4 box30251_4_gram5
private theorem box30251_4_gram3_checked : box30251_4_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram3_run box30251_4_gram3_left_eq box30251_4_gram3_right_eq box30251_4_gram4_checked box30251_4_gram5_checked

private def box30251_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram2_right.bind (run row30251Orientation.signs 32 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a68176815361873165316120a18682a532a571a5a285a3658265316575a3a6737163a853a8526032a681768187316531a18682a532a571a5a285a3658265316575a37163a853a852a681768165317130a18682a571a5a3658265316575a3a8538753a653a852a6815361a6516531a18682a582653165a853a6536153a652536165316120603232a5a073))).map Grid.toRows)
private def box30251_4_gram6_run0 : Option (Grid 12) := box30251_4_gram6_run0Rows.map Grid.ofRows
private theorem box30251_4_gram6_run0_eq : (box30251_4_gram2_right.bind (run row30251Orientation.signs 32 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a68176815361873165316120a18682a532a571a5a285a3658265316575a3a6737163a853a8526032a681768187316531a18682a532a571a5a285a3658265316575a37163a853a852a681768165317130a18682a571a5a3658265316575a3a8538753a653a852a6815361a6516531a18682a582653165a853a6536153a652536165316120603232a5a073)) = box30251_4_gram6_run0 := by decide +kernel

private def box30251_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram6_run0.bind (run row30251Orientation.signs 32 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a68176815361873165316120a18682a532a571a5a285a3658265316575a3a6737163a853a8526032a681768187316531a18682a532a571a5a285a3658265316575a37163a853a852a681))).map Grid.toRows)
private def box30251_4_gram6_run32 : Option (Grid 12) := box30251_4_gram6_run32Rows.map Grid.ofRows
private theorem box30251_4_gram6_run32_eq : (box30251_4_gram6_run0.bind (run row30251Orientation.signs 32 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a68176815361873165316120a18682a532a571a5a285a3658265316575a3a6737163a853a8526032a681768187316531a18682a532a571a5a285a3658265316575a37163a853a852a681)) = box30251_4_gram6_run32 := by decide +kernel

private def box30251_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram6_run32.bind (run row30251Orientation.signs 32 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a6817681536187316531))).map Grid.toRows)
private def box30251_4_gram6_run64 : Option (Grid 12) := box30251_4_gram6_run64Rows.map Grid.ofRows
private theorem box30251_4_gram6_run64_eq : (box30251_4_gram6_run32.bind (run row30251Orientation.signs 32 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a6817681536187316531)) = box30251_4_gram6_run64 := by decide +kernel

private def box30251_4_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram6_run64.bind (run row30251Orientation.signs 32 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a051))).map Grid.toRows)
private def box30251_4_gram6_run96 : Option (Grid 12) := box30251_4_gram6_run96Rows.map Grid.ofRows
private theorem box30251_4_gram6_run96_eq : (box30251_4_gram6_run64.bind (run row30251Orientation.signs 32 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a051)) = box30251_4_gram6_run96 := by decide +kernel

private def box30251_4_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram6_run96.bind (run row30251Orientation.signs 5 0xa6516531613061a881a6))).map Grid.toRows)
private def box30251_4_gram6_run128 : Option (Grid 12) := box30251_4_gram6_run128Rows.map Grid.ofRows
private theorem box30251_4_gram6_run128_eq : (box30251_4_gram6_run96.bind (run row30251Orientation.signs 5 0xa6516531613061a881a6)) = box30251_4_gram6_run128 := by decide +kernel

private theorem box30251_4_gram6_run : box30251_4_gram2_right.bind (run row30251Orientation.signs 133 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a68176815361873165316120a18682a532a571a5a285a3658265316575a3a6737163a853a8526032a681768187316531a18682a532a571a5a285a3658265316575a37163a853a852a681768165317130a18682a571a5a3658265316575a3a8538753a653a852a6815361a6516531a18682a582653165a853a6536153a652536165316120603232a5a073) = box30251_4_gram6_run128 :=
  run_from_eq row30251Orientation.signs 32 101 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a68176815361873165316120a18682a532a571a5a285a3658265316575a3a6737163a853a8526032a681768187316531a18682a532a571a5a285a3658265316575a37163a853a852a681768165317130a18682a571a5a3658265316575a3a8538753a653a852a6815361a6516531a18682a582653165a853a6536153a652536165316120603232a5a073 box30251_4_gram6_run0_eq (run_from_eq row30251Orientation.signs 32 69 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a68176815361873165316120a18682a532a571a5a285a3658265316575a3a6737163a853a8526032a681768187316531a18682a532a571a5a285a3658265316575a37163a853a852a681 box30251_4_gram6_run32_eq (run_from_eq row30251Orientation.signs 32 37 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a6817681536187316531 box30251_4_gram6_run64_eq (run_from_eq row30251Orientation.signs 32 5 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a051 box30251_4_gram6_run96_eq (box30251_4_gram6_run128_eq))))

def box30251_4_gram6 : Tree 12 := .close 133 0xa6516531613061a881a631a661a5a865a365a165316565a3a673a853768153618731a620612071a5a3657163a0637681a051873165317530a620a6737163a06350a26032a6817681a05132a571a5a285a365316575a3a673a063a853875350a2a852a681768153616120a18682a571a5a285a36575a3a673a063a853a8526032a68176815361873165316120a18682a532a571a5a285a3658265316575a3a6737163a853a8526032a681768187316531a18682a532a571a5a285a3658265316575a37163a853a852a681768165317130a18682a571a5a3658265316575a3a8538753a653a852a6815361a6516531a18682a582653165a853a6536153a652536165316120603232a5a073
private theorem box30251_4_gram6_checked : box30251_4_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram6_run (by decide +kernel)

def box30251_4_gram2 : Tree 12 := .split 1 0x6153 3 10 (-111770001300544) box30251_4_gram3 box30251_4_gram6
theorem box30251_4_gram2_checked : box30251_4_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram2_run box30251_4_gram2_left_eq box30251_4_gram2_right_eq box30251_4_gram3_checked box30251_4_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
