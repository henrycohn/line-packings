module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30367 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30367_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30367Pattern row30367Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30367_3_start : Option (Grid 12) := box30367_3_startRows.map Grid.ofRows
private theorem box30367_3_start_eq : (some (angleStart row30367Pattern row30367Cuts (204896190859312, 205265626766245))) = box30367_3_start := by decide +kernel

private def box30367_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_start.bind (run row30367Orientation.signs 12 0x408275a995b782b5b2a585ba75a9ba97438663846084b061))).map Grid.toRows)
private def box30367_3_gram0_run0 : Option (Grid 12) := box30367_3_gram0_run0Rows.map Grid.ofRows
private theorem box30367_3_gram0_run0_eq : (box30367_3_start.bind (run row30367Orientation.signs 12 0x408275a995b782b5b2a585ba75a9ba97438663846084b061)) = box30367_3_gram0_run0 := by decide +kernel

private theorem box30367_3_gram0_run : box30367_3_start.bind (run row30367Orientation.signs 12 0x408275a995b782b5b2a585ba75a9ba97438663846084b061) = box30367_3_gram0_run0 :=
  box30367_3_gram0_run0_eq

private def box30367_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_3_gram0_run0 0 0 4 5 (113378073571005) false).map Grid.toRows)
private def box30367_3_gram0_left : Option (Grid 12) := box30367_3_gram0_leftRows.map Grid.ofRows
private theorem box30367_3_gram0_left_eq : splitChild? row30367Orientation.signs box30367_3_gram0_run0 0 0 4 5 (113378073571005) false = box30367_3_gram0_left := by decide +kernel

private def box30367_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_3_gram0_run0 0 0 4 5 (113378073571005) true).map Grid.toRows)
private def box30367_3_gram0_right : Option (Grid 12) := box30367_3_gram0_rightRows.map Grid.ofRows
private theorem box30367_3_gram0_right_eq : splitChild? row30367Orientation.signs box30367_3_gram0_run0 0 0 4 5 (113378073571005) true = box30367_3_gram0_right := by decide +kernel

private def box30367_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram0_left.bind (run row30367Orientation.signs 4 0x4086608181a5a154))).map Grid.toRows)
private def box30367_3_gram1_run0 : Option (Grid 12) := box30367_3_gram1_run0Rows.map Grid.ofRows
private theorem box30367_3_gram1_run0_eq : (box30367_3_gram0_left.bind (run row30367Orientation.signs 4 0x4086608181a5a154)) = box30367_3_gram1_run0 := by decide +kernel

private theorem box30367_3_gram1_run : box30367_3_gram0_left.bind (run row30367Orientation.signs 4 0x4086608181a5a154) = box30367_3_gram1_run0 :=
  box30367_3_gram1_run0_eq

private def box30367_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_3_gram1_run0 0 0 5 6 (113378073571005) false).map Grid.toRows)
private def box30367_3_gram1_left : Option (Grid 12) := box30367_3_gram1_leftRows.map Grid.ofRows
private theorem box30367_3_gram1_left_eq : splitChild? row30367Orientation.signs box30367_3_gram1_run0 0 0 5 6 (113378073571005) false = box30367_3_gram1_left := by decide +kernel

private def box30367_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_3_gram1_run0 0 0 5 6 (113378073571005) true).map Grid.toRows)
private def box30367_3_gram1_right : Option (Grid 12) := box30367_3_gram1_rightRows.map Grid.ofRows
private theorem box30367_3_gram1_right_eq : splitChild? row30367Orientation.signs box30367_3_gram1_run0 0 0 5 6 (113378073571005) true = box30367_3_gram1_right := by decide +kernel

private def box30367_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram1_left.bind (run row30367Orientation.signs 32 0x53a8a32181603160824032404086218460846082a3424081816031203210316082403240318640863284608460824081218081608240608240818120821021ba82b5b265))).map Grid.toRows)
private def box30367_3_gram2_run0 : Option (Grid 12) := box30367_3_gram2_run0Rows.map Grid.ofRows
private theorem box30367_3_gram2_run0_eq : (box30367_3_gram1_left.bind (run row30367Orientation.signs 32 0x53a8a32181603160824032404086218460846082a3424081816031203210316082403240318640863284608460824081218081608240608240818120821021ba82b5b265)) = box30367_3_gram2_run0 := by decide +kernel

private def box30367_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram2_run0.bind (run row30367Orientation.signs 2 0x53a8a321))).map Grid.toRows)
private def box30367_3_gram2_run32 : Option (Grid 12) := box30367_3_gram2_run32Rows.map Grid.ofRows
private theorem box30367_3_gram2_run32_eq : (box30367_3_gram2_run0.bind (run row30367Orientation.signs 2 0x53a8a321)) = box30367_3_gram2_run32 := by decide +kernel

private theorem box30367_3_gram2_run : box30367_3_gram1_left.bind (run row30367Orientation.signs 34 0x53a8a32181603160824032404086218460846082a3424081816031203210316082403240318640863284608460824081218081608240608240818120821021ba82b5b265) = box30367_3_gram2_run32 :=
  run_from_eq row30367Orientation.signs 32 2 0x53a8a32181603160824032404086218460846082a3424081816031203210316082403240318640863284608460824081218081608240608240818120821021ba82b5b265 box30367_3_gram2_run0_eq (box30367_3_gram2_run32_eq)

private def box30367_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_3_gram2_run32 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box30367_3_gram2_left : Option (Grid 12) := box30367_3_gram2_leftRows.map Grid.ofRows
private theorem box30367_3_gram2_left_eq : splitChild? row30367Orientation.signs box30367_3_gram2_run32 0 0 4 5 (67434296973385) false = box30367_3_gram2_left := by decide +kernel

private def box30367_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_3_gram2_run32 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box30367_3_gram2_right : Option (Grid 12) := box30367_3_gram2_rightRows.map Grid.ofRows
private theorem box30367_3_gram2_right_eq : splitChild? row30367Orientation.signs box30367_3_gram2_run32 0 0 4 5 (67434296973385) true = box30367_3_gram2_right := by decide +kernel

private def box30367_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram2_left.bind (run row30367Orientation.signs 8 0x8421218081204286218681a582548542))).map Grid.toRows)
private def box30367_3_gram3_run0 : Option (Grid 12) := box30367_3_gram3_run0Rows.map Grid.ofRows
private theorem box30367_3_gram3_run0_eq : (box30367_3_gram2_left.bind (run row30367Orientation.signs 8 0x8421218081204286218681a582548542)) = box30367_3_gram3_run0 := by decide +kernel

private theorem box30367_3_gram3_run : box30367_3_gram2_left.bind (run row30367Orientation.signs 8 0x8421218081204286218681a582548542) = box30367_3_gram3_run0 :=
  box30367_3_gram3_run0_eq

def box30367_3_gram3 : Tree 12 := .close 8 0x8421218081204286218681a582548542
private theorem box30367_3_gram3_checked : box30367_3_gram3.checkToFrom row30367Orientation.signs (fun _ => false) box30367_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30367_3_gram3_run (by decide +kernel)

private def box30367_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram2_right.bind (run row30367Orientation.signs 32 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a3756184608450849753a1826082a34240815341218081603160824032403120321085ba53a8ba974286408682b581a5a3756184608497536082a34240815341218081603160824032403120321085baba974286408682b581a5618460849753608240812180824085baba97428682b581a55384975385ba53a8ba97a375975353a8a37553415041))).map Grid.toRows)
private def box30367_3_gram4_run0 : Option (Grid 12) := box30367_3_gram4_run0Rows.map Grid.ofRows
private theorem box30367_3_gram4_run0_eq : (box30367_3_gram2_right.bind (run row30367Orientation.signs 32 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a3756184608450849753a1826082a34240815341218081603160824032403120321085ba53a8ba974286408682b581a5a3756184608497536082a34240815341218081603160824032403120321085baba974286408682b581a5618460849753608240812180824085baba97428682b581a55384975385ba53a8ba97a375975353a8a37553415041)) = box30367_3_gram4_run0 := by decide +kernel

private def box30367_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram4_run0.bind (run row30367Orientation.signs 32 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a3756184608450849753a1826082a34240815341218081603160824032403120321085ba53a8ba974286408682b581a5a3756184608497536082a342408153412180816031608240))).map Grid.toRows)
private def box30367_3_gram4_run32 : Option (Grid 12) := box30367_3_gram4_run32Rows.map Grid.ofRows
private theorem box30367_3_gram4_run32_eq : (box30367_3_gram4_run0.bind (run row30367Orientation.signs 32 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a3756184608450849753a1826082a34240815341218081603160824032403120321085ba53a8ba974286408682b581a5a3756184608497536082a342408153412180816031608240)) = box30367_3_gram4_run32 := by decide +kernel

private def box30367_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram4_run32.bind (run row30367Orientation.signs 32 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a375618460845084))).map Grid.toRows)
private def box30367_3_gram4_run64 : Option (Grid 12) := box30367_3_gram4_run64Rows.map Grid.ofRows
private theorem box30367_3_gram4_run64_eq : (box30367_3_gram4_run32.bind (run row30367Orientation.signs 32 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a375618460845084)) = box30367_3_gram4_run64 := by decide +kernel

private def box30367_3_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram4_run64.bind (run row30367Orientation.signs 25 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084))).map Grid.toRows)
private def box30367_3_gram4_run96 : Option (Grid 12) := box30367_3_gram4_run96Rows.map Grid.ofRows
private theorem box30367_3_gram4_run96_eq : (box30367_3_gram4_run64.bind (run row30367Orientation.signs 25 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084)) = box30367_3_gram4_run96 := by decide +kernel

private theorem box30367_3_gram4_run : box30367_3_gram2_right.bind (run row30367Orientation.signs 121 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a3756184608450849753a1826082a34240815341218081603160824032403120321085ba53a8ba974286408682b581a5a3756184608497536082a34240815341218081603160824032403120321085baba974286408682b581a5618460849753608240812180824085baba97428682b581a55384975385ba53a8ba97a375975353a8a37553415041) = box30367_3_gram4_run96 :=
  run_from_eq row30367Orientation.signs 32 89 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a3756184608450849753a1826082a34240815341218081603160824032403120321085ba53a8ba974286408682b581a5a3756184608497536082a34240815341218081603160824032403120321085baba974286408682b581a5618460849753608240812180824085baba97428682b581a55384975385ba53a8ba97a375975353a8a37553415041 box30367_3_gram4_run0_eq (run_from_eq row30367Orientation.signs 32 57 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a3756184608450849753a1826082a34240815341218081603160824032403120321085ba53a8ba974286408682b581a5a3756184608497536082a342408153412180816031608240 box30367_3_gram4_run32_eq (run_from_eq row30367Orientation.signs 32 25 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a375618460845084 box30367_3_gram4_run64_eq (box30367_3_gram4_run96_eq)))

def box30367_3_gram4 : Tree 12 := .close 121 0x60436382634243514251543143b063a02180b4603160a64032404320631053b842862186408682b532b581a531a561846084a063b043b3a2a682a3826082b052a3b1b481b381b2814081b361a051534181603160824032403120321085ba53a8ba974286408682b581a5a3756184608450849753a1826082a34240815341218081603160824032403120321085ba53a8ba974286408682b581a5a3756184608497536082a34240815341218081603160824032403120321085baba974286408682b581a5618460849753608240812180824085baba97428682b581a55384975385ba53a8ba97a375975353a8a37553415041
private theorem box30367_3_gram4_checked : box30367_3_gram4.checkToFrom row30367Orientation.signs (fun _ => false) box30367_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30367_3_gram4_run (by decide +kernel)

def box30367_3_gram2 : Tree 12 := .split 34 0x53a8a32181603160824032404086218460846082a3424081816031203210316082403240318640863284608460824081218081608240608240818120821021ba82b5b265 4 5 (67434296973385) box30367_3_gram3 box30367_3_gram4
private theorem box30367_3_gram2_checked : box30367_3_gram2.checkToFrom row30367Orientation.signs (fun _ => false) box30367_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30367_3_gram2_run box30367_3_gram2_left_eq box30367_3_gram2_right_eq box30367_3_gram3_checked box30367_3_gram4_checked

private def box30367_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram1_right.bind (run row30367Orientation.signs 32 0xb385b37553847583546385625362b38165718761b36182403240321053a8408671a431844081a361326081603160215031b7a69774657165a3649654506260525061a651))).map Grid.toRows)
private def box30367_3_gram5_run0 : Option (Grid 12) := box30367_3_gram5_run0Rows.map Grid.ofRows
private theorem box30367_3_gram5_run0_eq : (box30367_3_gram1_right.bind (run row30367Orientation.signs 32 0xb385b37553847583546385625362b38165718761b36182403240321053a8408671a431844081a361326081603160215031b7a69774657165a3649654506260525061a651)) = box30367_3_gram5_run0 := by decide +kernel

private def box30367_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram5_run0.bind (run row30367Orientation.signs 2 0xb385b375))).map Grid.toRows)
private def box30367_3_gram5_run32 : Option (Grid 12) := box30367_3_gram5_run32Rows.map Grid.ofRows
private theorem box30367_3_gram5_run32_eq : (box30367_3_gram5_run0.bind (run row30367Orientation.signs 2 0xb385b375)) = box30367_3_gram5_run32 := by decide +kernel

private theorem box30367_3_gram5_run : box30367_3_gram1_right.bind (run row30367Orientation.signs 34 0xb385b37553847583546385625362b38165718761b36182403240321053a8408671a431844081a361326081603160215031b7a69774657165a3649654506260525061a651) = box30367_3_gram5_run32 :=
  run_from_eq row30367Orientation.signs 32 2 0xb385b37553847583546385625362b38165718761b36182403240321053a8408671a431844081a361326081603160215031b7a69774657165a3649654506260525061a651 box30367_3_gram5_run0_eq (box30367_3_gram5_run32_eq)

def box30367_3_gram5 : Tree 12 := .close 34 0xb385b37553847583546385625362b38165718761b36182403240321053a8408671a431844081a361326081603160215031b7a69774657165a3649654506260525061a651
private theorem box30367_3_gram5_checked : box30367_3_gram5.checkToFrom row30367Orientation.signs (fun _ => false) box30367_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box30367_3_gram5_run (by decide +kernel)

def box30367_3_gram1 : Tree 12 := .split 4 0x4086608181a5a154 5 6 (113378073571005) box30367_3_gram2 box30367_3_gram5
private theorem box30367_3_gram1_checked : box30367_3_gram1.checkToFrom row30367Orientation.signs (fun _ => false) box30367_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30367_3_gram1_run box30367_3_gram1_left_eq box30367_3_gram1_right_eq box30367_3_gram2_checked box30367_3_gram5_checked

private def box30367_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram0_right.bind (run row30367Orientation.signs 32 0xa385a3758593a3829842a3425341316082403240314053b892b6428640866084965454926082b3614051b3408240314032a996a792b696545492a6824082b0524051b2a992b682b59654b2549254b45250425041))).map Grid.toRows)
private def box30367_3_gram6_run0 : Option (Grid 12) := box30367_3_gram6_run0Rows.map Grid.ofRows
private theorem box30367_3_gram6_run0_eq : (box30367_3_gram0_right.bind (run row30367Orientation.signs 32 0xa385a3758593a3829842a3425341316082403240314053b892b6428640866084965454926082b3614051b3408240314032a996a792b696545492a6824082b0524051b2a992b682b59654b2549254b45250425041)) = box30367_3_gram6_run0 := by decide +kernel

private def box30367_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_3_gram6_run0.bind (run row30367Orientation.signs 10 0xa385a3758593a3829842a3425341316082403240))).map Grid.toRows)
private def box30367_3_gram6_run32 : Option (Grid 12) := box30367_3_gram6_run32Rows.map Grid.ofRows
private theorem box30367_3_gram6_run32_eq : (box30367_3_gram6_run0.bind (run row30367Orientation.signs 10 0xa385a3758593a3829842a3425341316082403240)) = box30367_3_gram6_run32 := by decide +kernel

private theorem box30367_3_gram6_run : box30367_3_gram0_right.bind (run row30367Orientation.signs 42 0xa385a3758593a3829842a3425341316082403240314053b892b6428640866084965454926082b3614051b3408240314032a996a792b696545492a6824082b0524051b2a992b682b59654b2549254b45250425041) = box30367_3_gram6_run32 :=
  run_from_eq row30367Orientation.signs 32 10 0xa385a3758593a3829842a3425341316082403240314053b892b6428640866084965454926082b3614051b3408240314032a996a792b696545492a6824082b0524051b2a992b682b59654b2549254b45250425041 box30367_3_gram6_run0_eq (box30367_3_gram6_run32_eq)

def box30367_3_gram6 : Tree 12 := .close 42 0xa385a3758593a3829842a3425341316082403240314053b892b6428640866084965454926082b3614051b3408240314032a996a792b696545492a6824082b0524051b2a992b682b59654b2549254b45250425041
private theorem box30367_3_gram6_checked : box30367_3_gram6.checkToFrom row30367Orientation.signs (fun _ => false) box30367_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box30367_3_gram6_run (by decide +kernel)

def box30367_3_gram0 : Tree 12 := .split 12 0x408275a995b782b5b2a585ba75a9ba97438663846084b061 4 5 (113378073571005) box30367_3_gram1 box30367_3_gram6
private theorem box30367_3_gram0_checked : box30367_3_gram0.checkToFrom row30367Orientation.signs (fun _ => false) box30367_3_start = true :=
  Tree.checkToFrom_split_eq box30367_3_gram0_run box30367_3_gram0_left_eq box30367_3_gram0_right_eq box30367_3_gram1_checked box30367_3_gram6_checked

def box30367_3 : CoherenceTree 12 := .box box30367_3_gram0

theorem box30367_3_checked : box30367_3.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30367Pattern) (s := row30367Orientation.signs) (cuts := row30367Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30367_3_gram0)
    box30367_3_start_eq box30367_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
