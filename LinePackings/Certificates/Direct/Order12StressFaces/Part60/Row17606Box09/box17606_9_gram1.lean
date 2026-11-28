module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.Bounds

/-! # Gram checks for row 17606 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_9_gram1_run : box17606_9_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_9_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_9_gram0_left

private def box17606_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram0_left 0 0 1 5 (117528569079968) false).map Grid.toRows)
private def box17606_9_gram1_left : Option (Grid 12) := box17606_9_gram1_leftRows.map Grid.ofRows
private theorem box17606_9_gram1_left_eq : splitChild? row17606Orientation.signs box17606_9_gram0_left 0 0 1 5 (117528569079968) false = box17606_9_gram1_left := by decide +kernel

private def box17606_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram0_left 0 0 1 5 (117528569079968) true).map Grid.toRows)
private def box17606_9_gram1_right : Option (Grid 12) := box17606_9_gram1_rightRows.map Grid.ofRows
private theorem box17606_9_gram1_right_eq : splitChild? row17606Orientation.signs box17606_9_gram0_left 0 0 1 5 (117528569079968) true = box17606_9_gram1_right := by decide +kernel

private theorem box17606_9_gram2_run : box17606_9_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_9_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_9_gram1_left

private def box17606_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram1_left 0 0 0 5 (72551732516032) false).map Grid.toRows)
private def box17606_9_gram2_left : Option (Grid 12) := box17606_9_gram2_leftRows.map Grid.ofRows
private theorem box17606_9_gram2_left_eq : splitChild? row17606Orientation.signs box17606_9_gram1_left 0 0 0 5 (72551732516032) false = box17606_9_gram2_left := by decide +kernel

private def box17606_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram1_left 0 0 0 5 (72551732516032) true).map Grid.toRows)
private def box17606_9_gram2_right : Option (Grid 12) := box17606_9_gram2_rightRows.map Grid.ofRows
private theorem box17606_9_gram2_right_eq : splitChild? row17606Orientation.signs box17606_9_gram1_left 0 0 0 5 (72551732516032) true = box17606_9_gram2_right := by decide +kernel

private def box17606_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram2_left.bind (run row17606Orientation.signs 20 0x908585939853807285b185215120531082b12130512032107095213032102130321097a595602150))).map Grid.toRows)
private def box17606_9_gram3_run0 : Option (Grid 12) := box17606_9_gram3_run0Rows.map Grid.ofRows
private theorem box17606_9_gram3_run0_eq : (box17606_9_gram2_left.bind (run row17606Orientation.signs 20 0x908585939853807285b185215120531082b12130512032107095213032102130321097a595602150)) = box17606_9_gram3_run0 := by decide +kernel

private theorem box17606_9_gram3_run : box17606_9_gram2_left.bind (run row17606Orientation.signs 20 0x908585939853807285b185215120531082b12130512032107095213032102130321097a595602150) = box17606_9_gram3_run0 :=
  box17606_9_gram3_run0_eq

def box17606_9_gram3 : Tree 12 := .close 20 0x908585939853807285b185215120531082b12130512032107095213032102130321097a595602150
private theorem box17606_9_gram3_checked : box17606_9_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_9_gram3_run (by decide +kernel)

private def box17606_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram2_right.bind (run row17606Orientation.signs 2 0x40316052))).map Grid.toRows)
private def box17606_9_gram4_run0 : Option (Grid 12) := box17606_9_gram4_run0Rows.map Grid.ofRows
private theorem box17606_9_gram4_run0_eq : (box17606_9_gram2_right.bind (run row17606Orientation.signs 2 0x40316052)) = box17606_9_gram4_run0 := by decide +kernel

private theorem box17606_9_gram4_run : box17606_9_gram2_right.bind (run row17606Orientation.signs 2 0x40316052) = box17606_9_gram4_run0 :=
  box17606_9_gram4_run0_eq

private def box17606_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram4_run0 0 0 1 5 (72551732516032) false).map Grid.toRows)
private def box17606_9_gram4_left : Option (Grid 12) := box17606_9_gram4_leftRows.map Grid.ofRows
private theorem box17606_9_gram4_left_eq : splitChild? row17606Orientation.signs box17606_9_gram4_run0 0 0 1 5 (72551732516032) false = box17606_9_gram4_left := by decide +kernel

private def box17606_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram4_run0 0 0 1 5 (72551732516032) true).map Grid.toRows)
private def box17606_9_gram4_right : Option (Grid 12) := box17606_9_gram4_rightRows.map Grid.ofRows
private theorem box17606_9_gram4_right_eq : splitChild? row17606Orientation.signs box17606_9_gram4_run0 0 0 1 5 (72551732516032) true = box17606_9_gram4_right := by decide +kernel

private def box17606_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram4_left.bind (run row17606Orientation.signs 11 0x98539851534153909560954040319460431085b14051))).map Grid.toRows)
private def box17606_9_gram5_run0 : Option (Grid 12) := box17606_9_gram5_run0Rows.map Grid.ofRows
private theorem box17606_9_gram5_run0_eq : (box17606_9_gram4_left.bind (run row17606Orientation.signs 11 0x98539851534153909560954040319460431085b14051)) = box17606_9_gram5_run0 := by decide +kernel

private theorem box17606_9_gram5_run : box17606_9_gram4_left.bind (run row17606Orientation.signs 11 0x98539851534153909560954040319460431085b14051) = box17606_9_gram5_run0 :=
  box17606_9_gram5_run0_eq

def box17606_9_gram5 : Tree 12 := .close 11 0x98539851534153909560954040319460431085b14051
private theorem box17606_9_gram5_checked : box17606_9_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box17606_9_gram5_run (by decide +kernel)

private def box17606_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram4_right.bind (run row17606Orientation.signs 14 0x985195609085985385b1956095a4857282b19460b154405121505310))).map Grid.toRows)
private def box17606_9_gram6_run0 : Option (Grid 12) := box17606_9_gram6_run0Rows.map Grid.ofRows
private theorem box17606_9_gram6_run0_eq : (box17606_9_gram4_right.bind (run row17606Orientation.signs 14 0x985195609085985385b1956095a4857282b19460b154405121505310)) = box17606_9_gram6_run0 := by decide +kernel

private theorem box17606_9_gram6_run : box17606_9_gram4_right.bind (run row17606Orientation.signs 14 0x985195609085985385b1956095a4857282b19460b154405121505310) = box17606_9_gram6_run0 :=
  box17606_9_gram6_run0_eq

def box17606_9_gram6 : Tree 12 := .close 14 0x985195609085985385b1956095a4857282b19460b154405121505310
private theorem box17606_9_gram6_checked : box17606_9_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box17606_9_gram6_run (by decide +kernel)

def box17606_9_gram4 : Tree 12 := .split 2 0x40316052 1 5 (72551732516032) box17606_9_gram5 box17606_9_gram6
private theorem box17606_9_gram4_checked : box17606_9_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_9_gram4_run box17606_9_gram4_left_eq box17606_9_gram4_right_eq box17606_9_gram5_checked box17606_9_gram6_checked

def box17606_9_gram2 : Tree 12 := .split 0 0x0 0 5 (72551732516032) box17606_9_gram3 box17606_9_gram4
private theorem box17606_9_gram2_checked : box17606_9_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_9_gram2_run box17606_9_gram2_left_eq box17606_9_gram2_right_eq box17606_9_gram3_checked box17606_9_gram4_checked

private def box17606_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram1_right.bind (run row17606Orientation.signs 29 0xb154b054215021305120321050212150213051203210405150212150213032105021215021305120321050212130512032102130321021502130))).map Grid.toRows)
private def box17606_9_gram7_run0 : Option (Grid 12) := box17606_9_gram7_run0Rows.map Grid.ofRows
private theorem box17606_9_gram7_run0_eq : (box17606_9_gram1_right.bind (run row17606Orientation.signs 29 0xb154b054215021305120321050212150213051203210405150212150213032105021215021305120321050212130512032102130321021502130)) = box17606_9_gram7_run0 := by decide +kernel

private theorem box17606_9_gram7_run : box17606_9_gram1_right.bind (run row17606Orientation.signs 29 0xb154b054215021305120321050212150213051203210405150212150213032105021215021305120321050212130512032102130321021502130) = box17606_9_gram7_run0 :=
  box17606_9_gram7_run0_eq

private def box17606_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram7_run0 0 0 0 5 (80911338523088) false).map Grid.toRows)
private def box17606_9_gram7_left : Option (Grid 12) := box17606_9_gram7_leftRows.map Grid.ofRows
private theorem box17606_9_gram7_left_eq : splitChild? row17606Orientation.signs box17606_9_gram7_run0 0 0 0 5 (80911338523088) false = box17606_9_gram7_left := by decide +kernel

private def box17606_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram7_run0 0 0 0 5 (80911338523088) true).map Grid.toRows)
private def box17606_9_gram7_right : Option (Grid 12) := box17606_9_gram7_rightRows.map Grid.ofRows
private theorem box17606_9_gram7_right_eq : splitChild? row17606Orientation.signs box17606_9_gram7_run0 0 0 0 5 (80911338523088) true = box17606_9_gram7_right := by decide +kernel

private def box17606_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram7_left.bind (run row17606Orientation.signs 14 0xb08380727052b34282b1b2514251b051b32150212150213051203210))).map Grid.toRows)
private def box17606_9_gram8_run0 : Option (Grid 12) := box17606_9_gram8_run0Rows.map Grid.ofRows
private theorem box17606_9_gram8_run0_eq : (box17606_9_gram7_left.bind (run row17606Orientation.signs 14 0xb08380727052b34282b1b2514251b051b32150212150213051203210)) = box17606_9_gram8_run0 := by decide +kernel

private theorem box17606_9_gram8_run : box17606_9_gram7_left.bind (run row17606Orientation.signs 14 0xb08380727052b34282b1b2514251b051b32150212150213051203210) = box17606_9_gram8_run0 :=
  box17606_9_gram8_run0_eq

def box17606_9_gram8 : Tree 12 := .close 14 0xb08380727052b34282b1b2514251b051b32150212150213051203210
private theorem box17606_9_gram8_checked : box17606_9_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box17606_9_gram8_run (by decide +kernel)

private def box17606_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram7_right.bind (run row17606Orientation.signs 32 0xa154a143a562a652a1324321a690a2808270a287a087a895a3958095a8759853425385b182b14251852185908130512098538072853282b1213053207095b1545120321097a5a095956095402130321060524051a041946021505310))).map Grid.toRows)
private def box17606_9_gram9_run0 : Option (Grid 12) := box17606_9_gram9_run0Rows.map Grid.ofRows
private theorem box17606_9_gram9_run0_eq : (box17606_9_gram7_right.bind (run row17606Orientation.signs 32 0xa154a143a562a652a1324321a690a2808270a287a087a895a3958095a8759853425385b182b14251852185908130512098538072853282b1213053207095b1545120321097a5a095956095402130321060524051a041946021505310)) = box17606_9_gram9_run0 := by decide +kernel

private def box17606_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram9_run0.bind (run row17606Orientation.signs 14 0xa154a143a562a652a1324321a690a2808270a287a087a895a3958095))).map Grid.toRows)
private def box17606_9_gram9_run32 : Option (Grid 12) := box17606_9_gram9_run32Rows.map Grid.ofRows
private theorem box17606_9_gram9_run32_eq : (box17606_9_gram9_run0.bind (run row17606Orientation.signs 14 0xa154a143a562a652a1324321a690a2808270a287a087a895a3958095)) = box17606_9_gram9_run32 := by decide +kernel

private theorem box17606_9_gram9_run : box17606_9_gram7_right.bind (run row17606Orientation.signs 46 0xa154a143a562a652a1324321a690a2808270a287a087a895a3958095a8759853425385b182b14251852185908130512098538072853282b1213053207095b1545120321097a5a095956095402130321060524051a041946021505310) = box17606_9_gram9_run32 :=
  run_from_eq row17606Orientation.signs 32 14 0xa154a143a562a652a1324321a690a2808270a287a087a895a3958095a8759853425385b182b14251852185908130512098538072853282b1213053207095b1545120321097a5a095956095402130321060524051a041946021505310 box17606_9_gram9_run0_eq (box17606_9_gram9_run32_eq)

def box17606_9_gram9 : Tree 12 := .close 46 0xa154a143a562a652a1324321a690a2808270a287a087a895a3958095a8759853425385b182b14251852185908130512098538072853282b1213053207095b1545120321097a5a095956095402130321060524051a041946021505310
private theorem box17606_9_gram9_checked : box17606_9_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box17606_9_gram9_run (by decide +kernel)

def box17606_9_gram7 : Tree 12 := .split 29 0xb154b054215021305120321050212150213051203210405150212150213032105021215021305120321050212130512032102130321021502130 0 5 (80911338523088) box17606_9_gram8 box17606_9_gram9
private theorem box17606_9_gram7_checked : box17606_9_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_9_gram7_run box17606_9_gram7_left_eq box17606_9_gram7_right_eq box17606_9_gram8_checked box17606_9_gram9_checked

def box17606_9_gram1 : Tree 12 := .split 0 0x0 1 5 (117528569079968) box17606_9_gram2 box17606_9_gram7
theorem box17606_9_gram1_checked : box17606_9_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_9_gram1_run box17606_9_gram1_left_eq box17606_9_gram1_right_eq box17606_9_gram2_checked box17606_9_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
