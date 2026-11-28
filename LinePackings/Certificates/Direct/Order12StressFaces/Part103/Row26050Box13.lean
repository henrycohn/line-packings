module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box26050_13_start : Option (Grid 12) := box26050_13_startRows.map Grid.ofRows
private theorem box26050_13_start_eq : (some (angleStart row26050Pattern row26050Cuts (208590549928640, 208959985835573))) = box26050_13_start := by decide +kernel

private def box26050_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_start.bind (run row26050Orientation.signs 13 0x213032103271213032108493a093a853b4713271439021303210))).map Grid.toRows)
private def box26050_13_gram0_run0 : Option (Grid 12) := box26050_13_gram0_run0Rows.map Grid.ofRows
private theorem box26050_13_gram0_run0_eq : (box26050_13_start.bind (run row26050Orientation.signs 13 0x213032103271213032108493a093a853b4713271439021303210)) = box26050_13_gram0_run0 := by decide +kernel

private theorem box26050_13_gram0_run : box26050_13_start.bind (run row26050Orientation.signs 13 0x213032103271213032108493a093a853b4713271439021303210) = box26050_13_gram0_run0 :=
  box26050_13_gram0_run0_eq

private def box26050_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram0_run0 0 0 3 6 (-118321138968951) false).map Grid.toRows)
private def box26050_13_gram0_left : Option (Grid 12) := box26050_13_gram0_leftRows.map Grid.ofRows
private theorem box26050_13_gram0_left_eq : splitChild? row26050Orientation.signs box26050_13_gram0_run0 0 0 3 6 (-118321138968951) false = box26050_13_gram0_left := by decide +kernel

private def box26050_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram0_run0 0 0 3 6 (-118321138968951) true).map Grid.toRows)
private def box26050_13_gram0_right : Option (Grid 12) := box26050_13_gram0_rightRows.map Grid.ofRows
private theorem box26050_13_gram0_right_eq : splitChild? row26050Orientation.signs box26050_13_gram0_run0 0 0 3 6 (-118321138968951) true = box26050_13_gram0_right := by decide +kernel

private def box26050_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram0_left.bind (run row26050Orientation.signs 8 0x76316197719661939783768361738721))).map Grid.toRows)
private def box26050_13_gram1_run0 : Option (Grid 12) := box26050_13_gram1_run0Rows.map Grid.ofRows
private theorem box26050_13_gram1_run0_eq : (box26050_13_gram0_left.bind (run row26050Orientation.signs 8 0x76316197719661939783768361738721)) = box26050_13_gram1_run0 := by decide +kernel

private theorem box26050_13_gram1_run : box26050_13_gram0_left.bind (run row26050Orientation.signs 8 0x76316197719661939783768361738721) = box26050_13_gram1_run0 :=
  box26050_13_gram1_run0_eq

def box26050_13_gram1 : Tree 12 := .close 8 0x76316197719661939783768361738721
private theorem box26050_13_gram1_checked : box26050_13_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_13_gram1_run (by decide +kernel)

private def box26050_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram0_right.bind (run row26050Orientation.signs 32 0xb387872121303210a19470939783917380733271872121303210b9a797833271872121303210a974ba53b382b08282713271743021303210709397833271213032103271872121303210))).map Grid.toRows)
private def box26050_13_gram2_run0 : Option (Grid 12) := box26050_13_gram2_run0Rows.map Grid.ofRows
private theorem box26050_13_gram2_run0_eq : (box26050_13_gram0_right.bind (run row26050Orientation.signs 32 0xb387872121303210a19470939783917380733271872121303210b9a797833271872121303210a974ba53b382b08282713271743021303210709397833271213032103271872121303210)) = box26050_13_gram2_run0 := by decide +kernel

private def box26050_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram2_run0.bind (run row26050Orientation.signs 5 0xb387872121303210a194))).map Grid.toRows)
private def box26050_13_gram2_run32 : Option (Grid 12) := box26050_13_gram2_run32Rows.map Grid.ofRows
private theorem box26050_13_gram2_run32_eq : (box26050_13_gram2_run0.bind (run row26050Orientation.signs 5 0xb387872121303210a194)) = box26050_13_gram2_run32 := by decide +kernel

private theorem box26050_13_gram2_run : box26050_13_gram0_right.bind (run row26050Orientation.signs 37 0xb387872121303210a19470939783917380733271872121303210b9a797833271872121303210a974ba53b382b08282713271743021303210709397833271213032103271872121303210) = box26050_13_gram2_run32 :=
  run_from_eq row26050Orientation.signs 32 5 0xb387872121303210a19470939783917380733271872121303210b9a797833271872121303210a974ba53b382b08282713271743021303210709397833271213032103271872121303210 box26050_13_gram2_run0_eq (box26050_13_gram2_run32_eq)

private def box26050_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram2_run32 0 0 0 6 (78463819669356) false).map Grid.toRows)
private def box26050_13_gram2_left : Option (Grid 12) := box26050_13_gram2_leftRows.map Grid.ofRows
private theorem box26050_13_gram2_left_eq : splitChild? row26050Orientation.signs box26050_13_gram2_run32 0 0 0 6 (78463819669356) false = box26050_13_gram2_left := by decide +kernel

private def box26050_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram2_run32 0 0 0 6 (78463819669356) true).map Grid.toRows)
private def box26050_13_gram2_right : Option (Grid 12) := box26050_13_gram2_rightRows.map Grid.ofRows
private theorem box26050_13_gram2_right_eq : splitChild? row26050Orientation.signs box26050_13_gram2_run32 0 0 0 6 (78463819669356) true = box26050_13_gram2_right := by decide +kernel

private def box26050_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram2_left.bind (run row26050Orientation.signs 4 0x9876879076909860))).map Grid.toRows)
private def box26050_13_gram3_run0 : Option (Grid 12) := box26050_13_gram3_run0Rows.map Grid.ofRows
private theorem box26050_13_gram3_run0_eq : (box26050_13_gram2_left.bind (run row26050Orientation.signs 4 0x9876879076909860)) = box26050_13_gram3_run0 := by decide +kernel

private theorem box26050_13_gram3_run : box26050_13_gram2_left.bind (run row26050Orientation.signs 4 0x9876879076909860) = box26050_13_gram3_run0 :=
  box26050_13_gram3_run0_eq

def box26050_13_gram3 : Tree 12 := .close 4 0x9876879076909860
private theorem box26050_13_gram3_checked : box26050_13_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_13_gram3_run (by decide +kernel)

private theorem box26050_13_gram4_run : box26050_13_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_13_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_13_gram2_right

private def box26050_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram2_right 0 0 3 6 (-73001715535640) false).map Grid.toRows)
private def box26050_13_gram4_left : Option (Grid 12) := box26050_13_gram4_leftRows.map Grid.ofRows
private theorem box26050_13_gram4_left_eq : splitChild? row26050Orientation.signs box26050_13_gram2_right 0 0 3 6 (-73001715535640) false = box26050_13_gram4_left := by decide +kernel

private def box26050_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram2_right 0 0 3 6 (-73001715535640) true).map Grid.toRows)
private def box26050_13_gram4_right : Option (Grid 12) := box26050_13_gram4_rightRows.map Grid.ofRows
private theorem box26050_13_gram4_right_eq : splitChild? row26050Orientation.signs box26050_13_gram2_right 0 0 3 6 (-73001715535640) true = box26050_13_gram4_right := by decide +kernel

private def box26050_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram4_left.bind (run row26050Orientation.signs 8 0xb490b980a8b7b097b983ba53b3769863))).map Grid.toRows)
private def box26050_13_gram5_run0 : Option (Grid 12) := box26050_13_gram5_run0Rows.map Grid.ofRows
private theorem box26050_13_gram5_run0_eq : (box26050_13_gram4_left.bind (run row26050Orientation.signs 8 0xb490b980a8b7b097b983ba53b3769863)) = box26050_13_gram5_run0 := by decide +kernel

private theorem box26050_13_gram5_run : box26050_13_gram4_left.bind (run row26050Orientation.signs 8 0xb490b980a8b7b097b983ba53b3769863) = box26050_13_gram5_run0 :=
  box26050_13_gram5_run0_eq

private def box26050_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram5_run0 0 0 0 6 (103854583452870) false).map Grid.toRows)
private def box26050_13_gram5_left : Option (Grid 12) := box26050_13_gram5_leftRows.map Grid.ofRows
private theorem box26050_13_gram5_left_eq : splitChild? row26050Orientation.signs box26050_13_gram5_run0 0 0 0 6 (103854583452870) false = box26050_13_gram5_left := by decide +kernel

private def box26050_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram5_run0 0 0 0 6 (103854583452870) true).map Grid.toRows)
private def box26050_13_gram5_right : Option (Grid 12) := box26050_13_gram5_rightRows.map Grid.ofRows
private theorem box26050_13_gram5_right_eq : splitChild? row26050Orientation.signs box26050_13_gram5_run0 0 0 0 6 (103854583452870) true = box26050_13_gram5_right := by decide +kernel

private theorem box26050_13_gram6_run : box26050_13_gram5_left.bind (run row26050Orientation.signs 0 0x0) = box26050_13_gram5_left :=
  run_from_zero row26050Orientation.signs 0 box26050_13_gram5_left

private def box26050_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram5_left 0 0 3 6 (-95661427252296) false).map Grid.toRows)
private def box26050_13_gram6_left : Option (Grid 12) := box26050_13_gram6_leftRows.map Grid.ofRows
private theorem box26050_13_gram6_left_eq : splitChild? row26050Orientation.signs box26050_13_gram5_left 0 0 3 6 (-95661427252296) false = box26050_13_gram6_left := by decide +kernel

private def box26050_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_13_gram5_left 0 0 3 6 (-95661427252296) true).map Grid.toRows)
private def box26050_13_gram6_right : Option (Grid 12) := box26050_13_gram6_rightRows.map Grid.ofRows
private theorem box26050_13_gram6_right_eq : splitChild? row26050Orientation.signs box26050_13_gram5_left 0 0 3 6 (-95661427252296) true = box26050_13_gram6_right := by decide +kernel

private def box26050_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram6_left.bind (run row26050Orientation.signs 19 0x91a4a983a172a281a86182612160a8b7a6979186a19481936193a98397837683617398638763))).map Grid.toRows)
private def box26050_13_gram7_run0 : Option (Grid 12) := box26050_13_gram7_run0Rows.map Grid.ofRows
private theorem box26050_13_gram7_run0_eq : (box26050_13_gram6_left.bind (run row26050Orientation.signs 19 0x91a4a983a172a281a86182612160a8b7a6979186a19481936193a98397837683617398638763)) = box26050_13_gram7_run0 := by decide +kernel

private theorem box26050_13_gram7_run : box26050_13_gram6_left.bind (run row26050Orientation.signs 19 0x91a4a983a172a281a86182612160a8b7a6979186a19481936193a98397837683617398638763) = box26050_13_gram7_run0 :=
  box26050_13_gram7_run0_eq

def box26050_13_gram7 : Tree 12 := .close 19 0x91a4a983a172a281a86182612160a8b7a6979186a19481936193a98397837683617398638763
private theorem box26050_13_gram7_checked : box26050_13_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box26050_13_gram7_run (by decide +kernel)

private def box26050_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram6_right.bind (run row26050Orientation.signs 29 0x40b8b097b4a5ba3254a1a28140818490b980a8b7b9a7b097b387a194a974879381937093a9839783916374814081849061809860807398638763))).map Grid.toRows)
private def box26050_13_gram8_run0 : Option (Grid 12) := box26050_13_gram8_run0Rows.map Grid.ofRows
private theorem box26050_13_gram8_run0_eq : (box26050_13_gram6_right.bind (run row26050Orientation.signs 29 0x40b8b097b4a5ba3254a1a28140818490b980a8b7b9a7b097b387a194a974879381937093a9839783916374814081849061809860807398638763)) = box26050_13_gram8_run0 := by decide +kernel

private theorem box26050_13_gram8_run : box26050_13_gram6_right.bind (run row26050Orientation.signs 29 0x40b8b097b4a5ba3254a1a28140818490b980a8b7b9a7b097b387a194a974879381937093a9839783916374814081849061809860807398638763) = box26050_13_gram8_run0 :=
  box26050_13_gram8_run0_eq

def box26050_13_gram8 : Tree 12 := .close 29 0x40b8b097b4a5ba3254a1a28140818490b980a8b7b9a7b097b387a194a974879381937093a9839783916374814081849061809860807398638763
private theorem box26050_13_gram8_checked : box26050_13_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box26050_13_gram8_run (by decide +kernel)

def box26050_13_gram6 : Tree 12 := .split 0 0x0 3 6 (-95661427252296) box26050_13_gram7 box26050_13_gram8
private theorem box26050_13_gram6_checked : box26050_13_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box26050_13_gram6_run box26050_13_gram6_left_eq box26050_13_gram6_right_eq box26050_13_gram7_checked box26050_13_gram8_checked

private def box26050_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram5_right.bind (run row26050Orientation.signs 32 0x80a4a072a2814081a871872184b08490218082609840a130b097b4a5a184a084a8536082a072ba3254a1a2814081854184b021808260b940a8b7b097b4a5a194a9836082ba3254a1a2813271a890b980a194a084a9839173b082a890a084a0723210a8b7b9a7a297b097b38797838721b980928021808260a9746082a08184907490826098307063608280627062))).map Grid.toRows)
private def box26050_13_gram9_run0 : Option (Grid 12) := box26050_13_gram9_run0Rows.map Grid.ofRows
private theorem box26050_13_gram9_run0_eq : (box26050_13_gram5_right.bind (run row26050Orientation.signs 32 0x80a4a072a2814081a871872184b08490218082609840a130b097b4a5a184a084a8536082a072ba3254a1a2814081854184b021808260b940a8b7b097b4a5a194a9836082ba3254a1a2813271a890b980a194a084a9839173b082a890a084a0723210a8b7b9a7a297b097b38797838721b980928021808260a9746082a08184907490826098307063608280627062)) = box26050_13_gram9_run0 := by decide +kernel

private def box26050_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram9_run0.bind (run row26050Orientation.signs 32 0x80a4a072a2814081a871872184b08490218082609840a130b097b4a5a184a084a8536082a072ba3254a1a2814081854184b021808260b940a8b7b097b4a5a194a9836082ba3254a1a2813271a890))).map Grid.toRows)
private def box26050_13_gram9_run32 : Option (Grid 12) := box26050_13_gram9_run32Rows.map Grid.ofRows
private theorem box26050_13_gram9_run32_eq : (box26050_13_gram9_run0.bind (run row26050Orientation.signs 32 0x80a4a072a2814081a871872184b08490218082609840a130b097b4a5a184a084a8536082a072ba3254a1a2814081854184b021808260b940a8b7b097b4a5a194a9836082ba3254a1a2813271a890)) = box26050_13_gram9_run32 := by decide +kernel

private def box26050_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram9_run32.bind (run row26050Orientation.signs 7 0x80a4a072a2814081a871872184b0))).map Grid.toRows)
private def box26050_13_gram9_run64 : Option (Grid 12) := box26050_13_gram9_run64Rows.map Grid.ofRows
private theorem box26050_13_gram9_run64_eq : (box26050_13_gram9_run32.bind (run row26050Orientation.signs 7 0x80a4a072a2814081a871872184b0)) = box26050_13_gram9_run64 := by decide +kernel

private theorem box26050_13_gram9_run : box26050_13_gram5_right.bind (run row26050Orientation.signs 71 0x80a4a072a2814081a871872184b08490218082609840a130b097b4a5a184a084a8536082a072ba3254a1a2814081854184b021808260b940a8b7b097b4a5a194a9836082ba3254a1a2813271a890b980a194a084a9839173b082a890a084a0723210a8b7b9a7a297b097b38797838721b980928021808260a9746082a08184907490826098307063608280627062) = box26050_13_gram9_run64 :=
  run_from_eq row26050Orientation.signs 32 39 0x80a4a072a2814081a871872184b08490218082609840a130b097b4a5a184a084a8536082a072ba3254a1a2814081854184b021808260b940a8b7b097b4a5a194a9836082ba3254a1a2813271a890b980a194a084a9839173b082a890a084a0723210a8b7b9a7a297b097b38797838721b980928021808260a9746082a08184907490826098307063608280627062 box26050_13_gram9_run0_eq (run_from_eq row26050Orientation.signs 32 7 0x80a4a072a2814081a871872184b08490218082609840a130b097b4a5a184a084a8536082a072ba3254a1a2814081854184b021808260b940a8b7b097b4a5a194a9836082ba3254a1a2813271a890 box26050_13_gram9_run32_eq (box26050_13_gram9_run64_eq))

def box26050_13_gram9 : Tree 12 := .close 71 0x80a4a072a2814081a871872184b08490218082609840a130b097b4a5a184a084a8536082a072ba3254a1a2814081854184b021808260b940a8b7b097b4a5a194a9836082ba3254a1a2813271a890b980a194a084a9839173b082a890a084a0723210a8b7b9a7a297b097b38797838721b980928021808260a9746082a08184907490826098307063608280627062
private theorem box26050_13_gram9_checked : box26050_13_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box26050_13_gram9_run (by decide +kernel)

def box26050_13_gram5 : Tree 12 := .split 8 0xb490b980a8b7b097b983ba53b3769863 0 6 (103854583452870) box26050_13_gram6 box26050_13_gram9
private theorem box26050_13_gram5_checked : box26050_13_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_13_gram5_run box26050_13_gram5_left_eq box26050_13_gram5_right_eq box26050_13_gram6_checked box26050_13_gram9_checked

private def box26050_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram4_right.bind (run row26050Orientation.signs 32 0x706370a260a276a1a081a871a671a271a631a621a2802180a8b7a69782969286a184a084a97497837483817361738073986387637163a072ba327481408176218490438092806398a8b7a297b3878296617380739863876340818490928063989276768361839863))).map Grid.toRows)
private def box26050_13_gram10_run0 : Option (Grid 12) := box26050_13_gram10_run0Rows.map Grid.ofRows
private theorem box26050_13_gram10_run0_eq : (box26050_13_gram4_right.bind (run row26050Orientation.signs 32 0x706370a260a276a1a081a871a671a271a631a621a2802180a8b7a69782969286a184a084a97497837483817361738073986387637163a072ba327481408176218490438092806398a8b7a297b3878296617380739863876340818490928063989276768361839863)) = box26050_13_gram10_run0 := by decide +kernel

private def box26050_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_13_gram10_run0.bind (run row26050Orientation.signs 20 0x706370a260a276a1a081a871a671a271a631a621a2802180a8b7a69782969286a184a084a9749783))).map Grid.toRows)
private def box26050_13_gram10_run32 : Option (Grid 12) := box26050_13_gram10_run32Rows.map Grid.ofRows
private theorem box26050_13_gram10_run32_eq : (box26050_13_gram10_run0.bind (run row26050Orientation.signs 20 0x706370a260a276a1a081a871a671a271a631a621a2802180a8b7a69782969286a184a084a9749783)) = box26050_13_gram10_run32 := by decide +kernel

private theorem box26050_13_gram10_run : box26050_13_gram4_right.bind (run row26050Orientation.signs 52 0x706370a260a276a1a081a871a671a271a631a621a2802180a8b7a69782969286a184a084a97497837483817361738073986387637163a072ba327481408176218490438092806398a8b7a297b3878296617380739863876340818490928063989276768361839863) = box26050_13_gram10_run32 :=
  run_from_eq row26050Orientation.signs 32 20 0x706370a260a276a1a081a871a671a271a631a621a2802180a8b7a69782969286a184a084a97497837483817361738073986387637163a072ba327481408176218490438092806398a8b7a297b3878296617380739863876340818490928063989276768361839863 box26050_13_gram10_run0_eq (box26050_13_gram10_run32_eq)

def box26050_13_gram10 : Tree 12 := .close 52 0x706370a260a276a1a081a871a671a271a631a621a2802180a8b7a69782969286a184a084a97497837483817361738073986387637163a072ba327481408176218490438092806398a8b7a297b3878296617380739863876340818490928063989276768361839863
private theorem box26050_13_gram10_checked : box26050_13_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_13_gram10_run (by decide +kernel)

def box26050_13_gram4 : Tree 12 := .split 0 0x0 3 6 (-73001715535640) box26050_13_gram5 box26050_13_gram10
private theorem box26050_13_gram4_checked : box26050_13_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_13_gram4_run box26050_13_gram4_left_eq box26050_13_gram4_right_eq box26050_13_gram5_checked box26050_13_gram10_checked

def box26050_13_gram2 : Tree 12 := .split 37 0xb387872121303210a19470939783917380733271872121303210b9a797833271872121303210a974ba53b382b08282713271743021303210709397833271213032103271872121303210 0 6 (78463819669356) box26050_13_gram3 box26050_13_gram4
private theorem box26050_13_gram2_checked : box26050_13_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_13_gram2_run box26050_13_gram2_left_eq box26050_13_gram2_right_eq box26050_13_gram3_checked box26050_13_gram4_checked

def box26050_13_gram0 : Tree 12 := .split 13 0x213032103271213032108493a093a853b4713271439021303210 3 6 (-118321138968951) box26050_13_gram1 box26050_13_gram2
private theorem box26050_13_gram0_checked : box26050_13_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_13_start = true :=
  Tree.checkToFrom_split_eq box26050_13_gram0_run box26050_13_gram0_left_eq box26050_13_gram0_right_eq box26050_13_gram1_checked box26050_13_gram2_checked

def box26050_13 : CoherenceTree 12 := .box box26050_13_gram0

theorem box26050_13_checked : box26050_13.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26050_13_gram0)
    box26050_13_start_eq box26050_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
