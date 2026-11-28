module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27020_9_start : Option (Grid 12) := box27020_9_startRows.map Grid.ofRows
private theorem box27020_9_start_eq : (some (angleStart row27020Pattern row27020Cuts (207112806300908, 207482242207841))) = box27020_9_start := by decide +kernel

private def box27020_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_start.bind (run row27020Orientation.signs 23 0x5410934150212150b4957495504150212150541096a75491a7815041502121507395b195719592759154a1525491))).map Grid.toRows)
private def box27020_9_gram0_run0 : Option (Grid 12) := box27020_9_gram0_run0Rows.map Grid.ofRows
private theorem box27020_9_gram0_run0_eq : (box27020_9_start.bind (run row27020Orientation.signs 23 0x5410934150212150b4957495504150212150541096a75491a7815041502121507395b195719592759154a1525491)) = box27020_9_gram0_run0 := by decide +kernel

private theorem box27020_9_gram0_run : box27020_9_start.bind (run row27020Orientation.signs 23 0x5410934150212150b4957495504150212150541096a75491a7815041502121507395b195719592759154a1525491) = box27020_9_gram0_run0 :=
  box27020_9_gram0_run0_eq

private def box27020_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram0_run0 0 0 1 7 (-115091502268592) false).map Grid.toRows)
private def box27020_9_gram0_left : Option (Grid 12) := box27020_9_gram0_leftRows.map Grid.ofRows
private theorem box27020_9_gram0_left_eq : splitChild? row27020Orientation.signs box27020_9_gram0_run0 0 0 1 7 (-115091502268592) false = box27020_9_gram0_left := by decide +kernel

private def box27020_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram0_run0 0 0 1 7 (-115091502268592) true).map Grid.toRows)
private def box27020_9_gram0_right : Option (Grid 12) := box27020_9_gram0_rightRows.map Grid.ofRows
private theorem box27020_9_gram0_right_eq : splitChild? row27020Orientation.signs box27020_9_gram0_run0 0 0 1 7 (-115091502268592) true = box27020_9_gram0_right := by decide +kernel

private def box27020_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram0_left.bind (run row27020Orientation.signs 15 0x319491a29352213092b6a175925396a7a287b28671a5a781827132713210))).map Grid.toRows)
private def box27020_9_gram1_run0 : Option (Grid 12) := box27020_9_gram1_run0Rows.map Grid.ofRows
private theorem box27020_9_gram1_run0_eq : (box27020_9_gram0_left.bind (run row27020Orientation.signs 15 0x319491a29352213092b6a175925396a7a287b28671a5a781827132713210)) = box27020_9_gram1_run0 := by decide +kernel

private theorem box27020_9_gram1_run : box27020_9_gram0_left.bind (run row27020Orientation.signs 15 0x319491a29352213092b6a175925396a7a287b28671a5a781827132713210) = box27020_9_gram1_run0 :=
  box27020_9_gram1_run0_eq

def box27020_9_gram1 : Tree 12 := .close 15 0x319491a29352213092b6a175925396a7a287b28671a5a781827132713210
private theorem box27020_9_gram1_checked : box27020_9_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_9_gram1_run (by decide +kernel)

private def box27020_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram0_right.bind (run row27020Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27020_9_gram2_run0 : Option (Grid 12) := box27020_9_gram2_run0Rows.map Grid.ofRows
private theorem box27020_9_gram2_run0_eq : (box27020_9_gram0_right.bind (run row27020Orientation.signs 1 0x3210)) = box27020_9_gram2_run0 := by decide +kernel

private theorem box27020_9_gram2_run : box27020_9_gram0_right.bind (run row27020Orientation.signs 1 0x3210) = box27020_9_gram2_run0 :=
  box27020_9_gram2_run0_eq

private def box27020_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram2_run0 0 0 3 7 (99105104960547) false).map Grid.toRows)
private def box27020_9_gram2_left : Option (Grid 12) := box27020_9_gram2_leftRows.map Grid.ofRows
private theorem box27020_9_gram2_left_eq : splitChild? row27020Orientation.signs box27020_9_gram2_run0 0 0 3 7 (99105104960547) false = box27020_9_gram2_left := by decide +kernel

private def box27020_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram2_run0 0 0 3 7 (99105104960547) true).map Grid.toRows)
private def box27020_9_gram2_right : Option (Grid 12) := box27020_9_gram2_rightRows.map Grid.ofRows
private theorem box27020_9_gram2_right_eq : splitChild? row27020Orientation.signs box27020_9_gram2_run0 0 0 3 7 (99105104960547) true = box27020_9_gram2_right := by decide +kernel

private def box27020_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_9_gram3_run0 : Option (Grid 12) := box27020_9_gram3_run0Rows.map Grid.ofRows
private theorem box27020_9_gram3_run0_eq : (box27020_9_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_9_gram3_run0 := by decide +kernel

private theorem box27020_9_gram3_run : box27020_9_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_9_gram3_run0 :=
  box27020_9_gram3_run0_eq

private def box27020_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram3_run0 0 0 1 7 (-71543891053934) false).map Grid.toRows)
private def box27020_9_gram3_left : Option (Grid 12) := box27020_9_gram3_leftRows.map Grid.ofRows
private theorem box27020_9_gram3_left_eq : splitChild? row27020Orientation.signs box27020_9_gram3_run0 0 0 1 7 (-71543891053934) false = box27020_9_gram3_left := by decide +kernel

private def box27020_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram3_run0 0 0 1 7 (-71543891053934) true).map Grid.toRows)
private def box27020_9_gram3_right : Option (Grid 12) := box27020_9_gram3_rightRows.map Grid.ofRows
private theorem box27020_9_gram3_right_eq : splitChild? row27020Orientation.signs box27020_9_gram3_run0 0 0 1 7 (-71543891053934) true = box27020_9_gram3_right := by decide +kernel

private def box27020_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451))).map Grid.toRows)
private def box27020_9_gram4_run0 : Option (Grid 12) := box27020_9_gram4_run0Rows.map Grid.ofRows
private theorem box27020_9_gram4_run0_eq : (box27020_9_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451)) = box27020_9_gram4_run0 := by decide +kernel

private theorem box27020_9_gram4_run : box27020_9_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451) = box27020_9_gram4_run0 :=
  box27020_9_gram4_run0_eq

private def box27020_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram4_run0 0 0 3 7 (61211255911230) false).map Grid.toRows)
private def box27020_9_gram4_left : Option (Grid 12) := box27020_9_gram4_leftRows.map Grid.ofRows
private theorem box27020_9_gram4_left_eq : splitChild? row27020Orientation.signs box27020_9_gram4_run0 0 0 3 7 (61211255911230) false = box27020_9_gram4_left := by decide +kernel

private def box27020_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram4_run0 0 0 3 7 (61211255911230) true).map Grid.toRows)
private def box27020_9_gram4_right : Option (Grid 12) := box27020_9_gram4_rightRows.map Grid.ofRows
private theorem box27020_9_gram4_right_eq : splitChild? row27020Orientation.signs box27020_9_gram4_run0 0 0 3 7 (61211255911230) true = box27020_9_gram4_right := by decide +kernel

private def box27020_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_9_gram5_run0 : Option (Grid 12) := box27020_9_gram5_run0Rows.map Grid.ofRows
private theorem box27020_9_gram5_run0_eq : (box27020_9_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_9_gram5_run0 := by decide +kernel

private theorem box27020_9_gram5_run : box27020_9_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_9_gram5_run0 :=
  box27020_9_gram5_run0_eq

private def box27020_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram5_run0 0 0 1 7 (-93317696661263) false).map Grid.toRows)
private def box27020_9_gram5_left : Option (Grid 12) := box27020_9_gram5_leftRows.map Grid.ofRows
private theorem box27020_9_gram5_left_eq : splitChild? row27020Orientation.signs box27020_9_gram5_run0 0 0 1 7 (-93317696661263) false = box27020_9_gram5_left := by decide +kernel

private def box27020_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram5_run0 0 0 1 7 (-93317696661263) true).map Grid.toRows)
private def box27020_9_gram5_right : Option (Grid 12) := box27020_9_gram5_rightRows.map Grid.ofRows
private theorem box27020_9_gram5_right_eq : splitChild? row27020Orientation.signs box27020_9_gram5_run0 0 0 1 7 (-93317696661263) true = box27020_9_gram5_right := by decide +kernel

private def box27020_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram5_left.bind (run row27020Orientation.signs 32 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b37293522130321032b7b59792b6b3949753b453b253b372935242315021213032b792b6b394b453b2539352b59792b6b3949753b453b25393524210b59792b6b3949753b453b253b39493529341321092b69154b2532150b597b39497539352b471504192a6b1745491b471934196a7a287b187b1749154a78154715371827174317031))).map Grid.toRows)
private def box27020_9_gram6_run0 : Option (Grid 12) := box27020_9_gram6_run0Rows.map Grid.ofRows
private theorem box27020_9_gram6_run0_eq : (box27020_9_gram5_left.bind (run row27020Orientation.signs 32 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b37293522130321032b7b59792b6b3949753b453b253b372935242315021213032b792b6b394b453b2539352b59792b6b3949753b453b25393524210b59792b6b3949753b453b253b39493529341321092b69154b2532150b597b39497539352b471504192a6b1745491b471934196a7a287b187b1749154a78154715371827174317031)) = box27020_9_gram6_run0 := by decide +kernel

private def box27020_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram6_run0.bind (run row27020Orientation.signs 32 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b37293522130321032b7b59792b6b3949753b453b253b372935242315021213032b792b6b394b453b2539352b59792b6b3949753b453b25393524210b59792b6b3949753))).map Grid.toRows)
private def box27020_9_gram6_run32 : Option (Grid 12) := box27020_9_gram6_run32Rows.map Grid.ofRows
private theorem box27020_9_gram6_run32_eq : (box27020_9_gram6_run0.bind (run row27020Orientation.signs 32 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b37293522130321032b7b59792b6b3949753b453b253b372935242315021213032b792b6b394b453b2539352b59792b6b3949753b453b25393524210b59792b6b3949753)) = box27020_9_gram6_run32 := by decide +kernel

private def box27020_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram6_run32.bind (run row27020Orientation.signs 19 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b3729352))).map Grid.toRows)
private def box27020_9_gram6_run64 : Option (Grid 12) := box27020_9_gram6_run64Rows.map Grid.ofRows
private theorem box27020_9_gram6_run64_eq : (box27020_9_gram6_run32.bind (run row27020Orientation.signs 19 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b3729352)) = box27020_9_gram6_run64 := by decide +kernel

private theorem box27020_9_gram6_run : box27020_9_gram5_left.bind (run row27020Orientation.signs 83 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b37293522130321032b7b59792b6b3949753b453b253b372935242315021213032b792b6b394b453b2539352b59792b6b3949753b453b25393524210b59792b6b3949753b453b253b39493529341321092b69154b2532150b597b39497539352b471504192a6b1745491b471934196a7a287b187b1749154a78154715371827174317031) = box27020_9_gram6_run64 :=
  run_from_eq row27020Orientation.signs 32 51 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b37293522130321032b7b59792b6b3949753b453b253b372935242315021213032b792b6b394b453b2539352b59792b6b3949753b453b25393524210b59792b6b3949753b453b253b39493529341321092b69154b2532150b597b39497539352b471504192a6b1745491b471934196a7a287b187b1749154a78154715371827174317031 box27020_9_gram6_run0_eq (run_from_eq row27020Orientation.signs 32 19 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b37293522130321032b7b59792b6b3949753b453b253b372935242315021213032b792b6b394b453b2539352b59792b6b3949753b453b25393524210b59792b6b3949753 box27020_9_gram6_run32_eq (box27020_9_gram6_run64_eq))

def box27020_9_gram6 : Tree 12 := .close 83 0xb053b043b472b372b07270327421732142302130321042b732b7b394b273b453b253b37293522130321032b7b59792b6b3949753b453b253b372935242315021213032b792b6b394b453b2539352b59792b6b3949753b453b25393524210b59792b6b3949753b453b253b39493529341321092b69154b2532150b597b39497539352b471504192a6b1745491b471934196a7a287b187b1749154a78154715371827174317031
private theorem box27020_9_gram6_checked : box27020_9_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_9_gram6_run (by decide +kernel)

private def box27020_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram5_right.bind (run row27020Orientation.signs 21 0x54b0b450b540b597b054b072b2819751b05197415041b597b1749174b471547197517451974174317031))).map Grid.toRows)
private def box27020_9_gram7_run0 : Option (Grid 12) := box27020_9_gram7_run0Rows.map Grid.ofRows
private theorem box27020_9_gram7_run0_eq : (box27020_9_gram5_right.bind (run row27020Orientation.signs 21 0x54b0b450b540b597b054b072b2819751b05197415041b597b1749174b471547197517451974174317031)) = box27020_9_gram7_run0 := by decide +kernel

private theorem box27020_9_gram7_run : box27020_9_gram5_right.bind (run row27020Orientation.signs 21 0x54b0b450b540b597b054b072b2819751b05197415041b597b1749174b471547197517451974174317031) = box27020_9_gram7_run0 :=
  box27020_9_gram7_run0_eq

def box27020_9_gram7 : Tree 12 := .close 21 0x54b0b450b540b597b054b072b2819751b05197415041b597b1749174b471547197517451974174317031
private theorem box27020_9_gram7_checked : box27020_9_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_9_gram7_run (by decide +kernel)

def box27020_9_gram5 : Tree 12 := .split 1 0xb387 1 7 (-93317696661263) box27020_9_gram6 box27020_9_gram7
private theorem box27020_9_gram5_checked : box27020_9_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_9_gram5_run box27020_9_gram5_left_eq box27020_9_gram5_right_eq box27020_9_gram6_checked box27020_9_gram7_checked

private def box27020_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram4_right.bind (run row27020Orientation.signs 4 0xb253b375b5979753))).map Grid.toRows)
private def box27020_9_gram8_run0 : Option (Grid 12) := box27020_9_gram8_run0Rows.map Grid.ofRows
private theorem box27020_9_gram8_run0_eq : (box27020_9_gram4_right.bind (run row27020Orientation.signs 4 0xb253b375b5979753)) = box27020_9_gram8_run0 := by decide +kernel

private theorem box27020_9_gram8_run : box27020_9_gram4_right.bind (run row27020Orientation.signs 4 0xb253b375b5979753) = box27020_9_gram8_run0 :=
  box27020_9_gram8_run0_eq

private def box27020_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram8_run0 0 0 1 7 (-93317696661263) false).map Grid.toRows)
private def box27020_9_gram8_left : Option (Grid 12) := box27020_9_gram8_leftRows.map Grid.ofRows
private theorem box27020_9_gram8_left_eq : splitChild? row27020Orientation.signs box27020_9_gram8_run0 0 0 1 7 (-93317696661263) false = box27020_9_gram8_left := by decide +kernel

private def box27020_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram8_run0 0 0 1 7 (-93317696661263) true).map Grid.toRows)
private def box27020_9_gram8_right : Option (Grid 12) := box27020_9_gram8_rightRows.map Grid.ofRows
private theorem box27020_9_gram8_right_eq : splitChild? row27020Orientation.signs box27020_9_gram8_run0 0 0 1 7 (-93317696661263) true = box27020_9_gram8_right := by decide +kernel

private def box27020_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram8_left.bind (run row27020Orientation.signs 32 0x319493729271213032b792b6b3949753b453b25392539143b352935293413210b59792b6b495b394b5739753b2539143b352935221305410321092b6b253b3729341504150212130321096a791542173a7815471327174517431))).map Grid.toRows)
private def box27020_9_gram9_run0 : Option (Grid 12) := box27020_9_gram9_run0Rows.map Grid.ofRows
private theorem box27020_9_gram9_run0_eq : (box27020_9_gram8_left.bind (run row27020Orientation.signs 32 0x319493729271213032b792b6b3949753b453b25392539143b352935293413210b59792b6b495b394b5739753b2539143b352935221305410321092b6b253b3729341504150212130321096a791542173a7815471327174517431)) = box27020_9_gram9_run0 := by decide +kernel

private def box27020_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram9_run0.bind (run row27020Orientation.signs 13 0x319493729271213032b792b6b3949753b453b25392539143b352))).map Grid.toRows)
private def box27020_9_gram9_run32 : Option (Grid 12) := box27020_9_gram9_run32Rows.map Grid.ofRows
private theorem box27020_9_gram9_run32_eq : (box27020_9_gram9_run0.bind (run row27020Orientation.signs 13 0x319493729271213032b792b6b3949753b453b25392539143b352)) = box27020_9_gram9_run32 := by decide +kernel

private theorem box27020_9_gram9_run : box27020_9_gram8_left.bind (run row27020Orientation.signs 45 0x319493729271213032b792b6b3949753b453b25392539143b352935293413210b59792b6b495b394b5739753b2539143b352935221305410321092b6b253b3729341504150212130321096a791542173a7815471327174517431) = box27020_9_gram9_run32 :=
  run_from_eq row27020Orientation.signs 32 13 0x319493729271213032b792b6b3949753b453b25392539143b352935293413210b59792b6b495b394b5739753b2539143b352935221305410321092b6b253b3729341504150212130321096a791542173a7815471327174517431 box27020_9_gram9_run0_eq (box27020_9_gram9_run32_eq)

def box27020_9_gram9 : Tree 12 := .close 45 0x319493729271213032b792b6b3949753b453b25392539143b352935293413210b59792b6b495b394b5739753b2539143b352935221305410321092b6b253b3729341504150212130321096a791542173a7815471327174517431
private theorem box27020_9_gram9_checked : box27020_9_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27020_9_gram9_run (by decide +kernel)

private theorem box27020_9_gram10_run : box27020_9_gram8_right.bind (run row27020Orientation.signs 0 0x0) = box27020_9_gram8_right :=
  run_from_zero row27020Orientation.signs 0 box27020_9_gram8_right

private def box27020_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram8_right 0 0 3 7 (80158180435888) false).map Grid.toRows)
private def box27020_9_gram10_left : Option (Grid 12) := box27020_9_gram10_leftRows.map Grid.ofRows
private theorem box27020_9_gram10_left_eq : splitChild? row27020Orientation.signs box27020_9_gram8_right 0 0 3 7 (80158180435888) false = box27020_9_gram10_left := by decide +kernel

private def box27020_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram8_right 0 0 3 7 (80158180435888) true).map Grid.toRows)
private def box27020_9_gram10_right : Option (Grid 12) := box27020_9_gram10_rightRows.map Grid.ofRows
private theorem box27020_9_gram10_right_eq : splitChild? row27020Orientation.signs box27020_9_gram8_right 0 0 3 7 (80158180435888) true = box27020_9_gram10_right := by decide +kernel

private def box27020_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram10_left.bind (run row27020Orientation.signs 25 0x312032b721b7b354b253b450b540b394b573b072b35293525491b05193415041b38792b6b1749174b2535471537174317031))).map Grid.toRows)
private def box27020_9_gram11_run0 : Option (Grid 12) := box27020_9_gram11_run0Rows.map Grid.ofRows
private theorem box27020_9_gram11_run0_eq : (box27020_9_gram10_left.bind (run row27020Orientation.signs 25 0x312032b721b7b354b253b450b540b394b573b072b35293525491b05193415041b38792b6b1749174b2535471537174317031)) = box27020_9_gram11_run0 := by decide +kernel

private theorem box27020_9_gram11_run : box27020_9_gram10_left.bind (run row27020Orientation.signs 25 0x312032b721b7b354b253b450b540b394b573b072b35293525491b05193415041b38792b6b1749174b2535471537174317031) = box27020_9_gram11_run0 :=
  box27020_9_gram11_run0_eq

def box27020_9_gram11 : Tree 12 := .close 25 0x312032b721b7b354b253b450b540b394b573b072b35293525491b05193415041b38792b6b1749174b2535471537174317031
private theorem box27020_9_gram11_checked : box27020_9_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_9_gram11_run (by decide +kernel)

private def box27020_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram10_right.bind (run row27020Orientation.signs 32 0x914393729172934197212130321032b792b696b532b5b3949174b5739753b4539253b3529352934121303210b59792b691749753b253b3729352213092b6b375537132717431))).map Grid.toRows)
private def box27020_9_gram12_run0 : Option (Grid 12) := box27020_9_gram12_run0Rows.map Grid.ofRows
private theorem box27020_9_gram12_run0_eq : (box27020_9_gram10_right.bind (run row27020Orientation.signs 32 0x914393729172934197212130321032b792b696b532b5b3949174b5739753b4539253b3529352934121303210b59792b691749753b253b3729352213092b6b375537132717431)) = box27020_9_gram12_run0 := by decide +kernel

private def box27020_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram12_run0.bind (run row27020Orientation.signs 3 0x914393729172))).map Grid.toRows)
private def box27020_9_gram12_run32 : Option (Grid 12) := box27020_9_gram12_run32Rows.map Grid.ofRows
private theorem box27020_9_gram12_run32_eq : (box27020_9_gram12_run0.bind (run row27020Orientation.signs 3 0x914393729172)) = box27020_9_gram12_run32 := by decide +kernel

private theorem box27020_9_gram12_run : box27020_9_gram10_right.bind (run row27020Orientation.signs 35 0x914393729172934197212130321032b792b696b532b5b3949174b5739753b4539253b3529352934121303210b59792b691749753b253b3729352213092b6b375537132717431) = box27020_9_gram12_run32 :=
  run_from_eq row27020Orientation.signs 32 3 0x914393729172934197212130321032b792b696b532b5b3949174b5739753b4539253b3529352934121303210b59792b691749753b253b3729352213092b6b375537132717431 box27020_9_gram12_run0_eq (box27020_9_gram12_run32_eq)

def box27020_9_gram12 : Tree 12 := .close 35 0x914393729172934197212130321032b792b696b532b5b3949174b5739753b4539253b3529352934121303210b59792b691749753b253b3729352213092b6b375537132717431
private theorem box27020_9_gram12_checked : box27020_9_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27020_9_gram12_run (by decide +kernel)

def box27020_9_gram10 : Tree 12 := .split 0 0x0 3 7 (80158180435888) box27020_9_gram11 box27020_9_gram12
private theorem box27020_9_gram10_checked : box27020_9_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27020_9_gram10_run box27020_9_gram10_left_eq box27020_9_gram10_right_eq box27020_9_gram11_checked box27020_9_gram12_checked

def box27020_9_gram8 : Tree 12 := .split 4 0xb253b375b5979753 1 7 (-93317696661263) box27020_9_gram9 box27020_9_gram10
private theorem box27020_9_gram8_checked : box27020_9_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_9_gram8_run box27020_9_gram8_left_eq box27020_9_gram8_right_eq box27020_9_gram9_checked box27020_9_gram10_checked

def box27020_9_gram4 : Tree 12 := .split 5 0x96a7b187a78182717451 3 7 (61211255911230) box27020_9_gram5 box27020_9_gram8
private theorem box27020_9_gram4_checked : box27020_9_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_9_gram4_run box27020_9_gram4_left_eq box27020_9_gram4_right_eq box27020_9_gram5_checked box27020_9_gram8_checked

private def box27020_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram3_right.bind (run row27020Orientation.signs 32 0xb0949074b054b472b072907270427032927132414231903170319721932150212130321021b7b19491743254b45392534253b3527341423121304210321042b732b5b175b394b253b372745193415341b4502150b59792b6b075b3949174b253b0725491937197519341534150417031b3949174b253547173417431b495749573415410705274515041b597b39454919371975193419175))).map Grid.toRows)
private def box27020_9_gram13_run0 : Option (Grid 12) := box27020_9_gram13_run0Rows.map Grid.ofRows
private theorem box27020_9_gram13_run0_eq : (box27020_9_gram3_right.bind (run row27020Orientation.signs 32 0xb0949074b054b472b072907270427032927132414231903170319721932150212130321021b7b19491743254b45392534253b3527341423121304210321042b732b5b175b394b253b372745193415341b4502150b59792b6b075b3949174b253b0725491937197519341534150417031b3949174b253547173417431b495749573415410705274515041b597b39454919371975193419175)) = box27020_9_gram13_run0 := by decide +kernel

private def box27020_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram13_run0.bind (run row27020Orientation.signs 32 0xb0949074b054b472b072907270427032927132414231903170319721932150212130321021b7b19491743254b45392534253b3527341423121304210321042b732b5b175b394b253b372745193415341b4502150b59792b6))).map Grid.toRows)
private def box27020_9_gram13_run32 : Option (Grid 12) := box27020_9_gram13_run32Rows.map Grid.ofRows
private theorem box27020_9_gram13_run32_eq : (box27020_9_gram13_run0.bind (run row27020Orientation.signs 32 0xb0949074b054b472b072907270427032927132414231903170319721932150212130321021b7b19491743254b45392534253b3527341423121304210321042b732b5b175b394b253b372745193415341b4502150b59792b6)) = box27020_9_gram13_run32 := by decide +kernel

private def box27020_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram13_run32.bind (run row27020Orientation.signs 12 0xb0949074b054b472b0729072704270329271324142319031))).map Grid.toRows)
private def box27020_9_gram13_run64 : Option (Grid 12) := box27020_9_gram13_run64Rows.map Grid.ofRows
private theorem box27020_9_gram13_run64_eq : (box27020_9_gram13_run32.bind (run row27020Orientation.signs 12 0xb0949074b054b472b0729072704270329271324142319031)) = box27020_9_gram13_run64 := by decide +kernel

private theorem box27020_9_gram13_run : box27020_9_gram3_right.bind (run row27020Orientation.signs 76 0xb0949074b054b472b072907270427032927132414231903170319721932150212130321021b7b19491743254b45392534253b3527341423121304210321042b732b5b175b394b253b372745193415341b4502150b59792b6b075b3949174b253b0725491937197519341534150417031b3949174b253547173417431b495749573415410705274515041b597b39454919371975193419175) = box27020_9_gram13_run64 :=
  run_from_eq row27020Orientation.signs 32 44 0xb0949074b054b472b072907270427032927132414231903170319721932150212130321021b7b19491743254b45392534253b3527341423121304210321042b732b5b175b394b253b372745193415341b4502150b59792b6b075b3949174b253b0725491937197519341534150417031b3949174b253547173417431b495749573415410705274515041b597b39454919371975193419175 box27020_9_gram13_run0_eq (run_from_eq row27020Orientation.signs 32 12 0xb0949074b054b472b072907270427032927132414231903170319721932150212130321021b7b19491743254b45392534253b3527341423121304210321042b732b5b175b394b253b372745193415341b4502150b59792b6 box27020_9_gram13_run32_eq (box27020_9_gram13_run64_eq))

def box27020_9_gram13 : Tree 12 := .close 76 0xb0949074b054b472b072907270427032927132414231903170319721932150212130321021b7b19491743254b45392534253b3527341423121304210321042b732b5b175b394b253b372745193415341b4502150b59792b6b075b3949174b253b0725491937197519341534150417031b3949174b253547173417431b495749573415410705274515041b597b39454919371975193419175
private theorem box27020_9_gram13_checked : box27020_9_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27020_9_gram13_run (by decide +kernel)

def box27020_9_gram3 : Tree 12 := .split 1 0xb387 1 7 (-71543891053934) box27020_9_gram4 box27020_9_gram13
private theorem box27020_9_gram3_checked : box27020_9_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_9_gram3_run box27020_9_gram3_left_eq box27020_9_gram3_right_eq box27020_9_gram4_checked box27020_9_gram13_checked

private def box27020_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_9_gram14_run0 : Option (Grid 12) := box27020_9_gram14_run0Rows.map Grid.ofRows
private theorem box27020_9_gram14_run0_eq : (box27020_9_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_9_gram14_run0 := by decide +kernel

private theorem box27020_9_gram14_run : box27020_9_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_9_gram14_run0 :=
  box27020_9_gram14_run0_eq

private def box27020_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram14_run0 0 0 1 7 (-71543891053934) false).map Grid.toRows)
private def box27020_9_gram14_left : Option (Grid 12) := box27020_9_gram14_leftRows.map Grid.ofRows
private theorem box27020_9_gram14_left_eq : splitChild? row27020Orientation.signs box27020_9_gram14_run0 0 0 1 7 (-71543891053934) false = box27020_9_gram14_left := by decide +kernel

private def box27020_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram14_run0 0 0 1 7 (-71543891053934) true).map Grid.toRows)
private def box27020_9_gram14_right : Option (Grid 12) := box27020_9_gram14_rightRows.map Grid.ofRows
private theorem box27020_9_gram14_right_eq : splitChild? row27020Orientation.signs box27020_9_gram14_run0 0 0 1 7 (-71543891053934) true = box27020_9_gram14_right := by decide +kernel

private def box27020_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram14_left.bind (run row27020Orientation.signs 32 0x739293729732927193419721732121303210328792b682b6b25392539143b37293527132732153212130321092b6b253b372b281732121303210b175827321733271))).map Grid.toRows)
private def box27020_9_gram15_run0 : Option (Grid 12) := box27020_9_gram15_run0Rows.map Grid.ofRows
private theorem box27020_9_gram15_run0_eq : (box27020_9_gram14_left.bind (run row27020Orientation.signs 32 0x739293729732927193419721732121303210328792b682b6b25392539143b37293527132732153212130321092b6b253b372b281732121303210b175827321733271)) = box27020_9_gram15_run0 := by decide +kernel

private def box27020_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram15_run0.bind (run row27020Orientation.signs 1 0x7392))).map Grid.toRows)
private def box27020_9_gram15_run32 : Option (Grid 12) := box27020_9_gram15_run32Rows.map Grid.ofRows
private theorem box27020_9_gram15_run32_eq : (box27020_9_gram15_run0.bind (run row27020Orientation.signs 1 0x7392)) = box27020_9_gram15_run32 := by decide +kernel

private theorem box27020_9_gram15_run : box27020_9_gram14_left.bind (run row27020Orientation.signs 33 0x739293729732927193419721732121303210328792b682b6b25392539143b37293527132732153212130321092b6b253b372b281732121303210b175827321733271) = box27020_9_gram15_run32 :=
  run_from_eq row27020Orientation.signs 32 1 0x739293729732927193419721732121303210328792b682b6b25392539143b37293527132732153212130321092b6b253b372b281732121303210b175827321733271 box27020_9_gram15_run0_eq (box27020_9_gram15_run32_eq)

def box27020_9_gram15 : Tree 12 := .close 33 0x739293729732927193419721732121303210328792b682b6b25392539143b37293527132732153212130321092b6b253b372b281732121303210b175827321733271
private theorem box27020_9_gram15_checked : box27020_9_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_9_gram15_run (by decide +kernel)

private def box27020_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram14_right.bind (run row27020Orientation.signs 11 0x215070525041b59792535491975193419041b1759175))).map Grid.toRows)
private def box27020_9_gram16_run0 : Option (Grid 12) := box27020_9_gram16_run0Rows.map Grid.ofRows
private theorem box27020_9_gram16_run0_eq : (box27020_9_gram14_right.bind (run row27020Orientation.signs 11 0x215070525041b59792535491975193419041b1759175)) = box27020_9_gram16_run0 := by decide +kernel

private theorem box27020_9_gram16_run : box27020_9_gram14_right.bind (run row27020Orientation.signs 11 0x215070525041b59792535491975193419041b1759175) = box27020_9_gram16_run0 :=
  box27020_9_gram16_run0_eq

private def box27020_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram16_run0 0 0 3 7 (136998954009863) false).map Grid.toRows)
private def box27020_9_gram16_left : Option (Grid 12) := box27020_9_gram16_leftRows.map Grid.ofRows
private theorem box27020_9_gram16_left_eq : splitChild? row27020Orientation.signs box27020_9_gram16_run0 0 0 3 7 (136998954009863) false = box27020_9_gram16_left := by decide +kernel

private def box27020_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_9_gram16_run0 0 0 3 7 (136998954009863) true).map Grid.toRows)
private def box27020_9_gram16_right : Option (Grid 12) := box27020_9_gram16_rightRows.map Grid.ofRows
private theorem box27020_9_gram16_right_eq : splitChild? row27020Orientation.signs box27020_9_gram16_run0 0 0 3 7 (136998954009863) true = box27020_9_gram16_right := by decide +kernel

private def box27020_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram16_left.bind (run row27020Orientation.signs 32 0x973293419231972121307320321021b7b17591437092b182935292719051502121303210b59732958273975390539352213092b63295b253b37292b6b253b372b2818273))).map Grid.toRows)
private def box27020_9_gram17_run0 : Option (Grid 12) := box27020_9_gram17_run0Rows.map Grid.ofRows
private theorem box27020_9_gram17_run0_eq : (box27020_9_gram16_left.bind (run row27020Orientation.signs 32 0x973293419231972121307320321021b7b17591437092b182935292719051502121303210b59732958273975390539352213092b63295b253b37292b6b253b372b2818273)) = box27020_9_gram17_run0 := by decide +kernel

private def box27020_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram17_run0.bind (run row27020Orientation.signs 2 0x97329341))).map Grid.toRows)
private def box27020_9_gram17_run32 : Option (Grid 12) := box27020_9_gram17_run32Rows.map Grid.ofRows
private theorem box27020_9_gram17_run32_eq : (box27020_9_gram17_run0.bind (run row27020Orientation.signs 2 0x97329341)) = box27020_9_gram17_run32 := by decide +kernel

private theorem box27020_9_gram17_run : box27020_9_gram16_left.bind (run row27020Orientation.signs 34 0x973293419231972121307320321021b7b17591437092b182935292719051502121303210b59732958273975390539352213092b63295b253b37292b6b253b372b2818273) = box27020_9_gram17_run32 :=
  run_from_eq row27020Orientation.signs 32 2 0x973293419231972121307320321021b7b17591437092b182935292719051502121303210b59732958273975390539352213092b63295b253b37292b6b253b372b2818273 box27020_9_gram17_run0_eq (box27020_9_gram17_run32_eq)

def box27020_9_gram17 : Tree 12 := .close 34 0x973293419231972121307320321021b7b17591437092b182935292719051502121303210b59732958273975390539352213092b63295b253b37292b6b253b372b2818273
private theorem box27020_9_gram17_checked : box27020_9_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27020_9_gram17_run (by decide +kernel)

private def box27020_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_9_gram16_right.bind (run row27020Orientation.signs 9 0x9143937291729271213092b7937532759753))).map Grid.toRows)
private def box27020_9_gram18_run0 : Option (Grid 12) := box27020_9_gram18_run0Rows.map Grid.ofRows
private theorem box27020_9_gram18_run0_eq : (box27020_9_gram16_right.bind (run row27020Orientation.signs 9 0x9143937291729271213092b7937532759753)) = box27020_9_gram18_run0 := by decide +kernel

private theorem box27020_9_gram18_run : box27020_9_gram16_right.bind (run row27020Orientation.signs 9 0x9143937291729271213092b7937532759753) = box27020_9_gram18_run0 :=
  box27020_9_gram18_run0_eq

def box27020_9_gram18 : Tree 12 := .close 9 0x9143937291729271213092b7937532759753
private theorem box27020_9_gram18_checked : box27020_9_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27020_9_gram18_run (by decide +kernel)

def box27020_9_gram16 : Tree 12 := .split 11 0x215070525041b59792535491975193419041b1759175 3 7 (136998954009863) box27020_9_gram17 box27020_9_gram18
private theorem box27020_9_gram16_checked : box27020_9_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box27020_9_gram16_run box27020_9_gram16_left_eq box27020_9_gram16_right_eq box27020_9_gram17_checked box27020_9_gram18_checked

def box27020_9_gram14 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-71543891053934) box27020_9_gram15 box27020_9_gram16
private theorem box27020_9_gram14_checked : box27020_9_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_9_gram14_run box27020_9_gram14_left_eq box27020_9_gram14_right_eq box27020_9_gram15_checked box27020_9_gram16_checked

def box27020_9_gram2 : Tree 12 := .split 1 0x3210 3 7 (99105104960547) box27020_9_gram3 box27020_9_gram14
private theorem box27020_9_gram2_checked : box27020_9_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_9_gram2_run box27020_9_gram2_left_eq box27020_9_gram2_right_eq box27020_9_gram3_checked box27020_9_gram14_checked

def box27020_9_gram0 : Tree 12 := .split 23 0x5410934150212150b4957495504150212150541096a75491a7815041502121507395b195719592759154a1525491 1 7 (-115091502268592) box27020_9_gram1 box27020_9_gram2
private theorem box27020_9_gram0_checked : box27020_9_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_9_start = true :=
  Tree.checkToFrom_split_eq box27020_9_gram0_run box27020_9_gram0_left_eq box27020_9_gram0_right_eq box27020_9_gram1_checked box27020_9_gram2_checked

def box27020_9 : CoherenceTree 12 := .box box27020_9_gram0

theorem box27020_9_checked : box27020_9.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27020_9_gram0)
    box27020_9_start_eq box27020_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
