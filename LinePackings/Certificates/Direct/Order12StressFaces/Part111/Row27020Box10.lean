module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27020_10_start : Option (Grid 12) := box27020_10_startRows.map Grid.ofRows
private theorem box27020_10_start_eq : (some (angleStart row27020Pattern row27020Cuts (207482242207841, 207851678114774))) = box27020_10_start := by decide +kernel

private def box27020_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_start.bind (run row27020Orientation.signs 17 0x7495915454105021215050415021215096a75491a7817395b195719592759154a152))).map Grid.toRows)
private def box27020_10_gram0_run0 : Option (Grid 12) := box27020_10_gram0_run0Rows.map Grid.ofRows
private theorem box27020_10_gram0_run0_eq : (box27020_10_start.bind (run row27020Orientation.signs 17 0x7495915454105021215050415021215096a75491a7817395b195719592759154a152)) = box27020_10_gram0_run0 := by decide +kernel

private theorem box27020_10_gram0_run : box27020_10_start.bind (run row27020Orientation.signs 17 0x7495915454105021215050415021215096a75491a7817395b195719592759154a152) = box27020_10_gram0_run0 :=
  box27020_10_gram0_run0_eq

private def box27020_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram0_run0 0 0 1 7 (-115157461668092) false).map Grid.toRows)
private def box27020_10_gram0_left : Option (Grid 12) := box27020_10_gram0_leftRows.map Grid.ofRows
private theorem box27020_10_gram0_left_eq : splitChild? row27020Orientation.signs box27020_10_gram0_run0 0 0 1 7 (-115157461668092) false = box27020_10_gram0_left := by decide +kernel

private def box27020_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram0_run0 0 0 1 7 (-115157461668092) true).map Grid.toRows)
private def box27020_10_gram0_right : Option (Grid 12) := box27020_10_gram0_rightRows.map Grid.ofRows
private theorem box27020_10_gram0_right_eq : splitChild? row27020Orientation.signs box27020_10_gram0_run0 0 0 1 7 (-115157461668092) true = box27020_10_gram0_right := by decide +kernel

private def box27020_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram0_left.bind (run row27020Orientation.signs 18 0x319491a29352213092b692539352321096a7a28792a6b286a28621a5a175a78182713271))).map Grid.toRows)
private def box27020_10_gram1_run0 : Option (Grid 12) := box27020_10_gram1_run0Rows.map Grid.ofRows
private theorem box27020_10_gram1_run0_eq : (box27020_10_gram0_left.bind (run row27020Orientation.signs 18 0x319491a29352213092b692539352321096a7a28792a6b286a28621a5a175a78182713271)) = box27020_10_gram1_run0 := by decide +kernel

private theorem box27020_10_gram1_run : box27020_10_gram0_left.bind (run row27020Orientation.signs 18 0x319491a29352213092b692539352321096a7a28792a6b286a28621a5a175a78182713271) = box27020_10_gram1_run0 :=
  box27020_10_gram1_run0_eq

def box27020_10_gram1 : Tree 12 := .close 18 0x319491a29352213092b692539352321096a7a28792a6b286a28621a5a175a78182713271
private theorem box27020_10_gram1_checked : box27020_10_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_10_gram1_run (by decide +kernel)

private def box27020_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram0_right.bind (run row27020Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27020_10_gram2_run0 : Option (Grid 12) := box27020_10_gram2_run0Rows.map Grid.ofRows
private theorem box27020_10_gram2_run0_eq : (box27020_10_gram0_right.bind (run row27020Orientation.signs 1 0x3210)) = box27020_10_gram2_run0 := by decide +kernel

private theorem box27020_10_gram2_run : box27020_10_gram0_right.bind (run row27020Orientation.signs 1 0x3210) = box27020_10_gram2_run0 :=
  box27020_10_gram2_run0_eq

private def box27020_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram2_run0 0 0 3 7 (98635533798481) false).map Grid.toRows)
private def box27020_10_gram2_left : Option (Grid 12) := box27020_10_gram2_leftRows.map Grid.ofRows
private theorem box27020_10_gram2_left_eq : splitChild? row27020Orientation.signs box27020_10_gram2_run0 0 0 3 7 (98635533798481) false = box27020_10_gram2_left := by decide +kernel

private def box27020_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram2_run0 0 0 3 7 (98635533798481) true).map Grid.toRows)
private def box27020_10_gram2_right : Option (Grid 12) := box27020_10_gram2_rightRows.map Grid.ofRows
private theorem box27020_10_gram2_right_eq : splitChild? row27020Orientation.signs box27020_10_gram2_run0 0 0 3 7 (98635533798481) true = box27020_10_gram2_right := by decide +kernel

private def box27020_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_10_gram3_run0 : Option (Grid 12) := box27020_10_gram3_run0Rows.map Grid.ofRows
private theorem box27020_10_gram3_run0_eq : (box27020_10_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_10_gram3_run0 := by decide +kernel

private theorem box27020_10_gram3_run : box27020_10_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_10_gram3_run0 :=
  box27020_10_gram3_run0_eq

private def box27020_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram3_run0 0 0 1 7 (-72669648170775) false).map Grid.toRows)
private def box27020_10_gram3_left : Option (Grid 12) := box27020_10_gram3_leftRows.map Grid.ofRows
private theorem box27020_10_gram3_left_eq : splitChild? row27020Orientation.signs box27020_10_gram3_run0 0 0 1 7 (-72669648170775) false = box27020_10_gram3_left := by decide +kernel

private def box27020_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram3_run0 0 0 1 7 (-72669648170775) true).map Grid.toRows)
private def box27020_10_gram3_right : Option (Grid 12) := box27020_10_gram3_rightRows.map Grid.ofRows
private theorem box27020_10_gram3_right_eq : splitChild? row27020Orientation.signs box27020_10_gram3_run0 0 0 1 7 (-72669648170775) true = box27020_10_gram3_right := by decide +kernel

private def box27020_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451))).map Grid.toRows)
private def box27020_10_gram4_run0 : Option (Grid 12) := box27020_10_gram4_run0Rows.map Grid.ofRows
private theorem box27020_10_gram4_run0_eq : (box27020_10_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451)) = box27020_10_gram4_run0 := by decide +kernel

private theorem box27020_10_gram4_run : box27020_10_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451) = box27020_10_gram4_run0 :=
  box27020_10_gram4_run0_eq

private def box27020_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram4_run0 0 0 3 7 (61520626331365) false).map Grid.toRows)
private def box27020_10_gram4_left : Option (Grid 12) := box27020_10_gram4_leftRows.map Grid.ofRows
private theorem box27020_10_gram4_left_eq : splitChild? row27020Orientation.signs box27020_10_gram4_run0 0 0 3 7 (61520626331365) false = box27020_10_gram4_left := by decide +kernel

private def box27020_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram4_run0 0 0 3 7 (61520626331365) true).map Grid.toRows)
private def box27020_10_gram4_right : Option (Grid 12) := box27020_10_gram4_rightRows.map Grid.ofRows
private theorem box27020_10_gram4_right_eq : splitChild? row27020Orientation.signs box27020_10_gram4_run0 0 0 3 7 (61520626331365) true = box27020_10_gram4_right := by decide +kernel

private def box27020_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_10_gram5_run0 : Option (Grid 12) := box27020_10_gram5_run0Rows.map Grid.ofRows
private theorem box27020_10_gram5_run0_eq : (box27020_10_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_10_gram5_run0 := by decide +kernel

private theorem box27020_10_gram5_run : box27020_10_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_10_gram5_run0 :=
  box27020_10_gram5_run0_eq

private def box27020_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram5_run0 0 0 1 7 (-93913554919434) false).map Grid.toRows)
private def box27020_10_gram5_left : Option (Grid 12) := box27020_10_gram5_leftRows.map Grid.ofRows
private theorem box27020_10_gram5_left_eq : splitChild? row27020Orientation.signs box27020_10_gram5_run0 0 0 1 7 (-93913554919434) false = box27020_10_gram5_left := by decide +kernel

private def box27020_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram5_run0 0 0 1 7 (-93913554919434) true).map Grid.toRows)
private def box27020_10_gram5_right : Option (Grid 12) := box27020_10_gram5_rightRows.map Grid.ofRows
private theorem box27020_10_gram5_right_eq : splitChild? row27020Orientation.signs box27020_10_gram5_run0 0 0 1 7 (-93913554919434) true = box27020_10_gram5_right := by decide +kernel

private def box27020_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram5_left.bind (run row27020Orientation.signs 32 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753b453b2539143b372935260522130321032b7b59792b6b3949753b453b253935254919341b59792b6b39491749753b453b253935250412150321092b6b394b453b2535491934150212150b597b394917497539352b4719341504192b6b1749174975393525491b47196a7b18792a6b286a2868073a78154715371827174317031))).map Grid.toRows)
private def box27020_10_gram6_run0 : Option (Grid 12) := box27020_10_gram6_run0Rows.map Grid.ofRows
private theorem box27020_10_gram6_run0_eq : (box27020_10_gram5_left.bind (run row27020Orientation.signs 32 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753b453b2539143b372935260522130321032b7b59792b6b3949753b453b253935254919341b59792b6b39491749753b453b253935250412150321092b6b394b453b2535491934150212150b597b394917497539352b4719341504192b6b1749174975393525491b47196a7b18792a6b286a2868073a78154715371827174317031)) = box27020_10_gram6_run0 := by decide +kernel

private def box27020_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram6_run0.bind (run row27020Orientation.signs 32 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753b453b2539143b372935260522130321032b7b59792b6b3949753b453b253935254919341b59792b6b39491749753b453b253935250412150321092b6b394b453))).map Grid.toRows)
private def box27020_10_gram6_run32 : Option (Grid 12) := box27020_10_gram6_run32Rows.map Grid.ofRows
private theorem box27020_10_gram6_run32_eq : (box27020_10_gram6_run0.bind (run row27020Orientation.signs 32 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753b453b2539143b372935260522130321032b7b59792b6b3949753b453b253935254919341b59792b6b39491749753b453b253935250412150321092b6b394b453)) = box27020_10_gram6_run32 := by decide +kernel

private def box27020_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram6_run32.bind (run row27020Orientation.signs 27 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753))).map Grid.toRows)
private def box27020_10_gram6_run64 : Option (Grid 12) := box27020_10_gram6_run64Rows.map Grid.ofRows
private theorem box27020_10_gram6_run64_eq : (box27020_10_gram6_run32.bind (run row27020Orientation.signs 27 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753)) = box27020_10_gram6_run64 := by decide +kernel

private theorem box27020_10_gram6_run : box27020_10_gram5_left.bind (run row27020Orientation.signs 91 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753b453b2539143b372935260522130321032b7b59792b6b3949753b453b253935254919341b59792b6b39491749753b453b253935250412150321092b6b394b453b2535491934150212150b597b394917497539352b4719341504192b6b1749174975393525491b47196a7b18792a6b286a2868073a78154715371827174317031) = box27020_10_gram6_run64 :=
  run_from_eq row27020Orientation.signs 32 59 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753b453b2539143b372935260522130321032b7b59792b6b3949753b453b253935254919341b59792b6b39491749753b453b253935250412150321092b6b394b453b2535491934150212150b597b394917497539352b4719341504192b6b1749174975393525491b47196a7b18792a6b286a2868073a78154715371827174317031 box27020_10_gram6_run0_eq (run_from_eq row27020Orientation.signs 32 27 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753b453b2539143b372935260522130321032b7b59792b6b3949753b453b253935254919341b59792b6b39491749753b453b253935250412150321092b6b394b453 box27020_10_gram6_run32_eq (box27020_10_gram6_run64_eq))

def box27020_10_gram6 : Tree 12 := .close 91 0xb043b472b372b07270324230321032b7b394b054b273b453b053b372935293414231502142302130321032b7b59792b6b086b3949753b453b2539143b372935260522130321032b7b59792b6b3949753b453b253935254919341b59792b6b39491749753b453b253935250412150321092b6b394b453b2535491934150212150b597b394917497539352b4719341504192b6b1749174975393525491b47196a7b18792a6b286a2868073a78154715371827174317031
private theorem box27020_10_gram6_checked : box27020_10_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_10_gram6_run (by decide +kernel)

private def box27020_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram5_right.bind (run row27020Orientation.signs 23 0x754154b0b450b540b597b054b0725491b2819751b05197415041b597b1749174b471547197517451974174317031))).map Grid.toRows)
private def box27020_10_gram7_run0 : Option (Grid 12) := box27020_10_gram7_run0Rows.map Grid.ofRows
private theorem box27020_10_gram7_run0_eq : (box27020_10_gram5_right.bind (run row27020Orientation.signs 23 0x754154b0b450b540b597b054b0725491b2819751b05197415041b597b1749174b471547197517451974174317031)) = box27020_10_gram7_run0 := by decide +kernel

private theorem box27020_10_gram7_run : box27020_10_gram5_right.bind (run row27020Orientation.signs 23 0x754154b0b450b540b597b054b0725491b2819751b05197415041b597b1749174b471547197517451974174317031) = box27020_10_gram7_run0 :=
  box27020_10_gram7_run0_eq

def box27020_10_gram7 : Tree 12 := .close 23 0x754154b0b450b540b597b054b0725491b2819751b05197415041b597b1749174b471547197517451974174317031
private theorem box27020_10_gram7_checked : box27020_10_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_10_gram7_run (by decide +kernel)

def box27020_10_gram5 : Tree 12 := .split 1 0xb387 1 7 (-93913554919434) box27020_10_gram6 box27020_10_gram7
private theorem box27020_10_gram5_checked : box27020_10_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_10_gram5_run box27020_10_gram5_left_eq box27020_10_gram5_right_eq box27020_10_gram6_checked box27020_10_gram7_checked

private def box27020_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram4_right.bind (run row27020Orientation.signs 5 0xb5979753b253b375b597))).map Grid.toRows)
private def box27020_10_gram8_run0 : Option (Grid 12) := box27020_10_gram8_run0Rows.map Grid.ofRows
private theorem box27020_10_gram8_run0_eq : (box27020_10_gram4_right.bind (run row27020Orientation.signs 5 0xb5979753b253b375b597)) = box27020_10_gram8_run0 := by decide +kernel

private theorem box27020_10_gram8_run : box27020_10_gram4_right.bind (run row27020Orientation.signs 5 0xb5979753b253b375b597) = box27020_10_gram8_run0 :=
  box27020_10_gram8_run0_eq

private def box27020_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram8_run0 0 0 1 7 (-93913554919434) false).map Grid.toRows)
private def box27020_10_gram8_left : Option (Grid 12) := box27020_10_gram8_leftRows.map Grid.ofRows
private theorem box27020_10_gram8_left_eq : splitChild? row27020Orientation.signs box27020_10_gram8_run0 0 0 1 7 (-93913554919434) false = box27020_10_gram8_left := by decide +kernel

private def box27020_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram8_run0 0 0 1 7 (-93913554919434) true).map Grid.toRows)
private def box27020_10_gram8_right : Option (Grid 12) := box27020_10_gram8_rightRows.map Grid.ofRows
private theorem box27020_10_gram8_right_eq : splitChild? row27020Orientation.signs box27020_10_gram8_run0 0 0 1 7 (-93913554919434) true = box27020_10_gram8_right := by decide +kernel

private def box27020_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram8_left.bind (run row27020Orientation.signs 32 0x91439372917293419721213032b792b6b394b453b25392539143b35293529341534154103210b59792b6b495b5739753b2539143b3529352502121305410321092b6b253b372934150412130321096a7b3752173a7815471327174517431))).map Grid.toRows)
private def box27020_10_gram9_run0 : Option (Grid 12) := box27020_10_gram9_run0Rows.map Grid.ofRows
private theorem box27020_10_gram9_run0_eq : (box27020_10_gram8_left.bind (run row27020Orientation.signs 32 0x91439372917293419721213032b792b6b394b453b25392539143b35293529341534154103210b59792b6b495b5739753b2539143b3529352502121305410321092b6b253b372934150412130321096a7b3752173a7815471327174517431)) = box27020_10_gram9_run0 := by decide +kernel

private def box27020_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram9_run0.bind (run row27020Orientation.signs 15 0x91439372917293419721213032b792b6b394b453b25392539143b3529352))).map Grid.toRows)
private def box27020_10_gram9_run32 : Option (Grid 12) := box27020_10_gram9_run32Rows.map Grid.ofRows
private theorem box27020_10_gram9_run32_eq : (box27020_10_gram9_run0.bind (run row27020Orientation.signs 15 0x91439372917293419721213032b792b6b394b453b25392539143b3529352)) = box27020_10_gram9_run32 := by decide +kernel

private theorem box27020_10_gram9_run : box27020_10_gram8_left.bind (run row27020Orientation.signs 47 0x91439372917293419721213032b792b6b394b453b25392539143b35293529341534154103210b59792b6b495b5739753b2539143b3529352502121305410321092b6b253b372934150412130321096a7b3752173a7815471327174517431) = box27020_10_gram9_run32 :=
  run_from_eq row27020Orientation.signs 32 15 0x91439372917293419721213032b792b6b394b453b25392539143b35293529341534154103210b59792b6b495b5739753b2539143b3529352502121305410321092b6b253b372934150412130321096a7b3752173a7815471327174517431 box27020_10_gram9_run0_eq (box27020_10_gram9_run32_eq)

def box27020_10_gram9 : Tree 12 := .close 47 0x91439372917293419721213032b792b6b394b453b25392539143b35293529341534154103210b59792b6b495b5739753b2539143b3529352502121305410321092b6b253b372934150412130321096a7b3752173a7815471327174517431
private theorem box27020_10_gram9_checked : box27020_10_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27020_10_gram9_run (by decide +kernel)

private def box27020_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram8_right.bind (run row27020Orientation.signs 9 0x92b6b2533210215050415491b375b1759175))).map Grid.toRows)
private def box27020_10_gram10_run0 : Option (Grid 12) := box27020_10_gram10_run0Rows.map Grid.ofRows
private theorem box27020_10_gram10_run0_eq : (box27020_10_gram8_right.bind (run row27020Orientation.signs 9 0x92b6b2533210215050415491b375b1759175)) = box27020_10_gram10_run0 := by decide +kernel

private theorem box27020_10_gram10_run : box27020_10_gram8_right.bind (run row27020Orientation.signs 9 0x92b6b2533210215050415491b375b1759175) = box27020_10_gram10_run0 :=
  box27020_10_gram10_run0_eq

private def box27020_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram10_run0 0 0 3 7 (80078080064923) false).map Grid.toRows)
private def box27020_10_gram10_left : Option (Grid 12) := box27020_10_gram10_leftRows.map Grid.ofRows
private theorem box27020_10_gram10_left_eq : splitChild? row27020Orientation.signs box27020_10_gram10_run0 0 0 3 7 (80078080064923) false = box27020_10_gram10_left := by decide +kernel

private def box27020_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram10_run0 0 0 3 7 (80078080064923) true).map Grid.toRows)
private def box27020_10_gram10_right : Option (Grid 12) := box27020_10_gram10_rightRows.map Grid.ofRows
private theorem box27020_10_gram10_right_eq : splitChild? row27020Orientation.signs box27020_10_gram10_run0 0 0 3 7 (80078080064923) true = box27020_10_gram10_right := by decide +kernel

private def box27020_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram10_left.bind (run row27020Orientation.signs 29 0x312032b721b7b174b354b453b253b540b394b054b573b173b453b35293525491b0519341b450b387b375b075b1749174b0725471537174317031))).map Grid.toRows)
private def box27020_10_gram11_run0 : Option (Grid 12) := box27020_10_gram11_run0Rows.map Grid.ofRows
private theorem box27020_10_gram11_run0_eq : (box27020_10_gram10_left.bind (run row27020Orientation.signs 29 0x312032b721b7b174b354b453b253b540b394b054b573b173b453b35293525491b0519341b450b387b375b075b1749174b0725471537174317031)) = box27020_10_gram11_run0 := by decide +kernel

private theorem box27020_10_gram11_run : box27020_10_gram10_left.bind (run row27020Orientation.signs 29 0x312032b721b7b174b354b453b253b540b394b054b573b173b453b35293525491b0519341b450b387b375b075b1749174b0725471537174317031) = box27020_10_gram11_run0 :=
  box27020_10_gram11_run0_eq

def box27020_10_gram11 : Tree 12 := .close 29 0x312032b721b7b174b354b453b253b540b394b054b573b173b453b35293525491b0519341b450b387b375b075b1749174b0725471537174317031
private theorem box27020_10_gram11_checked : box27020_10_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_10_gram11_run (by decide +kernel)

private def box27020_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram10_right.bind (run row27020Orientation.signs 32 0x914393729172927193419721213032b792b696b5b3949174b5739753b453b2539253b35293529341b450321092b6b3759174b573b352b281b05121303210b5978273817321739753b372b0729352327174317031))).map Grid.toRows)
private def box27020_10_gram12_run0 : Option (Grid 12) := box27020_10_gram12_run0Rows.map Grid.ofRows
private theorem box27020_10_gram12_run0_eq : (box27020_10_gram10_right.bind (run row27020Orientation.signs 32 0x914393729172927193419721213032b792b696b5b3949174b5739753b453b2539253b35293529341b450321092b6b3759174b573b352b281b05121303210b5978273817321739753b372b0729352327174317031)) = box27020_10_gram12_run0 := by decide +kernel

private def box27020_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram12_run0.bind (run row27020Orientation.signs 10 0x914393729172927193419721213032b792b696b5))).map Grid.toRows)
private def box27020_10_gram12_run32 : Option (Grid 12) := box27020_10_gram12_run32Rows.map Grid.ofRows
private theorem box27020_10_gram12_run32_eq : (box27020_10_gram12_run0.bind (run row27020Orientation.signs 10 0x914393729172927193419721213032b792b696b5)) = box27020_10_gram12_run32 := by decide +kernel

private theorem box27020_10_gram12_run : box27020_10_gram10_right.bind (run row27020Orientation.signs 42 0x914393729172927193419721213032b792b696b5b3949174b5739753b453b2539253b35293529341b450321092b6b3759174b573b352b281b05121303210b5978273817321739753b372b0729352327174317031) = box27020_10_gram12_run32 :=
  run_from_eq row27020Orientation.signs 32 10 0x914393729172927193419721213032b792b696b5b3949174b5739753b453b2539253b35293529341b450321092b6b3759174b573b352b281b05121303210b5978273817321739753b372b0729352327174317031 box27020_10_gram12_run0_eq (box27020_10_gram12_run32_eq)

def box27020_10_gram12 : Tree 12 := .close 42 0x914393729172927193419721213032b792b696b5b3949174b5739753b453b2539253b35293529341b450321092b6b3759174b573b352b281b05121303210b5978273817321739753b372b0729352327174317031
private theorem box27020_10_gram12_checked : box27020_10_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27020_10_gram12_run (by decide +kernel)

def box27020_10_gram10 : Tree 12 := .split 9 0x92b6b2533210215050415491b375b1759175 3 7 (80078080064923) box27020_10_gram11 box27020_10_gram12
private theorem box27020_10_gram10_checked : box27020_10_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27020_10_gram10_run box27020_10_gram10_left_eq box27020_10_gram10_right_eq box27020_10_gram11_checked box27020_10_gram12_checked

def box27020_10_gram8 : Tree 12 := .split 5 0xb5979753b253b375b597 1 7 (-93913554919434) box27020_10_gram9 box27020_10_gram10
private theorem box27020_10_gram8_checked : box27020_10_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_10_gram8_run box27020_10_gram8_left_eq box27020_10_gram8_right_eq box27020_10_gram9_checked box27020_10_gram10_checked

def box27020_10_gram4 : Tree 12 := .split 5 0x96a7b187a78182717451 3 7 (61520626331365) box27020_10_gram5 box27020_10_gram8
private theorem box27020_10_gram4_checked : box27020_10_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_10_gram4_run box27020_10_gram4_left_eq box27020_10_gram4_right_eq box27020_10_gram5_checked box27020_10_gram8_checked

private def box27020_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram3_right.bind (run row27020Orientation.signs 32 0x321032b721b7b175b394b182935282719341734121305210321021b7b59732b5b175b394b1949174b573b453b35293719751745193417341534150413210b5979174b37254919751215092b69174b2539751745153415041b597b39491745491937197519341b49591745471975174517431))).map Grid.toRows)
private def box27020_10_gram13_run0 : Option (Grid 12) := box27020_10_gram13_run0Rows.map Grid.ofRows
private theorem box27020_10_gram13_run0_eq : (box27020_10_gram3_right.bind (run row27020Orientation.signs 32 0x321032b721b7b175b394b182935282719341734121305210321021b7b59732b5b175b394b1949174b573b453b35293719751745193417341534150413210b5979174b37254919751215092b69174b2539751745153415041b597b39491745491937197519341b49591745471975174517431)) = box27020_10_gram13_run0 := by decide +kernel

private def box27020_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram13_run0.bind (run row27020Orientation.signs 25 0x321032b721b7b175b394b182935282719341734121305210321021b7b59732b5b175b394b1949174b573b453b35293719751))).map Grid.toRows)
private def box27020_10_gram13_run32 : Option (Grid 12) := box27020_10_gram13_run32Rows.map Grid.ofRows
private theorem box27020_10_gram13_run32_eq : (box27020_10_gram13_run0.bind (run row27020Orientation.signs 25 0x321032b721b7b175b394b182935282719341734121305210321021b7b59732b5b175b394b1949174b573b453b35293719751)) = box27020_10_gram13_run32 := by decide +kernel

private theorem box27020_10_gram13_run : box27020_10_gram3_right.bind (run row27020Orientation.signs 57 0x321032b721b7b175b394b182935282719341734121305210321021b7b59732b5b175b394b1949174b573b453b35293719751745193417341534150413210b5979174b37254919751215092b69174b2539751745153415041b597b39491745491937197519341b49591745471975174517431) = box27020_10_gram13_run32 :=
  run_from_eq row27020Orientation.signs 32 25 0x321032b721b7b175b394b182935282719341734121305210321021b7b59732b5b175b394b1949174b573b453b35293719751745193417341534150413210b5979174b37254919751215092b69174b2539751745153415041b597b39491745491937197519341b49591745471975174517431 box27020_10_gram13_run0_eq (box27020_10_gram13_run32_eq)

def box27020_10_gram13 : Tree 12 := .close 57 0x321032b721b7b175b394b182935282719341734121305210321021b7b59732b5b175b394b1949174b573b453b35293719751745193417341534150413210b5979174b37254919751215092b69174b2539751745153415041b597b39491745491937197519341b49591745471975174517431
private theorem box27020_10_gram13_checked : box27020_10_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box27020_10_gram13_run (by decide +kernel)

def box27020_10_gram3 : Tree 12 := .split 1 0xb387 1 7 (-72669648170775) box27020_10_gram4 box27020_10_gram13
private theorem box27020_10_gram3_checked : box27020_10_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_10_gram3_run box27020_10_gram3_left_eq box27020_10_gram3_right_eq box27020_10_gram4_checked box27020_10_gram13_checked

private def box27020_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram2_right.bind (run row27020Orientation.signs 7 0xb375b17596a7b5979375a7539753))).map Grid.toRows)
private def box27020_10_gram14_run0 : Option (Grid 12) := box27020_10_gram14_run0Rows.map Grid.ofRows
private theorem box27020_10_gram14_run0_eq : (box27020_10_gram2_right.bind (run row27020Orientation.signs 7 0xb375b17596a7b5979375a7539753)) = box27020_10_gram14_run0 := by decide +kernel

private theorem box27020_10_gram14_run : box27020_10_gram2_right.bind (run row27020Orientation.signs 7 0xb375b17596a7b5979375a7539753) = box27020_10_gram14_run0 :=
  box27020_10_gram14_run0_eq

private def box27020_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram14_run0 0 0 1 7 (-72669648170775) false).map Grid.toRows)
private def box27020_10_gram14_left : Option (Grid 12) := box27020_10_gram14_leftRows.map Grid.ofRows
private theorem box27020_10_gram14_left_eq : splitChild? row27020Orientation.signs box27020_10_gram14_run0 0 0 1 7 (-72669648170775) false = box27020_10_gram14_left := by decide +kernel

private def box27020_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram14_run0 0 0 1 7 (-72669648170775) true).map Grid.toRows)
private def box27020_10_gram14_right : Option (Grid 12) := box27020_10_gram14_rightRows.map Grid.ofRows
private theorem box27020_10_gram14_right_eq : splitChild? row27020Orientation.signs box27020_10_gram14_run0 0 0 1 7 (-72669648170775) true = box27020_10_gram14_right := by decide +kernel

private def box27020_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram14_left.bind (run row27020Orientation.signs 21 0x9732927193419721925391439352732153212130321092b6b253b372b281732121303210827321733271))).map Grid.toRows)
private def box27020_10_gram15_run0 : Option (Grid 12) := box27020_10_gram15_run0Rows.map Grid.ofRows
private theorem box27020_10_gram15_run0_eq : (box27020_10_gram14_left.bind (run row27020Orientation.signs 21 0x9732927193419721925391439352732153212130321092b6b253b372b281732121303210827321733271)) = box27020_10_gram15_run0 := by decide +kernel

private theorem box27020_10_gram15_run : box27020_10_gram14_left.bind (run row27020Orientation.signs 21 0x9732927193419721925391439352732153212130321092b6b253b372b281732121303210827321733271) = box27020_10_gram15_run0 :=
  box27020_10_gram15_run0_eq

def box27020_10_gram15 : Tree 12 := .close 21 0x9732927193419721925391439352732153212130321092b6b253b372b281732121303210827321733271
private theorem box27020_10_gram15_checked : box27020_10_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_10_gram15_run (by decide +kernel)

private def box27020_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram14_right.bind (run row27020Orientation.signs 10 0x2150b375b1755041b59792535491975193419175))).map Grid.toRows)
private def box27020_10_gram16_run0 : Option (Grid 12) := box27020_10_gram16_run0Rows.map Grid.ofRows
private theorem box27020_10_gram16_run0_eq : (box27020_10_gram14_right.bind (run row27020Orientation.signs 10 0x2150b375b1755041b59792535491975193419175)) = box27020_10_gram16_run0 := by decide +kernel

private theorem box27020_10_gram16_run : box27020_10_gram14_right.bind (run row27020Orientation.signs 10 0x2150b375b1755041b59792535491975193419175) = box27020_10_gram16_run0 :=
  box27020_10_gram16_run0_eq

private def box27020_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram16_run0 0 0 3 7 (135750441265596) false).map Grid.toRows)
private def box27020_10_gram16_left : Option (Grid 12) := box27020_10_gram16_leftRows.map Grid.ofRows
private theorem box27020_10_gram16_left_eq : splitChild? row27020Orientation.signs box27020_10_gram16_run0 0 0 3 7 (135750441265596) false = box27020_10_gram16_left := by decide +kernel

private def box27020_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_10_gram16_run0 0 0 3 7 (135750441265596) true).map Grid.toRows)
private def box27020_10_gram16_right : Option (Grid 12) := box27020_10_gram16_rightRows.map Grid.ofRows
private theorem box27020_10_gram16_right_eq : splitChild? row27020Orientation.signs box27020_10_gram16_run0 0 0 3 7 (135750441265596) true = box27020_10_gram16_right := by decide +kernel

private def box27020_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram16_left.bind (run row27020Orientation.signs 19 0x9732923197212130321021b7b175b182b2812130b59732959753935292b6b253b372b2818273))).map Grid.toRows)
private def box27020_10_gram17_run0 : Option (Grid 12) := box27020_10_gram17_run0Rows.map Grid.ofRows
private theorem box27020_10_gram17_run0_eq : (box27020_10_gram16_left.bind (run row27020Orientation.signs 19 0x9732923197212130321021b7b175b182b2812130b59732959753935292b6b253b372b2818273)) = box27020_10_gram17_run0 := by decide +kernel

private theorem box27020_10_gram17_run : box27020_10_gram16_left.bind (run row27020Orientation.signs 19 0x9732923197212130321021b7b175b182b2812130b59732959753935292b6b253b372b2818273) = box27020_10_gram17_run0 :=
  box27020_10_gram17_run0_eq

def box27020_10_gram17 : Tree 12 := .close 19 0x9732923197212130321021b7b175b182b2812130b59732959753935292b6b253b372b2818273
private theorem box27020_10_gram17_checked : box27020_10_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27020_10_gram17_run (by decide +kernel)

private def box27020_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_10_gram16_right.bind (run row27020Orientation.signs 11 0x91439372917297212130321092b79375327521739753))).map Grid.toRows)
private def box27020_10_gram18_run0 : Option (Grid 12) := box27020_10_gram18_run0Rows.map Grid.ofRows
private theorem box27020_10_gram18_run0_eq : (box27020_10_gram16_right.bind (run row27020Orientation.signs 11 0x91439372917297212130321092b79375327521739753)) = box27020_10_gram18_run0 := by decide +kernel

private theorem box27020_10_gram18_run : box27020_10_gram16_right.bind (run row27020Orientation.signs 11 0x91439372917297212130321092b79375327521739753) = box27020_10_gram18_run0 :=
  box27020_10_gram18_run0_eq

def box27020_10_gram18 : Tree 12 := .close 11 0x91439372917297212130321092b79375327521739753
private theorem box27020_10_gram18_checked : box27020_10_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27020_10_gram18_run (by decide +kernel)

def box27020_10_gram16 : Tree 12 := .split 10 0x2150b375b1755041b59792535491975193419175 3 7 (135750441265596) box27020_10_gram17 box27020_10_gram18
private theorem box27020_10_gram16_checked : box27020_10_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box27020_10_gram16_run box27020_10_gram16_left_eq box27020_10_gram16_right_eq box27020_10_gram17_checked box27020_10_gram18_checked

def box27020_10_gram14 : Tree 12 := .split 7 0xb375b17596a7b5979375a7539753 1 7 (-72669648170775) box27020_10_gram15 box27020_10_gram16
private theorem box27020_10_gram14_checked : box27020_10_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_10_gram14_run box27020_10_gram14_left_eq box27020_10_gram14_right_eq box27020_10_gram15_checked box27020_10_gram16_checked

def box27020_10_gram2 : Tree 12 := .split 1 0x3210 3 7 (98635533798481) box27020_10_gram3 box27020_10_gram14
private theorem box27020_10_gram2_checked : box27020_10_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_10_gram2_run box27020_10_gram2_left_eq box27020_10_gram2_right_eq box27020_10_gram3_checked box27020_10_gram14_checked

def box27020_10_gram0 : Tree 12 := .split 17 0x7495915454105021215050415021215096a75491a7817395b195719592759154a152 1 7 (-115157461668092) box27020_10_gram1 box27020_10_gram2
private theorem box27020_10_gram0_checked : box27020_10_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_10_start = true :=
  Tree.checkToFrom_split_eq box27020_10_gram0_run box27020_10_gram0_left_eq box27020_10_gram0_right_eq box27020_10_gram1_checked box27020_10_gram2_checked

def box27020_10 : CoherenceTree 12 := .box box27020_10_gram0

theorem box27020_10_checked : box27020_10.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27020_10_gram0)
    box27020_10_start_eq box27020_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
