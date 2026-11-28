module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27020_15_start : Option (Grid 12) := box27020_15_startRows.map Grid.ofRows
private theorem box27020_15_start_eq : (some (angleStart row27020Pattern row27020Cuts (209329421742506, 209698857649439))) = box27020_15_start := by decide +kernel

private def box27020_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_start.bind (run row27020Orientation.signs 30 0x50415491423121504210321091545041502121505410549150415021215096a7b28691545491a78182715041b395b19571959154a152549150212150))).map Grid.toRows)
private def box27020_15_gram0_run0 : Option (Grid 12) := box27020_15_gram0_run0Rows.map Grid.ofRows
private theorem box27020_15_gram0_run0_eq : (box27020_15_start.bind (run row27020Orientation.signs 30 0x50415491423121504210321091545041502121505410549150415021215096a7b28691545491a78182715041b395b19571959154a152549150212150)) = box27020_15_gram0_run0 := by decide +kernel

private theorem box27020_15_gram0_run : box27020_15_start.bind (run row27020Orientation.signs 30 0x50415491423121504210321091545041502121505410549150415021215096a7b28691545491a78182715041b395b19571959154a152549150212150) = box27020_15_gram0_run0 :=
  box27020_15_gram0_run0_eq

private def box27020_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram0_run0 0 0 1 7 (-115827297372755) false).map Grid.toRows)
private def box27020_15_gram0_left : Option (Grid 12) := box27020_15_gram0_leftRows.map Grid.ofRows
private theorem box27020_15_gram0_left_eq : splitChild? row27020Orientation.signs box27020_15_gram0_run0 0 0 1 7 (-115827297372755) false = box27020_15_gram0_left := by decide +kernel

private def box27020_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram0_run0 0 0 1 7 (-115827297372755) true).map Grid.toRows)
private def box27020_15_gram0_right : Option (Grid 12) := box27020_15_gram0_rightRows.map Grid.ofRows
private theorem box27020_15_gram0_right_eq : splitChild? row27020Orientation.signs box27020_15_gram0_run0 0 0 1 7 (-115827297372755) true = box27020_15_gram0_right := by decide +kernel

private def box27020_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram0_left.bind (run row27020Orientation.signs 15 0x319493a291a2a352a321321092a7a28792a6a28621a5a175a78182713271))).map Grid.toRows)
private def box27020_15_gram1_run0 : Option (Grid 12) := box27020_15_gram1_run0Rows.map Grid.ofRows
private theorem box27020_15_gram1_run0_eq : (box27020_15_gram0_left.bind (run row27020Orientation.signs 15 0x319493a291a2a352a321321092a7a28792a6a28621a5a175a78182713271)) = box27020_15_gram1_run0 := by decide +kernel

private theorem box27020_15_gram1_run : box27020_15_gram0_left.bind (run row27020Orientation.signs 15 0x319493a291a2a352a321321092a7a28792a6a28621a5a175a78182713271) = box27020_15_gram1_run0 :=
  box27020_15_gram1_run0_eq

def box27020_15_gram1 : Tree 12 := .close 15 0x319493a291a2a352a321321092a7a28792a6a28621a5a175a78182713271
private theorem box27020_15_gram1_checked : box27020_15_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_15_gram1_run (by decide +kernel)

private def box27020_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram0_right.bind (run row27020Orientation.signs 8 0xb4957495541042519041502132102150))).map Grid.toRows)
private def box27020_15_gram2_run0 : Option (Grid 12) := box27020_15_gram2_run0Rows.map Grid.ofRows
private theorem box27020_15_gram2_run0_eq : (box27020_15_gram0_right.bind (run row27020Orientation.signs 8 0xb4957495541042519041502132102150)) = box27020_15_gram2_run0 := by decide +kernel

private theorem box27020_15_gram2_run : box27020_15_gram0_right.bind (run row27020Orientation.signs 8 0xb4957495541042519041502132102150) = box27020_15_gram2_run0 :=
  box27020_15_gram2_run0_eq

private def box27020_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram2_run0 0 0 3 7 (95803758826657) false).map Grid.toRows)
private def box27020_15_gram2_left : Option (Grid 12) := box27020_15_gram2_leftRows.map Grid.ofRows
private theorem box27020_15_gram2_left_eq : splitChild? row27020Orientation.signs box27020_15_gram2_run0 0 0 3 7 (95803758826657) false = box27020_15_gram2_left := by decide +kernel

private def box27020_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram2_run0 0 0 3 7 (95803758826657) true).map Grid.toRows)
private def box27020_15_gram2_right : Option (Grid 12) := box27020_15_gram2_rightRows.map Grid.ofRows
private theorem box27020_15_gram2_right_eq : splitChild? row27020Orientation.signs box27020_15_gram2_run0 0 0 3 7 (95803758826657) true = box27020_15_gram2_right := by decide +kernel

private def box27020_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_15_gram3_run0 : Option (Grid 12) := box27020_15_gram3_run0Rows.map Grid.ofRows
private theorem box27020_15_gram3_run0_eq : (box27020_15_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_15_gram3_run0 := by decide +kernel

private theorem box27020_15_gram3_run : box27020_15_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_15_gram3_run0 :=
  box27020_15_gram3_run0_eq

private def box27020_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram3_run0 0 0 1 7 (-78994945089240) false).map Grid.toRows)
private def box27020_15_gram3_left : Option (Grid 12) := box27020_15_gram3_leftRows.map Grid.ofRows
private theorem box27020_15_gram3_left_eq : splitChild? row27020Orientation.signs box27020_15_gram3_run0 0 0 1 7 (-78994945089240) false = box27020_15_gram3_left := by decide +kernel

private def box27020_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram3_run0 0 0 1 7 (-78994945089240) true).map Grid.toRows)
private def box27020_15_gram3_right : Option (Grid 12) := box27020_15_gram3_rightRows.map Grid.ofRows
private theorem box27020_15_gram3_right_eq : splitChild? row27020Orientation.signs box27020_15_gram3_run0 0 0 1 7 (-78994945089240) true = box27020_15_gram3_right := by decide +kernel

private def box27020_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram3_left.bind (run row27020Orientation.signs 7 0xb175b597975396a7b187a7817451))).map Grid.toRows)
private def box27020_15_gram4_run0 : Option (Grid 12) := box27020_15_gram4_run0Rows.map Grid.ofRows
private theorem box27020_15_gram4_run0_eq : (box27020_15_gram3_left.bind (run row27020Orientation.signs 7 0xb175b597975396a7b187a7817451)) = box27020_15_gram4_run0 := by decide +kernel

private theorem box27020_15_gram4_run : box27020_15_gram3_left.bind (run row27020Orientation.signs 7 0xb175b597975396a7b187a7817451) = box27020_15_gram4_run0 :=
  box27020_15_gram4_run0_eq

private def box27020_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram4_run0 0 0 3 7 (62840065390129) false).map Grid.toRows)
private def box27020_15_gram4_left : Option (Grid 12) := box27020_15_gram4_leftRows.map Grid.ofRows
private theorem box27020_15_gram4_left_eq : splitChild? row27020Orientation.signs box27020_15_gram4_run0 0 0 3 7 (62840065390129) false = box27020_15_gram4_left := by decide +kernel

private def box27020_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram4_run0 0 0 3 7 (62840065390129) true).map Grid.toRows)
private def box27020_15_gram4_right : Option (Grid 12) := box27020_15_gram4_rightRows.map Grid.ofRows
private theorem box27020_15_gram4_right_eq : splitChild? row27020Orientation.signs box27020_15_gram4_run0 0 0 3 7 (62840065390129) true = box27020_15_gram4_right := by decide +kernel

private theorem box27020_15_gram5_run : box27020_15_gram4_left.bind (run row27020Orientation.signs 0 0x0) = box27020_15_gram4_left :=
  run_from_zero row27020Orientation.signs 0 box27020_15_gram4_left

private def box27020_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram4_left 0 0 1 7 (-97411121230998) false).map Grid.toRows)
private def box27020_15_gram5_left : Option (Grid 12) := box27020_15_gram5_leftRows.map Grid.ofRows
private theorem box27020_15_gram5_left_eq : splitChild? row27020Orientation.signs box27020_15_gram4_left 0 0 1 7 (-97411121230998) false = box27020_15_gram5_left := by decide +kernel

private def box27020_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram4_left 0 0 1 7 (-97411121230998) true).map Grid.toRows)
private def box27020_15_gram5_right : Option (Grid 12) := box27020_15_gram5_rightRows.map Grid.ofRows
private theorem box27020_15_gram5_right_eq : splitChild? row27020Orientation.signs box27020_15_gram4_left 0 0 1 7 (-97411121230998) true = box27020_15_gram5_right := by decide +kernel

private def box27020_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram5_left.bind (run row27020Orientation.signs 24 0x319491a29372213032b792b6b39497a29352b4719341321096a792a7a287b18792b6b28621a5a1759174a78182717431))).map Grid.toRows)
private def box27020_15_gram6_run0 : Option (Grid 12) := box27020_15_gram6_run0Rows.map Grid.ofRows
private theorem box27020_15_gram6_run0_eq : (box27020_15_gram5_left.bind (run row27020Orientation.signs 24 0x319491a29372213032b792b6b39497a29352b4719341321096a792a7a287b18792b6b28621a5a1759174a78182717431)) = box27020_15_gram6_run0 := by decide +kernel

private theorem box27020_15_gram6_run : box27020_15_gram5_left.bind (run row27020Orientation.signs 24 0x319491a29372213032b792b6b39497a29352b4719341321096a792a7a287b18792b6b28621a5a1759174a78182717431) = box27020_15_gram6_run0 :=
  box27020_15_gram6_run0_eq

def box27020_15_gram6 : Tree 12 := .close 24 0x319491a29372213032b792b6b39497a29352b4719341321096a792a7a287b18792b6b28621a5a1759174a78182717431
private theorem box27020_15_gram6_checked : box27020_15_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_15_gram6_run (by decide +kernel)

private def box27020_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram5_right.bind (run row27020Orientation.signs 32 0x90729042973292713271934132404230213042b732b792b6b3949174b25492534253905393525491b4719751974193415341504142b796a7b59792b6b1749174b2544253b4715471537197517451974174317031))).map Grid.toRows)
private def box27020_15_gram7_run0 : Option (Grid 12) := box27020_15_gram7_run0Rows.map Grid.ofRows
private theorem box27020_15_gram7_run0_eq : (box27020_15_gram5_right.bind (run row27020Orientation.signs 32 0x90729042973292713271934132404230213042b732b792b6b3949174b25492534253905393525491b4719751974193415341504142b796a7b59792b6b1749174b2544253b4715471537197517451974174317031)) = box27020_15_gram7_run0 := by decide +kernel

private def box27020_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram7_run0.bind (run row27020Orientation.signs 10 0x90729042973292713271934132404230213042b7))).map Grid.toRows)
private def box27020_15_gram7_run32 : Option (Grid 12) := box27020_15_gram7_run32Rows.map Grid.ofRows
private theorem box27020_15_gram7_run32_eq : (box27020_15_gram7_run0.bind (run row27020Orientation.signs 10 0x90729042973292713271934132404230213042b7)) = box27020_15_gram7_run32 := by decide +kernel

private theorem box27020_15_gram7_run : box27020_15_gram5_right.bind (run row27020Orientation.signs 42 0x90729042973292713271934132404230213042b732b792b6b3949174b25492534253905393525491b4719751974193415341504142b796a7b59792b6b1749174b2544253b4715471537197517451974174317031) = box27020_15_gram7_run32 :=
  run_from_eq row27020Orientation.signs 32 10 0x90729042973292713271934132404230213042b732b792b6b3949174b25492534253905393525491b4719751974193415341504142b796a7b59792b6b1749174b2544253b4715471537197517451974174317031 box27020_15_gram7_run0_eq (box27020_15_gram7_run32_eq)

def box27020_15_gram7 : Tree 12 := .close 42 0x90729042973292713271934132404230213042b732b792b6b3949174b25492534253905393525491b4719751974193415341504142b796a7b59792b6b1749174b2544253b4715471537197517451974174317031
private theorem box27020_15_gram7_checked : box27020_15_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_15_gram7_run (by decide +kernel)

def box27020_15_gram5 : Tree 12 := .split 0 0x0 1 7 (-97411121230998) box27020_15_gram6 box27020_15_gram7
private theorem box27020_15_gram5_checked : box27020_15_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_15_gram5_run box27020_15_gram5_left_eq box27020_15_gram5_right_eq box27020_15_gram6_checked box27020_15_gram7_checked

private def box27020_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram4_right.bind (run row27020Orientation.signs 32 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b4539143b352935254919341534150415021213032b7b394b453b2539143549193419143b35293529341534154103210b59792b6b394b5739753b453b2539143b3529352549192b6b394b573b453b253b35293529341502121303210b59792b691549753b253b372935221305410321092b6b375b25350212130b597b37597533271))).map Grid.toRows)
private def box27020_15_gram8_run0 : Option (Grid 12) := box27020_15_gram8_run0Rows.map Grid.ofRows
private theorem box27020_15_gram8_run0_eq : (box27020_15_gram4_right.bind (run row27020Orientation.signs 32 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b4539143b352935254919341534150415021213032b7b394b453b2539143549193419143b35293529341534154103210b59792b6b394b5739753b453b2539143b3529352549192b6b394b573b453b253b35293529341502121303210b59792b691549753b253b372935221305410321092b6b375b25350212130b597b37597533271)) = box27020_15_gram8_run0 := by decide +kernel

private def box27020_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram8_run0.bind (run row27020Orientation.signs 32 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b4539143b352935254919341534150415021213032b7b394b453b2539143549193419143b35293529341534154103210b59792b6b394b5739753b453b2539143b352))).map Grid.toRows)
private def box27020_15_gram8_run32 : Option (Grid 12) := box27020_15_gram8_run32Rows.map Grid.ofRows
private theorem box27020_15_gram8_run32_eq : (box27020_15_gram8_run0.bind (run row27020Orientation.signs 32 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b4539143b352935254919341534150415021213032b7b394b453b2539143549193419143b35293529341534154103210b59792b6b394b5739753b453b2539143b352)) = box27020_15_gram8_run32 := by decide +kernel

private def box27020_15_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram8_run32.bind (run row27020Orientation.signs 19 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b453))).map Grid.toRows)
private def box27020_15_gram8_run64 : Option (Grid 12) := box27020_15_gram8_run64Rows.map Grid.ofRows
private theorem box27020_15_gram8_run64_eq : (box27020_15_gram8_run32.bind (run row27020Orientation.signs 19 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b453)) = box27020_15_gram8_run64 := by decide +kernel

private theorem box27020_15_gram8_run : box27020_15_gram4_right.bind (run row27020Orientation.signs 83 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b4539143b352935254919341534150415021213032b7b394b453b2539143549193419143b35293529341534154103210b59792b6b394b5739753b453b2539143b3529352549192b6b394b573b453b253b35293529341502121303210b59792b691549753b253b372935221305410321092b6b375b25350212130b597b37597533271) = box27020_15_gram8_run64 :=
  run_from_eq row27020Orientation.signs 32 51 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b4539143b352935254919341534150415021213032b7b394b453b2539143549193419143b35293529341534154103210b59792b6b394b5739753b453b2539143b3529352549192b6b394b573b453b253b35293529341502121303210b59792b691549753b253b372935221305410321092b6b375b25350212130b597b37597533271 box27020_15_gram8_run0_eq (run_from_eq row27020Orientation.signs 32 19 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b4539143b352935254919341534150415021213032b7b394b453b2539143549193419143b35293529341534154103210b59792b6b394b5739753b453b2539143b352 box27020_15_gram8_run32_eq (box27020_15_gram8_run64_eq))

def box27020_15_gram8 : Tree 12 := .close 83 0x31949372927192312130321032b7b3949753b45393415341932121305410321032b7b394b4539143b352935254919341534150415021213032b7b394b453b2539143549193419143b35293529341534154103210b59792b6b394b5739753b453b2539143b3529352549192b6b394b573b453b253b35293529341502121303210b59792b691549753b253b372935221305410321092b6b375b25350212130b597b37597533271
private theorem box27020_15_gram8_checked : box27020_15_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27020_15_gram8_run (by decide +kernel)

def box27020_15_gram4 : Tree 12 := .split 7 0xb175b597975396a7b187a7817451 3 7 (62840065390129) box27020_15_gram5 box27020_15_gram8
private theorem box27020_15_gram4_checked : box27020_15_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_15_gram4_run box27020_15_gram4_left_eq box27020_15_gram4_right_eq box27020_15_gram5_checked box27020_15_gram8_checked

private def box27020_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram3_right.bind (run row27020Orientation.signs 32 0xb09490439372b0729072927170419031972193212130321021b73295b175b1949174b453b35254913291975174519341b59792b69174b354b054b2539253b4527052549197517451b05193415341504142b7b59792b6b175b3949174b2544253b45254919371975193417341534142b7b597b495917442535471975174517431))).map Grid.toRows)
private def box27020_15_gram9_run0 : Option (Grid 12) := box27020_15_gram9_run0Rows.map Grid.ofRows
private theorem box27020_15_gram9_run0_eq : (box27020_15_gram3_right.bind (run row27020Orientation.signs 32 0xb09490439372b0729072927170419031972193212130321021b73295b175b1949174b453b35254913291975174519341b59792b69174b354b054b2539253b4527052549197517451b05193415341504142b7b59792b6b175b3949174b2544253b45254919371975193417341534142b7b597b495917442535471975174517431)) = box27020_15_gram9_run0 := by decide +kernel

private def box27020_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram9_run0.bind (run row27020Orientation.signs 32 0xb09490439372b0729072927170419031972193212130321021b73295b175b1949174b453b35254913291975174519341b59792b69174b354b054b2539253b452))).map Grid.toRows)
private def box27020_15_gram9_run32 : Option (Grid 12) := box27020_15_gram9_run32Rows.map Grid.ofRows
private theorem box27020_15_gram9_run32_eq : (box27020_15_gram9_run0.bind (run row27020Orientation.signs 32 0xb09490439372b0729072927170419031972193212130321021b73295b175b1949174b453b35254913291975174519341b59792b69174b354b054b2539253b452)) = box27020_15_gram9_run32 := by decide +kernel

private theorem box27020_15_gram9_run : box27020_15_gram3_right.bind (run row27020Orientation.signs 64 0xb09490439372b0729072927170419031972193212130321021b73295b175b1949174b453b35254913291975174519341b59792b69174b354b054b2539253b4527052549197517451b05193415341504142b7b59792b6b175b3949174b2544253b45254919371975193417341534142b7b597b495917442535471975174517431) = box27020_15_gram9_run32 :=
  run_from_eq row27020Orientation.signs 32 32 0xb09490439372b0729072927170419031972193212130321021b73295b175b1949174b453b35254913291975174519341b59792b69174b354b054b2539253b4527052549197517451b05193415341504142b7b59792b6b175b3949174b2544253b45254919371975193417341534142b7b597b495917442535471975174517431 box27020_15_gram9_run0_eq (box27020_15_gram9_run32_eq)

def box27020_15_gram9 : Tree 12 := .close 64 0xb09490439372b0729072927170419031972193212130321021b73295b175b1949174b453b35254913291975174519341b59792b69174b354b054b2539253b4527052549197517451b05193415341504142b7b59792b6b175b3949174b2544253b45254919371975193417341534142b7b597b495917442535471975174517431
private theorem box27020_15_gram9_checked : box27020_15_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27020_15_gram9_run (by decide +kernel)

def box27020_15_gram3 : Tree 12 := .split 1 0xb387 1 7 (-78994945089240) box27020_15_gram4 box27020_15_gram9
private theorem box27020_15_gram3_checked : box27020_15_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_15_gram3_run box27020_15_gram3_left_eq box27020_15_gram3_right_eq box27020_15_gram4_checked box27020_15_gram9_checked

private def box27020_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram2_right.bind (run row27020Orientation.signs 32 0x92b6b253b395b3759352b59792b69753b2539352b59792b6b3959753b253935292b6b395b253935292b6b395b375b2539352b59792b6b3959753b253935292b6b375b253b597b3959753935292b6b253b37596a792a7b5979375a75397533271))).map Grid.toRows)
private def box27020_15_gram10_run0 : Option (Grid 12) := box27020_15_gram10_run0Rows.map Grid.ofRows
private theorem box27020_15_gram10_run0_eq : (box27020_15_gram2_right.bind (run row27020Orientation.signs 32 0x92b6b253b395b3759352b59792b69753b2539352b59792b6b3959753b253935292b6b395b253935292b6b395b375b2539352b59792b6b3959753b253935292b6b375b253b597b3959753935292b6b253b37596a792a7b5979375a75397533271)) = box27020_15_gram10_run0 := by decide +kernel

private def box27020_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram10_run0.bind (run row27020Orientation.signs 16 0x92b6b253b395b3759352b59792b69753b2539352b59792b6b3959753b2539352))).map Grid.toRows)
private def box27020_15_gram10_run32 : Option (Grid 12) := box27020_15_gram10_run32Rows.map Grid.ofRows
private theorem box27020_15_gram10_run32_eq : (box27020_15_gram10_run0.bind (run row27020Orientation.signs 16 0x92b6b253b395b3759352b59792b69753b2539352b59792b6b3959753b2539352)) = box27020_15_gram10_run32 := by decide +kernel

private theorem box27020_15_gram10_run : box27020_15_gram2_right.bind (run row27020Orientation.signs 48 0x92b6b253b395b3759352b59792b69753b2539352b59792b6b3959753b253935292b6b395b253935292b6b395b375b2539352b59792b6b3959753b253935292b6b375b253b597b3959753935292b6b253b37596a792a7b5979375a75397533271) = box27020_15_gram10_run32 :=
  run_from_eq row27020Orientation.signs 32 16 0x92b6b253b395b3759352b59792b69753b2539352b59792b6b3959753b253935292b6b395b253935292b6b395b375b2539352b59792b6b3959753b253935292b6b375b253b597b3959753935292b6b253b37596a792a7b5979375a75397533271 box27020_15_gram10_run0_eq (box27020_15_gram10_run32_eq)

private def box27020_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram10_run32 0 0 1 7 (-78994945089240) false).map Grid.toRows)
private def box27020_15_gram10_left : Option (Grid 12) := box27020_15_gram10_leftRows.map Grid.ofRows
private theorem box27020_15_gram10_left_eq : splitChild? row27020Orientation.signs box27020_15_gram10_run32 0 0 1 7 (-78994945089240) false = box27020_15_gram10_left := by decide +kernel

private def box27020_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram10_run32 0 0 1 7 (-78994945089240) true).map Grid.toRows)
private def box27020_15_gram10_right : Option (Grid 12) := box27020_15_gram10_rightRows.map Grid.ofRows
private theorem box27020_15_gram10_right_eq : splitChild? row27020Orientation.signs box27020_15_gram10_run32 0 0 1 7 (-78994945089240) true = box27020_15_gram10_right := by decide +kernel

private def box27020_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram10_left.bind (run row27020Orientation.signs 15 0x31949372917292719231932173212130321092b62173b253b37232717341))).map Grid.toRows)
private def box27020_15_gram11_run0 : Option (Grid 12) := box27020_15_gram11_run0Rows.map Grid.ofRows
private theorem box27020_15_gram11_run0_eq : (box27020_15_gram10_left.bind (run row27020Orientation.signs 15 0x31949372917292719231932173212130321092b62173b253b37232717341)) = box27020_15_gram11_run0 := by decide +kernel

private theorem box27020_15_gram11_run : box27020_15_gram10_left.bind (run row27020Orientation.signs 15 0x31949372917292719231932173212130321092b62173b253b37232717341) = box27020_15_gram11_run0 :=
  box27020_15_gram11_run0_eq

def box27020_15_gram11 : Tree 12 := .close 15 0x31949372917292719231932173212130321092b62173b253b37232717341
private theorem box27020_15_gram11_checked : box27020_15_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_15_gram11_run (by decide +kernel)

private def box27020_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram10_right.bind (run row27020Orientation.signs 32 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b25393525341502121305410321092b6b3953295b253935250212130321092b6b3953295b25392539352213092b6b3953295b2539352321092b6b3953295b25393522150321092b6b395b253935250212150321092b6b395b25393525021215092b6b395b375b175b25493527052425150419031b59792b6b2544253549197519341b597917597539352))).map Grid.toRows)
private def box27020_15_gram12_run0 : Option (Grid 12) := box27020_15_gram12_run0Rows.map Grid.ofRows
private theorem box27020_15_gram12_run0_eq : (box27020_15_gram10_right.bind (run row27020Orientation.signs 32 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b25393525341502121305410321092b6b3953295b253935250212130321092b6b3953295b25392539352213092b6b3953295b2539352321092b6b3953295b25393522150321092b6b395b253935250212150321092b6b395b25393525021215092b6b395b375b175b25493527052425150419031b59792b6b2544253549197519341b597917597539352)) = box27020_15_gram12_run0 := by decide +kernel

private def box27020_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram12_run0.bind (run row27020Orientation.signs 32 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b25393525341502121305410321092b6b3953295b253935250212130321092b6b3953295b25392539352213092b6b3953295b2539352321092b6b3953295b25393522150321092b6b395))).map Grid.toRows)
private def box27020_15_gram12_run32 : Option (Grid 12) := box27020_15_gram12_run32Rows.map Grid.ofRows
private theorem box27020_15_gram12_run32_eq : (box27020_15_gram12_run0.bind (run row27020Orientation.signs 32 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b25393525341502121305410321092b6b3953295b253935250212130321092b6b3953295b25392539352213092b6b3953295b2539352321092b6b3953295b25393522150321092b6b395)) = box27020_15_gram12_run32 := by decide +kernel

private def box27020_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram12_run32.bind (run row27020Orientation.signs 32 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b2539352534150212130))).map Grid.toRows)
private def box27020_15_gram12_run64 : Option (Grid 12) := box27020_15_gram12_run64Rows.map Grid.ofRows
private theorem box27020_15_gram12_run64_eq : (box27020_15_gram12_run32.bind (run row27020Orientation.signs 32 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b2539352534150212130)) = box27020_15_gram12_run64 := by decide +kernel

private def box27020_15_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram12_run64.bind (run row27020Orientation.signs 8 0x219792b632959753b2537092b3729352))).map Grid.toRows)
private def box27020_15_gram12_run96 : Option (Grid 12) := box27020_15_gram12_run96Rows.map Grid.ofRows
private theorem box27020_15_gram12_run96_eq : (box27020_15_gram12_run64.bind (run row27020Orientation.signs 8 0x219792b632959753b2537092b3729352)) = box27020_15_gram12_run96 := by decide +kernel

private theorem box27020_15_gram12_run : box27020_15_gram10_right.bind (run row27020Orientation.signs 104 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b25393525341502121305410321092b6b3953295b253935250212130321092b6b3953295b25392539352213092b6b3953295b2539352321092b6b3953295b25393522150321092b6b395b253935250212150321092b6b395b25393525021215092b6b395b375b175b25493527052425150419031b59792b6b2544253549197519341b597917597539352) = box27020_15_gram12_run96 :=
  run_from_eq row27020Orientation.signs 32 72 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b25393525341502121305410321092b6b3953295b253935250212130321092b6b3953295b25392539352213092b6b3953295b2539352321092b6b3953295b25393522150321092b6b395b253935250212150321092b6b395b25393525021215092b6b395b375b175b25493527052425150419031b59792b6b2544253549197519341b597917597539352 box27020_15_gram12_run0_eq (run_from_eq row27020Orientation.signs 32 40 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b25393525341502121305410321092b6b3953295b253935250212130321092b6b3953295b25392539352213092b6b3953295b2539352321092b6b3953295b25393522150321092b6b395 box27020_15_gram12_run32_eq (run_from_eq row27020Orientation.signs 32 8 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b2539352534150212130 box27020_15_gram12_run64_eq (box27020_15_gram12_run96_eq)))

private def box27020_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram12_run96 0 0 3 7 (124319574358359) false).map Grid.toRows)
private def box27020_15_gram12_left : Option (Grid 12) := box27020_15_gram12_leftRows.map Grid.ofRows
private theorem box27020_15_gram12_left_eq : splitChild? row27020Orientation.signs box27020_15_gram12_run96 0 0 3 7 (124319574358359) false = box27020_15_gram12_left := by decide +kernel

private def box27020_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_15_gram12_run96 0 0 3 7 (124319574358359) true).map Grid.toRows)
private def box27020_15_gram12_right : Option (Grid 12) := box27020_15_gram12_rightRows.map Grid.ofRows
private theorem box27020_15_gram12_right_eq : splitChild? row27020Orientation.signs box27020_15_gram12_run96 0 0 3 7 (124319574358359) true = box27020_15_gram12_right := by decide +kernel

private def box27020_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram12_left.bind (run row27020Orientation.signs 6 0x913232919231327021303210))).map Grid.toRows)
private def box27020_15_gram13_run0 : Option (Grid 12) := box27020_15_gram13_run0Rows.map Grid.ofRows
private theorem box27020_15_gram13_run0_eq : (box27020_15_gram12_left.bind (run row27020Orientation.signs 6 0x913232919231327021303210)) = box27020_15_gram13_run0 := by decide +kernel

private theorem box27020_15_gram13_run : box27020_15_gram12_left.bind (run row27020Orientation.signs 6 0x913232919231327021303210) = box27020_15_gram13_run0 :=
  box27020_15_gram13_run0_eq

def box27020_15_gram13 : Tree 12 := .close 6 0x913232919231327021303210
private theorem box27020_15_gram13_checked : box27020_15_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27020_15_gram13_run (by decide +kernel)

private def box27020_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_15_gram12_right.bind (run row27020Orientation.signs 5 0x91323271923132703210))).map Grid.toRows)
private def box27020_15_gram14_run0 : Option (Grid 12) := box27020_15_gram14_run0Rows.map Grid.ofRows
private theorem box27020_15_gram14_run0_eq : (box27020_15_gram12_right.bind (run row27020Orientation.signs 5 0x91323271923132703210)) = box27020_15_gram14_run0 := by decide +kernel

private theorem box27020_15_gram14_run : box27020_15_gram12_right.bind (run row27020Orientation.signs 5 0x91323271923132703210) = box27020_15_gram14_run0 :=
  box27020_15_gram14_run0_eq

def box27020_15_gram14 : Tree 12 := .close 5 0x91323271923132703210
private theorem box27020_15_gram14_checked : box27020_15_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27020_15_gram14_run (by decide +kernel)

def box27020_15_gram12 : Tree 12 := .split 104 0x219792b632959753b2537092b3729352b2819271905153415021213054103210b59792b673953295b37582739753b25393525341502121305410321092b6b39573953295b375b25393525341502121305410321092b6b3953295b253935250212130321092b6b3953295b25392539352213092b6b3953295b2539352321092b6b3953295b25393522150321092b6b395b253935250212150321092b6b395b25393525021215092b6b395b375b175b25493527052425150419031b59792b6b2544253549197519341b597917597539352 3 7 (124319574358359) box27020_15_gram13 box27020_15_gram14
private theorem box27020_15_gram12_checked : box27020_15_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_15_gram12_run box27020_15_gram12_left_eq box27020_15_gram12_right_eq box27020_15_gram13_checked box27020_15_gram14_checked

def box27020_15_gram10 : Tree 12 := .split 48 0x92b6b253b395b3759352b59792b69753b2539352b59792b6b3959753b253935292b6b395b253935292b6b395b375b2539352b59792b6b3959753b253935292b6b375b253b597b3959753935292b6b253b37596a792a7b5979375a75397533271 1 7 (-78994945089240) box27020_15_gram11 box27020_15_gram12
private theorem box27020_15_gram10_checked : box27020_15_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_15_gram10_run box27020_15_gram10_left_eq box27020_15_gram10_right_eq box27020_15_gram11_checked box27020_15_gram12_checked

def box27020_15_gram2 : Tree 12 := .split 8 0xb4957495541042519041502132102150 3 7 (95803758826657) box27020_15_gram3 box27020_15_gram10
private theorem box27020_15_gram2_checked : box27020_15_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_15_gram2_run box27020_15_gram2_left_eq box27020_15_gram2_right_eq box27020_15_gram3_checked box27020_15_gram10_checked

def box27020_15_gram0 : Tree 12 := .split 30 0x50415491423121504210321091545041502121505410549150415021215096a7b28691545491a78182715041b395b19571959154a152549150212150 1 7 (-115827297372755) box27020_15_gram1 box27020_15_gram2
private theorem box27020_15_gram0_checked : box27020_15_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_15_start = true :=
  Tree.checkToFrom_split_eq box27020_15_gram0_run box27020_15_gram0_left_eq box27020_15_gram0_right_eq box27020_15_gram1_checked box27020_15_gram2_checked

def box27020_15 : CoherenceTree 12 := .box box27020_15_gram0

theorem box27020_15_checked : box27020_15.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27020_15_gram0)
    box27020_15_start_eq box27020_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
