module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22006_5_start : Option (Grid 12) := box22006_5_startRows.map Grid.ofRows
private theorem box22006_5_start_eq : (some (angleStart row22006Pattern row22006Cuts (206373934487043, 206743370393976))) = box22006_5_start := by decide +kernel

private def box22006_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_start.bind (run row22006Orientation.signs 27 0x706421532130742032107064215321307420321021538051502121303210706421537490213032107385618570942153946021303210))).map Grid.toRows)
private def box22006_5_gram0_run0 : Option (Grid 12) := box22006_5_gram0_run0Rows.map Grid.ofRows
private theorem box22006_5_gram0_run0_eq : (box22006_5_start.bind (run row22006Orientation.signs 27 0x706421532130742032107064215321307420321021538051502121303210706421537490213032107385618570942153946021303210)) = box22006_5_gram0_run0 := by decide +kernel

private theorem box22006_5_gram0_run : box22006_5_start.bind (run row22006Orientation.signs 27 0x706421532130742032107064215321307420321021538051502121303210706421537490213032107385618570942153946021303210) = box22006_5_gram0_run0 :=
  box22006_5_gram0_run0_eq

private def box22006_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram0_run0 0 0 7 11 (-113944985933378) false).map Grid.toRows)
private def box22006_5_gram0_left : Option (Grid 12) := box22006_5_gram0_leftRows.map Grid.ofRows
private theorem box22006_5_gram0_left_eq : splitChild? row22006Orientation.signs box22006_5_gram0_run0 0 0 7 11 (-113944985933378) false = box22006_5_gram0_left := by decide +kernel

private def box22006_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram0_run0 0 0 7 11 (-113944985933378) true).map Grid.toRows)
private def box22006_5_gram0_right : Option (Grid 12) := box22006_5_gram0_rightRows.map Grid.ofRows
private theorem box22006_5_gram0_right_eq : splitChild? row22006Orientation.signs box22006_5_gram0_run0 0 0 7 11 (-113944985933378) true = box22006_5_gram0_right := by decide +kernel

private def box22006_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram0_left.bind (run row22006Orientation.signs 32 0x74323241423143212130321074ba427621a443a2a342a1324231b490946021307420321074a9427621a4b083807343a26072a342b0427042a1329460213074203210a397b3874276b27570642153b4a26072b762a342753270327420321073b8b4a7a3974276b275706421536072b7627532703221307420321073b8a3874276a875b2757064b76275327032742074ba73b8b397b097b27570647420))).map Grid.toRows)
private def box22006_5_gram1_run0 : Option (Grid 12) := box22006_5_gram1_run0Rows.map Grid.ofRows
private theorem box22006_5_gram1_run0_eq : (box22006_5_gram0_left.bind (run row22006Orientation.signs 32 0x74323241423143212130321074ba427621a443a2a342a1324231b490946021307420321074a9427621a4b083807343a26072a342b0427042a1329460213074203210a397b3874276b27570642153b4a26072b762a342753270327420321073b8b4a7a3974276b275706421536072b7627532703221307420321073b8a3874276a875b2757064b76275327032742074ba73b8b397b097b27570647420)) = box22006_5_gram1_run0 := by decide +kernel

private def box22006_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram1_run0.bind (run row22006Orientation.signs 32 0x74323241423143212130321074ba427621a443a2a342a1324231b490946021307420321074a9427621a4b083807343a26072a342b0427042a1329460213074203210a397b3874276b27570642153b4a26072b762a342753270327420))).map Grid.toRows)
private def box22006_5_gram1_run32 : Option (Grid 12) := box22006_5_gram1_run32Rows.map Grid.ofRows
private theorem box22006_5_gram1_run32_eq : (box22006_5_gram1_run0.bind (run row22006Orientation.signs 32 0x74323241423143212130321074ba427621a443a2a342a1324231b490946021307420321074a9427621a4b083807343a26072a342b0427042a1329460213074203210a397b3874276b27570642153b4a26072b762a342753270327420)) = box22006_5_gram1_run32 := by decide +kernel

private def box22006_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram1_run32.bind (run row22006Orientation.signs 14 0x74323241423143212130321074ba427621a443a2a342a1324231b490))).map Grid.toRows)
private def box22006_5_gram1_run64 : Option (Grid 12) := box22006_5_gram1_run64Rows.map Grid.ofRows
private theorem box22006_5_gram1_run64_eq : (box22006_5_gram1_run32.bind (run row22006Orientation.signs 14 0x74323241423143212130321074ba427621a443a2a342a1324231b490)) = box22006_5_gram1_run64 := by decide +kernel

private theorem box22006_5_gram1_run : box22006_5_gram0_left.bind (run row22006Orientation.signs 78 0x74323241423143212130321074ba427621a443a2a342a1324231b490946021307420321074a9427621a4b083807343a26072a342b0427042a1329460213074203210a397b3874276b27570642153b4a26072b762a342753270327420321073b8b4a7a3974276b275706421536072b7627532703221307420321073b8a3874276a875b2757064b76275327032742074ba73b8b397b097b27570647420) = box22006_5_gram1_run64 :=
  run_from_eq row22006Orientation.signs 32 46 0x74323241423143212130321074ba427621a443a2a342a1324231b490946021307420321074a9427621a4b083807343a26072a342b0427042a1329460213074203210a397b3874276b27570642153b4a26072b762a342753270327420321073b8b4a7a3974276b275706421536072b7627532703221307420321073b8a3874276a875b2757064b76275327032742074ba73b8b397b097b27570647420 box22006_5_gram1_run0_eq (run_from_eq row22006Orientation.signs 32 14 0x74323241423143212130321074ba427621a443a2a342a1324231b490946021307420321074a9427621a4b083807343a26072a342b0427042a1329460213074203210a397b3874276b27570642153b4a26072b762a342753270327420 box22006_5_gram1_run32_eq (box22006_5_gram1_run64_eq))

def box22006_5_gram1 : Tree 12 := .close 78 0x74323241423143212130321074ba427621a443a2a342a1324231b490946021307420321074a9427621a4b083807343a26072a342b0427042a1329460213074203210a397b3874276b27570642153b4a26072b762a342753270327420321073b8b4a7a3974276b275706421536072b7627532703221307420321073b8a3874276a875b2757064b76275327032742074ba73b8b397b097b27570647420
private theorem box22006_5_gram1_checked : box22006_5_gram1.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box22006_5_gram1_run (by decide +kernel)

private def box22006_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram0_right.bind (run row22006Orientation.signs 23 0x63722130321084a7825321532130742032107064215321307420321070642153213074203210a8b7215321303210))).map Grid.toRows)
private def box22006_5_gram2_run0 : Option (Grid 12) := box22006_5_gram2_run0Rows.map Grid.ofRows
private theorem box22006_5_gram2_run0_eq : (box22006_5_gram0_right.bind (run row22006Orientation.signs 23 0x63722130321084a7825321532130742032107064215321307420321070642153213074203210a8b7215321303210)) = box22006_5_gram2_run0 := by decide +kernel

private theorem box22006_5_gram2_run : box22006_5_gram0_right.bind (run row22006Orientation.signs 23 0x63722130321084a7825321532130742032107064215321307420321070642153213074203210a8b7215321303210) = box22006_5_gram2_run0 :=
  box22006_5_gram2_run0_eq

private def box22006_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram2_run0 0 0 6 11 (99553524653255) false).map Grid.toRows)
private def box22006_5_gram2_left : Option (Grid 12) := box22006_5_gram2_leftRows.map Grid.ofRows
private theorem box22006_5_gram2_left_eq : splitChild? row22006Orientation.signs box22006_5_gram2_run0 0 0 6 11 (99553524653255) false = box22006_5_gram2_left := by decide +kernel

private def box22006_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram2_run0 0 0 6 11 (99553524653255) true).map Grid.toRows)
private def box22006_5_gram2_right : Option (Grid 12) := box22006_5_gram2_rightRows.map Grid.ofRows
private theorem box22006_5_gram2_right_eq : splitChild? row22006Orientation.signs box22006_5_gram2_run0 0 0 6 11 (99553524653255) true = box22006_5_gram2_right := by decide +kernel

private theorem box22006_5_gram3_run : box22006_5_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_5_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_5_gram2_left

private def box22006_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram2_left 0 0 7 11 (-67545793703079) false).map Grid.toRows)
private def box22006_5_gram3_left : Option (Grid 12) := box22006_5_gram3_leftRows.map Grid.ofRows
private theorem box22006_5_gram3_left_eq : splitChild? row22006Orientation.signs box22006_5_gram2_left 0 0 7 11 (-67545793703079) false = box22006_5_gram3_left := by decide +kernel

private def box22006_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram2_left 0 0 7 11 (-67545793703079) true).map Grid.toRows)
private def box22006_5_gram3_right : Option (Grid 12) := box22006_5_gram3_rightRows.map Grid.ofRows
private theorem box22006_5_gram3_right_eq : splitChild? row22006Orientation.signs box22006_5_gram2_left 0 0 7 11 (-67545793703079) true = box22006_5_gram3_right := by decide +kernel

private theorem box22006_5_gram4_run : box22006_5_gram3_left.bind (run row22006Orientation.signs 0 0x0) = box22006_5_gram3_left :=
  run_from_zero row22006Orientation.signs 0 box22006_5_gram3_left

private def box22006_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram3_left 0 0 6 11 (60350063063017) false).map Grid.toRows)
private def box22006_5_gram4_left : Option (Grid 12) := box22006_5_gram4_leftRows.map Grid.ofRows
private theorem box22006_5_gram4_left_eq : splitChild? row22006Orientation.signs box22006_5_gram3_left 0 0 6 11 (60350063063017) false = box22006_5_gram4_left := by decide +kernel

private def box22006_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram3_left 0 0 6 11 (60350063063017) true).map Grid.toRows)
private def box22006_5_gram4_right : Option (Grid 12) := box22006_5_gram4_rightRows.map Grid.ofRows
private theorem box22006_5_gram4_right_eq : splitChild? row22006Orientation.signs box22006_5_gram3_left 0 0 6 11 (60350063063017) true = box22006_5_gram4_right := by decide +kernel

private def box22006_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram4_left.bind (run row22006Orientation.signs 1 0xb096))).map Grid.toRows)
private def box22006_5_gram5_run0 : Option (Grid 12) := box22006_5_gram5_run0Rows.map Grid.ofRows
private theorem box22006_5_gram5_run0_eq : (box22006_5_gram4_left.bind (run row22006Orientation.signs 1 0xb096)) = box22006_5_gram5_run0 := by decide +kernel

private theorem box22006_5_gram5_run : box22006_5_gram4_left.bind (run row22006Orientation.signs 1 0xb096) = box22006_5_gram5_run0 :=
  box22006_5_gram5_run0_eq

private def box22006_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram5_run0 0 0 7 11 (-90745389818229) false).map Grid.toRows)
private def box22006_5_gram5_left : Option (Grid 12) := box22006_5_gram5_leftRows.map Grid.ofRows
private theorem box22006_5_gram5_left_eq : splitChild? row22006Orientation.signs box22006_5_gram5_run0 0 0 7 11 (-90745389818229) false = box22006_5_gram5_left := by decide +kernel

private def box22006_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram5_run0 0 0 7 11 (-90745389818229) true).map Grid.toRows)
private def box22006_5_gram5_right : Option (Grid 12) := box22006_5_gram5_rightRows.map Grid.ofRows
private theorem box22006_5_gram5_right_eq : splitChild? row22006Orientation.signs box22006_5_gram5_run0 0 0 7 11 (-90745389818229) true = box22006_5_gram5_right := by decide +kernel

private def box22006_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram5_left.bind (run row22006Orientation.signs 16 0x8421824084a74276806484ba74ba84b6b460b086b083b38773b8a8b7b4a7b397))).map Grid.toRows)
private def box22006_5_gram6_run0 : Option (Grid 12) := box22006_5_gram6_run0Rows.map Grid.ofRows
private theorem box22006_5_gram6_run0_eq : (box22006_5_gram5_left.bind (run row22006Orientation.signs 16 0x8421824084a74276806484ba74ba84b6b460b086b083b38773b8a8b7b4a7b397)) = box22006_5_gram6_run0 := by decide +kernel

private theorem box22006_5_gram6_run : box22006_5_gram5_left.bind (run row22006Orientation.signs 16 0x8421824084a74276806484ba74ba84b6b460b086b083b38773b8a8b7b4a7b397) = box22006_5_gram6_run0 :=
  box22006_5_gram6_run0_eq

def box22006_5_gram6 : Tree 12 := .close 16 0x8421824084a74276806484ba74ba84b6b460b086b083b38773b8a8b7b4a7b397
private theorem box22006_5_gram6_checked : box22006_5_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box22006_5_gram6_run (by decide +kernel)

private def box22006_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram5_right.bind (run row22006Orientation.signs 29 0x824184212130321084bab4a74276218482748421b4608460742084a7b0864276806484ba74ba86a7b460a6b784a7b086b052a6b8a8b7b4a7b276))).map Grid.toRows)
private def box22006_5_gram7_run0 : Option (Grid 12) := box22006_5_gram7_run0Rows.map Grid.ofRows
private theorem box22006_5_gram7_run0_eq : (box22006_5_gram5_right.bind (run row22006Orientation.signs 29 0x824184212130321084bab4a74276218482748421b4608460742084a7b0864276806484ba74ba86a7b460a6b784a7b086b052a6b8a8b7b4a7b276)) = box22006_5_gram7_run0 := by decide +kernel

private theorem box22006_5_gram7_run : box22006_5_gram5_right.bind (run row22006Orientation.signs 29 0x824184212130321084bab4a74276218482748421b4608460742084a7b0864276806484ba74ba86a7b460a6b784a7b086b052a6b8a8b7b4a7b276) = box22006_5_gram7_run0 :=
  box22006_5_gram7_run0_eq

def box22006_5_gram7 : Tree 12 := .close 29 0x824184212130321084bab4a74276218482748421b4608460742084a7b0864276806484ba74ba86a7b460a6b784a7b086b052a6b8a8b7b4a7b276
private theorem box22006_5_gram7_checked : box22006_5_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box22006_5_gram7_run (by decide +kernel)

def box22006_5_gram5 : Tree 12 := .split 1 0xb096 7 11 (-90745389818229) box22006_5_gram6 box22006_5_gram7
private theorem box22006_5_gram5_checked : box22006_5_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_5_gram5_run box22006_5_gram5_left_eq box22006_5_gram5_right_eq box22006_5_gram6_checked box22006_5_gram7_checked

private def box22006_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram4_right.bind (run row22006Orientation.signs 1 0x84b6))).map Grid.toRows)
private def box22006_5_gram8_run0 : Option (Grid 12) := box22006_5_gram8_run0Rows.map Grid.ofRows
private theorem box22006_5_gram8_run0_eq : (box22006_5_gram4_right.bind (run row22006Orientation.signs 1 0x84b6)) = box22006_5_gram8_run0 := by decide +kernel

private theorem box22006_5_gram8_run : box22006_5_gram4_right.bind (run row22006Orientation.signs 1 0x84b6) = box22006_5_gram8_run0 :=
  box22006_5_gram8_run0_eq

private def box22006_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram8_run0 0 0 7 11 (-90745389818229) false).map Grid.toRows)
private def box22006_5_gram8_left : Option (Grid 12) := box22006_5_gram8_leftRows.map Grid.ofRows
private theorem box22006_5_gram8_left_eq : splitChild? row22006Orientation.signs box22006_5_gram8_run0 0 0 7 11 (-90745389818229) false = box22006_5_gram8_left := by decide +kernel

private def box22006_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram8_run0 0 0 7 11 (-90745389818229) true).map Grid.toRows)
private def box22006_5_gram8_right : Option (Grid 12) := box22006_5_gram8_rightRows.map Grid.ofRows
private theorem box22006_5_gram8_right_eq : splitChild? row22006Orientation.signs box22006_5_gram8_run0 0 0 7 11 (-90745389818229) true = box22006_5_gram8_right := by decide +kernel

private def box22006_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram8_left.bind (run row22006Orientation.signs 17 0x631061848064b083b04284a7b09761858064706484a2a8b765b7b4a7b39774b6b276))).map Grid.toRows)
private def box22006_5_gram9_run0 : Option (Grid 12) := box22006_5_gram9_run0Rows.map Grid.ofRows
private theorem box22006_5_gram9_run0_eq : (box22006_5_gram8_left.bind (run row22006Orientation.signs 17 0x631061848064b083b04284a7b09761858064706484a2a8b765b7b4a7b39774b6b276)) = box22006_5_gram9_run0 := by decide +kernel

private theorem box22006_5_gram9_run : box22006_5_gram8_left.bind (run row22006Orientation.signs 17 0x631061848064b083b04284a7b09761858064706484a2a8b765b7b4a7b39774b6b276) = box22006_5_gram9_run0 :=
  box22006_5_gram9_run0_eq

private def box22006_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram9_run0 0 0 6 11 (79951793858136) false).map Grid.toRows)
private def box22006_5_gram9_left : Option (Grid 12) := box22006_5_gram9_leftRows.map Grid.ofRows
private theorem box22006_5_gram9_left_eq : splitChild? row22006Orientation.signs box22006_5_gram9_run0 0 0 6 11 (79951793858136) false = box22006_5_gram9_left := by decide +kernel

private def box22006_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram9_run0 0 0 6 11 (79951793858136) true).map Grid.toRows)
private def box22006_5_gram9_right : Option (Grid 12) := box22006_5_gram9_rightRows.map Grid.ofRows
private theorem box22006_5_gram9_right_eq : splitChild? row22006Orientation.signs box22006_5_gram9_run0 0 0 6 11 (79951793858136) true = box22006_5_gram9_right := by decide +kernel

private def box22006_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram9_left.bind (run row22006Orientation.signs 21 0x8241842182402130321084bab4a774b6429682a42184b460846086b784a784b674b692b6b096b086b276))).map Grid.toRows)
private def box22006_5_gram10_run0 : Option (Grid 12) := box22006_5_gram10_run0Rows.map Grid.ofRows
private theorem box22006_5_gram10_run0_eq : (box22006_5_gram9_left.bind (run row22006Orientation.signs 21 0x8241842182402130321084bab4a774b6429682a42184b460846086b784a784b674b692b6b096b086b276)) = box22006_5_gram10_run0 := by decide +kernel

private theorem box22006_5_gram10_run : box22006_5_gram9_left.bind (run row22006Orientation.signs 21 0x8241842182402130321084bab4a774b6429682a42184b460846086b784a784b674b692b6b096b086b276) = box22006_5_gram10_run0 :=
  box22006_5_gram10_run0_eq

def box22006_5_gram10 : Tree 12 := .close 21 0x8241842182402130321084bab4a774b6429682a42184b460846086b784a784b674b692b6b096b086b276
private theorem box22006_5_gram10_checked : box22006_5_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box22006_5_gram10_run (by decide +kernel)

private def box22006_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram9_right.bind (run row22006Orientation.signs 4 0x3160613063b9b386))).map Grid.toRows)
private def box22006_5_gram11_run0 : Option (Grid 12) := box22006_5_gram11_run0Rows.map Grid.ofRows
private theorem box22006_5_gram11_run0_eq : (box22006_5_gram9_right.bind (run row22006Orientation.signs 4 0x3160613063b9b386)) = box22006_5_gram11_run0 := by decide +kernel

private theorem box22006_5_gram11_run : box22006_5_gram9_right.bind (run row22006Orientation.signs 4 0x3160613063b9b386) = box22006_5_gram11_run0 :=
  box22006_5_gram11_run0_eq

def box22006_5_gram11 : Tree 12 := .close 4 0x3160613063b9b386
private theorem box22006_5_gram11_checked : box22006_5_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box22006_5_gram11_run (by decide +kernel)

def box22006_5_gram9 : Tree 12 := .split 17 0x631061848064b083b04284a7b09761858064706484a2a8b765b7b4a7b39774b6b276 6 11 (79951793858136) box22006_5_gram10 box22006_5_gram11
private theorem box22006_5_gram9_checked : box22006_5_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box22006_5_gram9_run box22006_5_gram9_left_eq box22006_5_gram9_right_eq box22006_5_gram10_checked box22006_5_gram11_checked

private def box22006_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram8_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_5_gram12_run0 : Option (Grid 12) := box22006_5_gram12_run0Rows.map Grid.ofRows
private theorem box22006_5_gram12_run0_eq : (box22006_5_gram8_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_5_gram12_run0 := by decide +kernel

private theorem box22006_5_gram12_run : box22006_5_gram8_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_5_gram12_run0 :=
  box22006_5_gram12_run0_eq

private def box22006_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram12_run0 0 0 6 11 (79951793858136) false).map Grid.toRows)
private def box22006_5_gram12_left : Option (Grid 12) := box22006_5_gram12_leftRows.map Grid.ofRows
private theorem box22006_5_gram12_left_eq : splitChild? row22006Orientation.signs box22006_5_gram12_run0 0 0 6 11 (79951793858136) false = box22006_5_gram12_left := by decide +kernel

private def box22006_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_5_gram12_run0 0 0 6 11 (79951793858136) true).map Grid.toRows)
private def box22006_5_gram12_right : Option (Grid 12) := box22006_5_gram12_rightRows.map Grid.ofRows
private theorem box22006_5_gram12_right_eq : splitChild? row22006Orientation.signs box22006_5_gram12_run0 0 0 6 11 (79951793858136) true = box22006_5_gram12_right := by decide +kernel

private def box22006_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram12_left.bind (run row22006Orientation.signs 32 0x8064865484a265828462803254814281824182402130321084bab476427621848064b46084ba74bab4a774b6b0969083b46098b6b096b0868064b052846086b782b798a7b276))).map Grid.toRows)
private def box22006_5_gram13_run0 : Option (Grid 12) := box22006_5_gram13_run0Rows.map Grid.ofRows
private theorem box22006_5_gram13_run0_eq : (box22006_5_gram12_left.bind (run row22006Orientation.signs 32 0x8064865484a265828462803254814281824182402130321084bab476427621848064b46084ba74bab4a774b6b0969083b46098b6b096b0868064b052846086b782b798a7b276)) = box22006_5_gram13_run0 := by decide +kernel

private def box22006_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram13_run0.bind (run row22006Orientation.signs 3 0x8064865484a2))).map Grid.toRows)
private def box22006_5_gram13_run32 : Option (Grid 12) := box22006_5_gram13_run32Rows.map Grid.ofRows
private theorem box22006_5_gram13_run32_eq : (box22006_5_gram13_run0.bind (run row22006Orientation.signs 3 0x8064865484a2)) = box22006_5_gram13_run32 := by decide +kernel

private theorem box22006_5_gram13_run : box22006_5_gram12_left.bind (run row22006Orientation.signs 35 0x8064865484a265828462803254814281824182402130321084bab476427621848064b46084ba74bab4a774b6b0969083b46098b6b096b0868064b052846086b782b798a7b276) = box22006_5_gram13_run32 :=
  run_from_eq row22006Orientation.signs 32 3 0x8064865484a265828462803254814281824182402130321084bab476427621848064b46084ba74bab4a774b6b0969083b46098b6b096b0868064b052846086b782b798a7b276 box22006_5_gram13_run0_eq (box22006_5_gram13_run32_eq)

def box22006_5_gram13 : Tree 12 := .close 35 0x8064865484a265828462803254814281824182402130321084bab476427621848064b46084ba74bab4a774b6b0969083b46098b6b096b0868064b052846086b782b798a7b276
private theorem box22006_5_gram13_checked : box22006_5_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box22006_5_gram13_run (by decide +kernel)

private def box22006_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram12_right.bind (run row22006Orientation.signs 27 0x31606130631063b9b3866184631084a76184613074ba63b984a774b6b49694a28460924074ba84a774b6b496429694a292b6b386b276))).map Grid.toRows)
private def box22006_5_gram14_run0 : Option (Grid 12) := box22006_5_gram14_run0Rows.map Grid.ofRows
private theorem box22006_5_gram14_run0_eq : (box22006_5_gram12_right.bind (run row22006Orientation.signs 27 0x31606130631063b9b3866184631084a76184613074ba63b984a774b6b49694a28460924074ba84a774b6b496429694a292b6b386b276)) = box22006_5_gram14_run0 := by decide +kernel

private theorem box22006_5_gram14_run : box22006_5_gram12_right.bind (run row22006Orientation.signs 27 0x31606130631063b9b3866184631084a76184613074ba63b984a774b6b49694a28460924074ba84a774b6b496429694a292b6b386b276) = box22006_5_gram14_run0 :=
  box22006_5_gram14_run0_eq

def box22006_5_gram14 : Tree 12 := .close 27 0x31606130631063b9b3866184631084a76184613074ba63b984a774b6b49694a28460924074ba84a774b6b496429694a292b6b386b276
private theorem box22006_5_gram14_checked : box22006_5_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box22006_5_gram14_run (by decide +kernel)

def box22006_5_gram12 : Tree 12 := .split 1 0xa8b7 6 11 (79951793858136) box22006_5_gram13 box22006_5_gram14
private theorem box22006_5_gram12_checked : box22006_5_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box22006_5_gram12_run box22006_5_gram12_left_eq box22006_5_gram12_right_eq box22006_5_gram13_checked box22006_5_gram14_checked

def box22006_5_gram8 : Tree 12 := .split 1 0x84b6 7 11 (-90745389818229) box22006_5_gram9 box22006_5_gram12
private theorem box22006_5_gram8_checked : box22006_5_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_5_gram8_run box22006_5_gram8_left_eq box22006_5_gram8_right_eq box22006_5_gram9_checked box22006_5_gram12_checked

def box22006_5_gram4 : Tree 12 := .split 0 0x0 6 11 (60350063063017) box22006_5_gram5 box22006_5_gram8
private theorem box22006_5_gram4_checked : box22006_5_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box22006_5_gram4_run box22006_5_gram4_left_eq box22006_5_gram4_right_eq box22006_5_gram5_checked box22006_5_gram8_checked

private def box22006_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram3_right.bind (run row22006Orientation.signs 32 0xa983a342423143212130321021a4a132423121303210a3b8b39898b7b37521a443a2a132423121303210a3b8b7a8b398a8b798b77385b37521a443a2a132423121303210a3b8b7a8b398a8b798b785b77385b37521a443a2a132a3b873b8b7a8b398a8b798b785b7b375b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7))).map Grid.toRows)
private def box22006_5_gram15_run0 : Option (Grid 12) := box22006_5_gram15_run0Rows.map Grid.ofRows
private theorem box22006_5_gram15_run0_eq : (box22006_5_gram3_right.bind (run row22006Orientation.signs 32 0xa983a342423143212130321021a4a132423121303210a3b8b39898b7b37521a443a2a132423121303210a3b8b7a8b398a8b798b77385b37521a443a2a132423121303210a3b8b7a8b398a8b798b785b77385b37521a443a2a132a3b873b8b7a8b398a8b798b785b7b375b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7)) = box22006_5_gram15_run0 := by decide +kernel

private def box22006_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram15_run0.bind (run row22006Orientation.signs 30 0xa983a342423143212130321021a4a132423121303210a3b8b39898b7b37521a443a2a132423121303210a3b8b7a8b398a8b798b77385b37521a443a2))).map Grid.toRows)
private def box22006_5_gram15_run32 : Option (Grid 12) := box22006_5_gram15_run32Rows.map Grid.ofRows
private theorem box22006_5_gram15_run32_eq : (box22006_5_gram15_run0.bind (run row22006Orientation.signs 30 0xa983a342423143212130321021a4a132423121303210a3b8b39898b7b37521a443a2a132423121303210a3b8b7a8b398a8b798b77385b37521a443a2)) = box22006_5_gram15_run32 := by decide +kernel

private theorem box22006_5_gram15_run : box22006_5_gram3_right.bind (run row22006Orientation.signs 62 0xa983a342423143212130321021a4a132423121303210a3b8b39898b7b37521a443a2a132423121303210a3b8b7a8b398a8b798b77385b37521a443a2a132423121303210a3b8b7a8b398a8b798b785b77385b37521a443a2a132a3b873b8b7a8b398a8b798b785b7b375b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7) = box22006_5_gram15_run32 :=
  run_from_eq row22006Orientation.signs 32 30 0xa983a342423143212130321021a4a132423121303210a3b8b39898b7b37521a443a2a132423121303210a3b8b7a8b398a8b798b77385b37521a443a2a132423121303210a3b8b7a8b398a8b798b785b77385b37521a443a2a132a3b873b8b7a8b398a8b798b785b7b375b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7 box22006_5_gram15_run0_eq (box22006_5_gram15_run32_eq)

def box22006_5_gram15 : Tree 12 := .close 62 0xa983a342423143212130321021a4a132423121303210a3b8b39898b7b37521a443a2a132423121303210a3b8b7a8b398a8b798b77385b37521a443a2a132423121303210a3b8b7a8b398a8b798b785b77385b37521a443a2a132a3b873b8b7a8b398a8b798b785b7b375b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7
private theorem box22006_5_gram15_checked : box22006_5_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box22006_5_gram15_run (by decide +kernel)

def box22006_5_gram3 : Tree 12 := .split 0 0x0 7 11 (-67545793703079) box22006_5_gram4 box22006_5_gram15
private theorem box22006_5_gram3_checked : box22006_5_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box22006_5_gram3_run box22006_5_gram3_left_eq box22006_5_gram3_right_eq box22006_5_gram4_checked box22006_5_gram15_checked

private def box22006_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_5_gram2_right.bind (run row22006Orientation.signs 21 0x20b8b29682a492a3a34243618460a387736561848064806361536532b68165318460613063b984b6b386))).map Grid.toRows)
private def box22006_5_gram16_run0 : Option (Grid 12) := box22006_5_gram16_run0Rows.map Grid.ofRows
private theorem box22006_5_gram16_run0_eq : (box22006_5_gram2_right.bind (run row22006Orientation.signs 21 0x20b8b29682a492a3a34243618460a387736561848064806361536532b68165318460613063b984b6b386)) = box22006_5_gram16_run0 := by decide +kernel

private theorem box22006_5_gram16_run : box22006_5_gram2_right.bind (run row22006Orientation.signs 21 0x20b8b29682a492a3a34243618460a387736561848064806361536532b68165318460613063b984b6b386) = box22006_5_gram16_run0 :=
  box22006_5_gram16_run0_eq

def box22006_5_gram16 : Tree 12 := .close 21 0x20b8b29682a492a3a34243618460a387736561848064806361536532b68165318460613063b984b6b386
private theorem box22006_5_gram16_checked : box22006_5_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box22006_5_gram16_run (by decide +kernel)

def box22006_5_gram2 : Tree 12 := .split 23 0x63722130321084a7825321532130742032107064215321307420321070642153213074203210a8b7215321303210 6 11 (99553524653255) box22006_5_gram3 box22006_5_gram16
private theorem box22006_5_gram2_checked : box22006_5_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_5_gram2_run box22006_5_gram2_left_eq box22006_5_gram2_right_eq box22006_5_gram3_checked box22006_5_gram16_checked

def box22006_5_gram0 : Tree 12 := .split 27 0x706421532130742032107064215321307420321021538051502121303210706421537490213032107385618570942153946021303210 7 11 (-113944985933378) box22006_5_gram1 box22006_5_gram2
private theorem box22006_5_gram0_checked : box22006_5_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_5_start = true :=
  Tree.checkToFrom_split_eq box22006_5_gram0_run box22006_5_gram0_left_eq box22006_5_gram0_right_eq box22006_5_gram1_checked box22006_5_gram2_checked

def box22006_5 : CoherenceTree 12 := .box box22006_5_gram0

theorem box22006_5_checked : box22006_5.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22006_5_gram0)
    box22006_5_start_eq box22006_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
