module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27020_2_start : Option (Grid 12) := box27020_2_startRows.map Grid.ofRows
private theorem box27020_2_start_eq : (some (angleStart row27020Pattern row27020Cuts (204526754952379, 204896190859312))) = box27020_2_start := by decide +kernel

private def box27020_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_start.bind (run row27020Orientation.signs 13 0x5410502121505041502121505491b19592759154a15261525491))).map Grid.toRows)
private def box27020_2_gram0_run0 : Option (Grid 12) := box27020_2_gram0_run0Rows.map Grid.ofRows
private theorem box27020_2_gram0_run0_eq : (box27020_2_start.bind (run row27020Orientation.signs 13 0x5410502121505041502121505491b19592759154a15261525491)) = box27020_2_gram0_run0 := by decide +kernel

private theorem box27020_2_gram0_run : box27020_2_start.bind (run row27020Orientation.signs 13 0x5410502121505041502121505491b19592759154a15261525491) = box27020_2_gram0_run0 :=
  box27020_2_gram0_run0_eq

private def box27020_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram0_run0 0 0 1 7 (-110324860391599) false).map Grid.toRows)
private def box27020_2_gram0_left : Option (Grid 12) := box27020_2_gram0_leftRows.map Grid.ofRows
private theorem box27020_2_gram0_left_eq : splitChild? row27020Orientation.signs box27020_2_gram0_run0 0 0 1 7 (-110324860391599) false = box27020_2_gram0_left := by decide +kernel

private def box27020_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram0_run0 0 0 1 7 (-110324860391599) true).map Grid.toRows)
private def box27020_2_gram0_right : Option (Grid 12) := box27020_2_gram0_rightRows.map Grid.ofRows
private theorem box27020_2_gram0_right_eq : splitChild? row27020Orientation.signs box27020_2_gram0_run0 0 0 1 7 (-110324860391599) true = box27020_2_gram0_right := by decide +kernel

private def box27020_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram0_left.bind (run row27020Orientation.signs 5 0xb18792a6a286a7818271))).map Grid.toRows)
private def box27020_2_gram1_run0 : Option (Grid 12) := box27020_2_gram1_run0Rows.map Grid.ofRows
private theorem box27020_2_gram1_run0_eq : (box27020_2_gram0_left.bind (run row27020Orientation.signs 5 0xb18792a6a286a7818271)) = box27020_2_gram1_run0 := by decide +kernel

private theorem box27020_2_gram1_run : box27020_2_gram0_left.bind (run row27020Orientation.signs 5 0xb18792a6a286a7818271) = box27020_2_gram1_run0 :=
  box27020_2_gram1_run0_eq

private def box27020_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram1_run0 0 0 3 7 (73601586287036) false).map Grid.toRows)
private def box27020_2_gram1_left : Option (Grid 12) := box27020_2_gram1_leftRows.map Grid.ofRows
private theorem box27020_2_gram1_left_eq : splitChild? row27020Orientation.signs box27020_2_gram1_run0 0 0 3 7 (73601586287036) false = box27020_2_gram1_left := by decide +kernel

private def box27020_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram1_run0 0 0 3 7 (73601586287036) true).map Grid.toRows)
private def box27020_2_gram1_right : Option (Grid 12) := box27020_2_gram1_rightRows.map Grid.ofRows
private theorem box27020_2_gram1_right_eq : splitChild? row27020Orientation.signs box27020_2_gram1_run0 0 0 3 7 (73601586287036) true = box27020_2_gram1_right := by decide +kernel

private def box27020_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram1_left.bind (run row27020Orientation.signs 23 0xb59797539143549193415041502121509143935254919341504132109143549193412150b3879143935293413210))).map Grid.toRows)
private def box27020_2_gram2_run0 : Option (Grid 12) := box27020_2_gram2_run0Rows.map Grid.ofRows
private theorem box27020_2_gram2_run0_eq : (box27020_2_gram1_left.bind (run row27020Orientation.signs 23 0xb59797539143549193415041502121509143935254919341504132109143549193412150b3879143935293413210)) = box27020_2_gram2_run0 := by decide +kernel

private theorem box27020_2_gram2_run : box27020_2_gram1_left.bind (run row27020Orientation.signs 23 0xb59797539143549193415041502121509143935254919341504132109143549193412150b3879143935293413210) = box27020_2_gram2_run0 :=
  box27020_2_gram2_run0_eq

private def box27020_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram2_run0 0 0 1 7 (-155674231008900) false).map Grid.toRows)
private def box27020_2_gram2_left : Option (Grid 12) := box27020_2_gram2_leftRows.map Grid.ofRows
private theorem box27020_2_gram2_left_eq : splitChild? row27020Orientation.signs box27020_2_gram2_run0 0 0 1 7 (-155674231008900) false = box27020_2_gram2_left := by decide +kernel

private def box27020_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram2_run0 0 0 1 7 (-155674231008900) true).map Grid.toRows)
private def box27020_2_gram2_right : Option (Grid 12) := box27020_2_gram2_rightRows.map Grid.ofRows
private theorem box27020_2_gram2_right_eq : splitChild? row27020Orientation.signs box27020_2_gram2_run0 0 0 1 7 (-155674231008900) true = box27020_2_gram2_right := by decide +kernel

private def box27020_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram2_left.bind (run row27020Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27020_2_gram3_run0 : Option (Grid 12) := box27020_2_gram3_run0Rows.map Grid.ofRows
private theorem box27020_2_gram3_run0_eq : (box27020_2_gram2_left.bind (run row27020Orientation.signs 2 0x80628271)) = box27020_2_gram3_run0 := by decide +kernel

private theorem box27020_2_gram3_run : box27020_2_gram2_left.bind (run row27020Orientation.signs 2 0x80628271) = box27020_2_gram3_run0 :=
  box27020_2_gram3_run0_eq

def box27020_2_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27020_2_gram3_checked : box27020_2_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27020_2_gram3_run (by decide +kernel)

private def box27020_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram2_right.bind (run row27020Orientation.signs 32 0x9341914393419143935293413210914393412150914393529341504132109143935254919341215032109143935293415041215054103210914393525491745193415041502121503210914393525491934150412150321091439352549193415041502121503210a17591439352549193415041502121503210))).map Grid.toRows)
private def box27020_2_gram4_run0 : Option (Grid 12) := box27020_2_gram4_run0Rows.map Grid.ofRows
private theorem box27020_2_gram4_run0_eq : (box27020_2_gram2_right.bind (run row27020Orientation.signs 32 0x9341914393419143935293413210914393412150914393529341504132109143935254919341215032109143935293415041215054103210914393525491745193415041502121503210914393525491934150412150321091439352549193415041502121503210a17591439352549193415041502121503210)) = box27020_2_gram4_run0 := by decide +kernel

private def box27020_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram4_run0.bind (run row27020Orientation.signs 29 0x93419143934191439352934132109143934121509143935293415041321091439352549193412150321091439352934150412150541032109143))).map Grid.toRows)
private def box27020_2_gram4_run32 : Option (Grid 12) := box27020_2_gram4_run32Rows.map Grid.ofRows
private theorem box27020_2_gram4_run32_eq : (box27020_2_gram4_run0.bind (run row27020Orientation.signs 29 0x93419143934191439352934132109143934121509143935293415041321091439352549193412150321091439352934150412150541032109143)) = box27020_2_gram4_run32 := by decide +kernel

private theorem box27020_2_gram4_run : box27020_2_gram2_right.bind (run row27020Orientation.signs 61 0x9341914393419143935293413210914393412150914393529341504132109143935254919341215032109143935293415041215054103210914393525491745193415041502121503210914393525491934150412150321091439352549193415041502121503210a17591439352549193415041502121503210) = box27020_2_gram4_run32 :=
  run_from_eq row27020Orientation.signs 32 29 0x9341914393419143935293413210914393412150914393529341504132109143935254919341215032109143935293415041215054103210914393525491745193415041502121503210914393525491934150412150321091439352549193415041502121503210a17591439352549193415041502121503210 box27020_2_gram4_run0_eq (box27020_2_gram4_run32_eq)

private def box27020_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram4_run32 0 0 3 7 (44677558105461) false).map Grid.toRows)
private def box27020_2_gram4_left : Option (Grid 12) := box27020_2_gram4_leftRows.map Grid.ofRows
private theorem box27020_2_gram4_left_eq : splitChild? row27020Orientation.signs box27020_2_gram4_run32 0 0 3 7 (44677558105461) false = box27020_2_gram4_left := by decide +kernel

private def box27020_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram4_run32 0 0 3 7 (44677558105461) true).map Grid.toRows)
private def box27020_2_gram4_right : Option (Grid 12) := box27020_2_gram4_rightRows.map Grid.ofRows
private theorem box27020_2_gram4_right_eq : splitChild? row27020Orientation.signs box27020_2_gram4_run32 0 0 3 7 (44677558105461) true = box27020_2_gram4_right := by decide +kernel

private def box27020_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram4_left.bind (run row27020Orientation.signs 4 0xb394b495b573b387))).map Grid.toRows)
private def box27020_2_gram5_run0 : Option (Grid 12) := box27020_2_gram5_run0Rows.map Grid.ofRows
private theorem box27020_2_gram5_run0_eq : (box27020_2_gram4_left.bind (run row27020Orientation.signs 4 0xb394b495b573b387)) = box27020_2_gram5_run0 := by decide +kernel

private theorem box27020_2_gram5_run : box27020_2_gram4_left.bind (run row27020Orientation.signs 4 0xb394b495b573b387) = box27020_2_gram5_run0 :=
  box27020_2_gram5_run0_eq

private def box27020_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram5_run0 0 0 1 7 (-132999545700250) false).map Grid.toRows)
private def box27020_2_gram5_left : Option (Grid 12) := box27020_2_gram5_leftRows.map Grid.ofRows
private theorem box27020_2_gram5_left_eq : splitChild? row27020Orientation.signs box27020_2_gram5_run0 0 0 1 7 (-132999545700250) false = box27020_2_gram5_left := by decide +kernel

private def box27020_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram5_run0 0 0 1 7 (-132999545700250) true).map Grid.toRows)
private def box27020_2_gram5_right : Option (Grid 12) := box27020_2_gram5_rightRows.map Grid.ofRows
private theorem box27020_2_gram5_right_eq : splitChild? row27020Orientation.signs box27020_2_gram5_run0 0 0 1 7 (-132999545700250) true = box27020_2_gram5_right := by decide +kernel

private def box27020_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram5_left.bind (run row27020Orientation.signs 17 0x914391a29352a28192312130321092a6a28621a53295a1759354a781547182717431))).map Grid.toRows)
private def box27020_2_gram6_run0 : Option (Grid 12) := box27020_2_gram6_run0Rows.map Grid.ofRows
private theorem box27020_2_gram6_run0_eq : (box27020_2_gram5_left.bind (run row27020Orientation.signs 17 0x914391a29352a28192312130321092a6a28621a53295a1759354a781547182717431)) = box27020_2_gram6_run0 := by decide +kernel

private theorem box27020_2_gram6_run : box27020_2_gram5_left.bind (run row27020Orientation.signs 17 0x914391a29352a28192312130321092a6a28621a53295a1759354a781547182717431) = box27020_2_gram6_run0 :=
  box27020_2_gram6_run0_eq

def box27020_2_gram6 : Tree 12 := .close 17 0x914391a29352a28192312130321092a6a28621a53295a1759354a781547182717431
private theorem box27020_2_gram6_checked : box27020_2_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_2_gram6_run (by decide +kernel)

private def box27020_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram5_right.bind (run row27020Orientation.signs 22 0x312032b7b394b453b3725491b2819341213032b7b597b394b1749753b453b25391439352b471547153717431))).map Grid.toRows)
private def box27020_2_gram7_run0 : Option (Grid 12) := box27020_2_gram7_run0Rows.map Grid.ofRows
private theorem box27020_2_gram7_run0_eq : (box27020_2_gram5_right.bind (run row27020Orientation.signs 22 0x312032b7b394b453b3725491b2819341213032b7b597b394b1749753b453b25391439352b471547153717431)) = box27020_2_gram7_run0 := by decide +kernel

private theorem box27020_2_gram7_run : box27020_2_gram5_right.bind (run row27020Orientation.signs 22 0x312032b7b394b453b3725491b2819341213032b7b597b394b1749753b453b25391439352b471547153717431) = box27020_2_gram7_run0 :=
  box27020_2_gram7_run0_eq

def box27020_2_gram7 : Tree 12 := .close 22 0x312032b7b394b453b3725491b2819341213032b7b597b394b1749753b453b25391439352b471547153717431
private theorem box27020_2_gram7_checked : box27020_2_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram7_run (by decide +kernel)

def box27020_2_gram5 : Tree 12 := .split 4 0xb394b495b573b387 1 7 (-132999545700250) box27020_2_gram6 box27020_2_gram7
private theorem box27020_2_gram5_checked : box27020_2_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_2_gram5_run box27020_2_gram5_left_eq box27020_2_gram5_right_eq box27020_2_gram6_checked box27020_2_gram7_checked

private def box27020_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram4_right.bind (run row27020Orientation.signs 32 0x21a992b6b2539253914393529681934198212130321061b892a6b3948273b1739143b3529352a281934121303210b59792a691439352a28121303210b495217397533271))).map Grid.toRows)
private def box27020_2_gram8_run0 : Option (Grid 12) := box27020_2_gram8_run0Rows.map Grid.ofRows
private theorem box27020_2_gram8_run0_eq : (box27020_2_gram4_right.bind (run row27020Orientation.signs 32 0x21a992b6b2539253914393529681934198212130321061b892a6b3948273b1739143b3529352a281934121303210b59792a691439352a28121303210b495217397533271)) = box27020_2_gram8_run0 := by decide +kernel

private def box27020_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram8_run0.bind (run row27020Orientation.signs 2 0x21a992b6))).map Grid.toRows)
private def box27020_2_gram8_run32 : Option (Grid 12) := box27020_2_gram8_run32Rows.map Grid.ofRows
private theorem box27020_2_gram8_run32_eq : (box27020_2_gram8_run0.bind (run row27020Orientation.signs 2 0x21a992b6)) = box27020_2_gram8_run32 := by decide +kernel

private theorem box27020_2_gram8_run : box27020_2_gram4_right.bind (run row27020Orientation.signs 34 0x21a992b6b2539253914393529681934198212130321061b892a6b3948273b1739143b3529352a281934121303210b59792a691439352a28121303210b495217397533271) = box27020_2_gram8_run32 :=
  run_from_eq row27020Orientation.signs 32 2 0x21a992b6b2539253914393529681934198212130321061b892a6b3948273b1739143b3529352a281934121303210b59792a691439352a28121303210b495217397533271 box27020_2_gram8_run0_eq (box27020_2_gram8_run32_eq)

def box27020_2_gram8 : Tree 12 := .close 34 0x21a992b6b2539253914393529681934198212130321061b892a6b3948273b1739143b3529352a281934121303210b59792a691439352a28121303210b495217397533271
private theorem box27020_2_gram8_checked : box27020_2_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram8_run (by decide +kernel)

def box27020_2_gram4 : Tree 12 := .split 61 0x9341914393419143935293413210914393412150914393529341504132109143935254919341215032109143935293415041215054103210914393525491745193415041502121503210914393525491934150412150321091439352549193415041502121503210a17591439352549193415041502121503210 3 7 (44677558105461) box27020_2_gram5 box27020_2_gram8
private theorem box27020_2_gram4_checked : box27020_2_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_2_gram4_run box27020_2_gram4_left_eq box27020_2_gram4_right_eq box27020_2_gram5_checked box27020_2_gram8_checked

def box27020_2_gram2 : Tree 12 := .split 23 0xb59797539143549193415041502121509143935254919341504132109143549193412150b3879143935293413210 1 7 (-155674231008900) box27020_2_gram3 box27020_2_gram4
private theorem box27020_2_gram2_checked : box27020_2_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27020_2_gram2_run box27020_2_gram2_left_eq box27020_2_gram2_right_eq box27020_2_gram3_checked box27020_2_gram4_checked

private def box27020_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram1_right.bind (run row27020Orientation.signs 8 0x31949352915221303210217332713210))).map Grid.toRows)
private def box27020_2_gram9_run0 : Option (Grid 12) := box27020_2_gram9_run0Rows.map Grid.ofRows
private theorem box27020_2_gram9_run0_eq : (box27020_2_gram1_right.bind (run row27020Orientation.signs 8 0x31949352915221303210217332713210)) = box27020_2_gram9_run0 := by decide +kernel

private theorem box27020_2_gram9_run : box27020_2_gram1_right.bind (run row27020Orientation.signs 8 0x31949352915221303210217332713210) = box27020_2_gram9_run0 :=
  box27020_2_gram9_run0_eq

def box27020_2_gram9 : Tree 12 := .close 8 0x31949352915221303210217332713210
private theorem box27020_2_gram9_checked : box27020_2_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram9_run (by decide +kernel)

def box27020_2_gram1 : Tree 12 := .split 5 0xb18792a6a286a7818271 3 7 (73601586287036) box27020_2_gram2 box27020_2_gram9
private theorem box27020_2_gram1_checked : box27020_2_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27020_2_gram1_run box27020_2_gram1_left_eq box27020_2_gram1_right_eq box27020_2_gram2_checked box27020_2_gram9_checked

private def box27020_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram0_right.bind (run row27020Orientation.signs 2 0x42103210))).map Grid.toRows)
private def box27020_2_gram10_run0 : Option (Grid 12) := box27020_2_gram10_run0Rows.map Grid.ofRows
private theorem box27020_2_gram10_run0_eq : (box27020_2_gram0_right.bind (run row27020Orientation.signs 2 0x42103210)) = box27020_2_gram10_run0 := by decide +kernel

private theorem box27020_2_gram10_run : box27020_2_gram0_right.bind (run row27020Orientation.signs 2 0x42103210) = box27020_2_gram10_run0 :=
  box27020_2_gram10_run0_eq

private def box27020_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram10_run0 0 0 3 7 (101566519638333) false).map Grid.toRows)
private def box27020_2_gram10_left : Option (Grid 12) := box27020_2_gram10_leftRows.map Grid.ofRows
private theorem box27020_2_gram10_left_eq : splitChild? row27020Orientation.signs box27020_2_gram10_run0 0 0 3 7 (101566519638333) false = box27020_2_gram10_left := by decide +kernel

private def box27020_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram10_run0 0 0 3 7 (101566519638333) true).map Grid.toRows)
private def box27020_2_gram10_right : Option (Grid 12) := box27020_2_gram10_rightRows.map Grid.ofRows
private theorem box27020_2_gram10_right_eq : splitChild? row27020Orientation.signs box27020_2_gram10_run0 0 0 3 7 (101566519638333) true = box27020_2_gram10_right := by decide +kernel

private def box27020_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram10_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_2_gram11_run0 : Option (Grid 12) := box27020_2_gram11_run0Rows.map Grid.ofRows
private theorem box27020_2_gram11_run0_eq : (box27020_2_gram10_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_2_gram11_run0 := by decide +kernel

private theorem box27020_2_gram11_run : box27020_2_gram10_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_2_gram11_run0 :=
  box27020_2_gram11_run0_eq

private def box27020_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram11_run0 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27020_2_gram11_left : Option (Grid 12) := box27020_2_gram11_leftRows.map Grid.ofRows
private theorem box27020_2_gram11_left_eq : splitChild? row27020Orientation.signs box27020_2_gram11_run0 0 0 1 7 (-63039195157743) false = box27020_2_gram11_left := by decide +kernel

private def box27020_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram11_run0 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27020_2_gram11_right : Option (Grid 12) := box27020_2_gram11_rightRows.map Grid.ofRows
private theorem box27020_2_gram11_right_eq : splitChild? row27020Orientation.signs box27020_2_gram11_run0 0 0 1 7 (-63039195157743) true = box27020_2_gram11_right := by decide +kernel

private def box27020_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram11_left.bind (run row27020Orientation.signs 2 0xb1877451))).map Grid.toRows)
private def box27020_2_gram12_run0 : Option (Grid 12) := box27020_2_gram12_run0Rows.map Grid.ofRows
private theorem box27020_2_gram12_run0_eq : (box27020_2_gram11_left.bind (run row27020Orientation.signs 2 0xb1877451)) = box27020_2_gram12_run0 := by decide +kernel

private theorem box27020_2_gram12_run : box27020_2_gram11_left.bind (run row27020Orientation.signs 2 0xb1877451) = box27020_2_gram12_run0 :=
  box27020_2_gram12_run0_eq

private def box27020_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram12_run0 0 0 3 7 (58660024781109) false).map Grid.toRows)
private def box27020_2_gram12_left : Option (Grid 12) := box27020_2_gram12_leftRows.map Grid.ofRows
private theorem box27020_2_gram12_left_eq : splitChild? row27020Orientation.signs box27020_2_gram12_run0 0 0 3 7 (58660024781109) false = box27020_2_gram12_left := by decide +kernel

private def box27020_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram12_run0 0 0 3 7 (58660024781109) true).map Grid.toRows)
private def box27020_2_gram12_right : Option (Grid 12) := box27020_2_gram12_rightRows.map Grid.ofRows
private theorem box27020_2_gram12_right_eq : splitChild? row27020Orientation.signs box27020_2_gram12_run0 0 0 3 7 (58660024781109) true = box27020_2_gram12_right := by decide +kernel

private def box27020_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram12_left.bind (run row27020Orientation.signs 5 0x5491b387915454717431))).map Grid.toRows)
private def box27020_2_gram13_run0 : Option (Grid 12) := box27020_2_gram13_run0Rows.map Grid.ofRows
private theorem box27020_2_gram13_run0_eq : (box27020_2_gram12_left.bind (run row27020Orientation.signs 5 0x5491b387915454717431)) = box27020_2_gram13_run0 := by decide +kernel

private theorem box27020_2_gram13_run : box27020_2_gram12_left.bind (run row27020Orientation.signs 5 0x5491b387915454717431) = box27020_2_gram13_run0 :=
  box27020_2_gram13_run0_eq

private def box27020_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram13_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27020_2_gram13_left : Option (Grid 12) := box27020_2_gram13_leftRows.map Grid.ofRows
private theorem box27020_2_gram13_left_eq : splitChild? row27020Orientation.signs box27020_2_gram13_run0 0 0 1 7 (-86682027774671) false = box27020_2_gram13_left := by decide +kernel

private def box27020_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram13_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27020_2_gram13_right : Option (Grid 12) := box27020_2_gram13_rightRows.map Grid.ofRows
private theorem box27020_2_gram13_right_eq : splitChild? row27020Orientation.signs box27020_2_gram13_run0 0 0 1 7 (-86682027774671) true = box27020_2_gram13_right := by decide +kernel

private def box27020_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram13_left.bind (run row27020Orientation.signs 26 0xb174b281b471745197412150321096a7b597b174915497535491b47174519741534150412150b1749154b187a781547182717431))).map Grid.toRows)
private def box27020_2_gram14_run0 : Option (Grid 12) := box27020_2_gram14_run0Rows.map Grid.ofRows
private theorem box27020_2_gram14_run0_eq : (box27020_2_gram13_left.bind (run row27020Orientation.signs 26 0xb174b281b471745197412150321096a7b597b174915497535491b47174519741534150412150b1749154b187a781547182717431)) = box27020_2_gram14_run0 := by decide +kernel

private theorem box27020_2_gram14_run : box27020_2_gram13_left.bind (run row27020Orientation.signs 26 0xb174b281b471745197412150321096a7b597b174915497535491b47174519741534150412150b1749154b187a781547182717431) = box27020_2_gram14_run0 :=
  box27020_2_gram14_run0_eq

private def box27020_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram14_run0 0 0 3 7 (37206777352497) false).map Grid.toRows)
private def box27020_2_gram14_left : Option (Grid 12) := box27020_2_gram14_leftRows.map Grid.ofRows
private theorem box27020_2_gram14_left_eq : splitChild? row27020Orientation.signs box27020_2_gram14_run0 0 0 3 7 (37206777352497) false = box27020_2_gram14_left := by decide +kernel

private def box27020_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram14_run0 0 0 3 7 (37206777352497) true).map Grid.toRows)
private def box27020_2_gram14_right : Option (Grid 12) := box27020_2_gram14_rightRows.map Grid.ofRows
private theorem box27020_2_gram14_right_eq : splitChild? row27020Orientation.signs box27020_2_gram14_run0 0 0 3 7 (37206777352497) true = box27020_2_gram14_right := by decide +kernel

private def box27020_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram14_left.bind (run row27020Orientation.signs 29 0xb094b054b45390539043b372b0729352b281b571b371b0519051934153415041327092b7b184b174915484739753b47154715371974174317031))).map Grid.toRows)
private def box27020_2_gram15_run0 : Option (Grid 12) := box27020_2_gram15_run0Rows.map Grid.ofRows
private theorem box27020_2_gram15_run0_eq : (box27020_2_gram14_left.bind (run row27020Orientation.signs 29 0xb094b054b45390539043b372b0729352b281b571b371b0519051934153415041327092b7b184b174915484739753b47154715371974174317031)) = box27020_2_gram15_run0 := by decide +kernel

private theorem box27020_2_gram15_run : box27020_2_gram14_left.bind (run row27020Orientation.signs 29 0xb094b054b45390539043b372b0729352b281b571b371b0519051934153415041327092b7b184b174915484739753b47154715371974174317031) = box27020_2_gram15_run0 :=
  box27020_2_gram15_run0_eq

def box27020_2_gram15 : Tree 12 := .close 29 0xb094b054b45390539043b372b0729352b281b571b371b0519051934153415041327092b7b184b174915484739753b47154715371974174317031
private theorem box27020_2_gram15_checked : box27020_2_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_2_gram15_run (by decide +kernel)

private def box27020_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram14_right.bind (run row27020Orientation.signs 32 0xb732b2713271b341b1302130732032b7b394b174b054b453b253b072b35293525491b281b371b05193413270b59792b6b1749174827381739753b253b471b371537174317031))).map Grid.toRows)
private def box27020_2_gram16_run0 : Option (Grid 12) := box27020_2_gram16_run0Rows.map Grid.ofRows
private theorem box27020_2_gram16_run0_eq : (box27020_2_gram14_right.bind (run row27020Orientation.signs 32 0xb732b2713271b341b1302130732032b7b394b174b054b453b253b072b35293525491b281b371b05193413270b59792b6b1749174827381739753b253b471b371537174317031)) = box27020_2_gram16_run0 := by decide +kernel

private def box27020_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram16_run0.bind (run row27020Orientation.signs 3 0xb732b2713271))).map Grid.toRows)
private def box27020_2_gram16_run32 : Option (Grid 12) := box27020_2_gram16_run32Rows.map Grid.ofRows
private theorem box27020_2_gram16_run32_eq : (box27020_2_gram16_run0.bind (run row27020Orientation.signs 3 0xb732b2713271)) = box27020_2_gram16_run32 := by decide +kernel

private theorem box27020_2_gram16_run : box27020_2_gram14_right.bind (run row27020Orientation.signs 35 0xb732b2713271b341b1302130732032b7b394b174b054b453b253b072b35293525491b281b371b05193413270b59792b6b1749174827381739753b253b471b371537174317031) = box27020_2_gram16_run32 :=
  run_from_eq row27020Orientation.signs 32 3 0xb732b2713271b341b1302130732032b7b394b174b054b453b253b072b35293525491b281b371b05193413270b59792b6b1749174827381739753b253b471b371537174317031 box27020_2_gram16_run0_eq (box27020_2_gram16_run32_eq)

def box27020_2_gram16 : Tree 12 := .close 35 0xb732b2713271b341b1302130732032b7b394b174b054b453b253b072b35293525491b281b371b05193413270b59792b6b1749174827381739753b253b471b371537174317031
private theorem box27020_2_gram16_checked : box27020_2_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram16_run (by decide +kernel)

def box27020_2_gram14 : Tree 12 := .split 26 0xb174b281b471745197412150321096a7b597b174915497535491b47174519741534150412150b1749154b187a781547182717431 3 7 (37206777352497) box27020_2_gram15 box27020_2_gram16
private theorem box27020_2_gram14_checked : box27020_2_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27020_2_gram14_run box27020_2_gram14_left_eq box27020_2_gram14_right_eq box27020_2_gram15_checked box27020_2_gram16_checked

private def box27020_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram13_right.bind (run row27020Orientation.signs 18 0x92b7b253925397b1b3719741934153413270b597b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_2_gram17_run0 : Option (Grid 12) := box27020_2_gram17_run0Rows.map Grid.ofRows
private theorem box27020_2_gram17_run0_eq : (box27020_2_gram13_right.bind (run row27020Orientation.signs 18 0x92b7b253925397b1b3719741934153413270b597b1749174547197517451974174317031)) = box27020_2_gram17_run0 := by decide +kernel

private theorem box27020_2_gram17_run : box27020_2_gram13_right.bind (run row27020Orientation.signs 18 0x92b7b253925397b1b3719741934153413270b597b1749174547197517451974174317031) = box27020_2_gram17_run0 :=
  box27020_2_gram17_run0_eq

def box27020_2_gram17 : Tree 12 := .close 18 0x92b7b253925397b1b3719741934153413270b597b1749174547197517451974174317031
private theorem box27020_2_gram17_checked : box27020_2_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram17_run (by decide +kernel)

def box27020_2_gram13 : Tree 12 := .split 5 0x5491b387915454717431 1 7 (-86682027774671) box27020_2_gram14 box27020_2_gram17
private theorem box27020_2_gram13_checked : box27020_2_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27020_2_gram13_run box27020_2_gram13_left_eq box27020_2_gram13_right_eq box27020_2_gram14_checked box27020_2_gram17_checked

private def box27020_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram12_right.bind (run row27020Orientation.signs 2 0xb375b597))).map Grid.toRows)
private def box27020_2_gram18_run0 : Option (Grid 12) := box27020_2_gram18_run0Rows.map Grid.ofRows
private theorem box27020_2_gram18_run0_eq : (box27020_2_gram12_right.bind (run row27020Orientation.signs 2 0xb375b597)) = box27020_2_gram18_run0 := by decide +kernel

private theorem box27020_2_gram18_run : box27020_2_gram12_right.bind (run row27020Orientation.signs 2 0xb375b597) = box27020_2_gram18_run0 :=
  box27020_2_gram18_run0_eq

private def box27020_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram18_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27020_2_gram18_left : Option (Grid 12) := box27020_2_gram18_leftRows.map Grid.ofRows
private theorem box27020_2_gram18_left_eq : splitChild? row27020Orientation.signs box27020_2_gram18_run0 0 0 1 7 (-86682027774671) false = box27020_2_gram18_left := by decide +kernel

private def box27020_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram18_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27020_2_gram18_right : Option (Grid 12) := box27020_2_gram18_rightRows.map Grid.ofRows
private theorem box27020_2_gram18_right_eq : splitChild? row27020Orientation.signs box27020_2_gram18_run0 0 0 1 7 (-86682027774671) true = box27020_2_gram18_right := by decide +kernel

private def box27020_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram18_left.bind (run row27020Orientation.signs 18 0xb2533210b49542315021213042103210605293415041213096a7a7815471327174517431))).map Grid.toRows)
private def box27020_2_gram19_run0 : Option (Grid 12) := box27020_2_gram19_run0Rows.map Grid.ofRows
private theorem box27020_2_gram19_run0_eq : (box27020_2_gram18_left.bind (run row27020Orientation.signs 18 0xb2533210b49542315021213042103210605293415041213096a7a7815471327174517431)) = box27020_2_gram19_run0 := by decide +kernel

private theorem box27020_2_gram19_run : box27020_2_gram18_left.bind (run row27020Orientation.signs 18 0xb2533210b49542315021213042103210605293415041213096a7a7815471327174517431) = box27020_2_gram19_run0 :=
  box27020_2_gram19_run0_eq

private def box27020_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram19_run0 0 0 3 7 (80113272209721) false).map Grid.toRows)
private def box27020_2_gram19_left : Option (Grid 12) := box27020_2_gram19_leftRows.map Grid.ofRows
private theorem box27020_2_gram19_left_eq : splitChild? row27020Orientation.signs box27020_2_gram19_run0 0 0 3 7 (80113272209721) false = box27020_2_gram19_left := by decide +kernel

private def box27020_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram19_run0 0 0 3 7 (80113272209721) true).map Grid.toRows)
private def box27020_2_gram19_right : Option (Grid 12) := box27020_2_gram19_rightRows.map Grid.ofRows
private theorem box27020_2_gram19_right_eq : splitChild? row27020Orientation.signs box27020_2_gram19_run0 0 0 3 7 (80113272209721) true = box27020_2_gram19_right := by decide +kernel

private def box27020_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram19_left.bind (run row27020Orientation.signs 32 0xb054b053b043b472b372b072703274215421502132402140423042b732b732b5b394b453b253935292b6b394b253b4719341b394b1749174b573b1739753b35293529341b450b597b38792b6b086917480739753b253b072537174317031))).map Grid.toRows)
private def box27020_2_gram20_run0 : Option (Grid 12) := box27020_2_gram20_run0Rows.map Grid.ofRows
private theorem box27020_2_gram20_run0_eq : (box27020_2_gram19_left.bind (run row27020Orientation.signs 32 0xb054b053b043b472b372b072703274215421502132402140423042b732b732b5b394b453b253935292b6b394b253b4719341b394b1749174b573b1739753b35293529341b450b597b38792b6b086917480739753b253b072537174317031)) = box27020_2_gram20_run0 := by decide +kernel

private def box27020_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram20_run0.bind (run row27020Orientation.signs 15 0xb054b053b043b472b372b072703274215421502132402140423042b732b7))).map Grid.toRows)
private def box27020_2_gram20_run32 : Option (Grid 12) := box27020_2_gram20_run32Rows.map Grid.ofRows
private theorem box27020_2_gram20_run32_eq : (box27020_2_gram20_run0.bind (run row27020Orientation.signs 15 0xb054b053b043b472b372b072703274215421502132402140423042b732b7)) = box27020_2_gram20_run32 := by decide +kernel

private theorem box27020_2_gram20_run : box27020_2_gram19_left.bind (run row27020Orientation.signs 47 0xb054b053b043b472b372b072703274215421502132402140423042b732b732b5b394b453b253935292b6b394b253b4719341b394b1749174b573b1739753b35293529341b450b597b38792b6b086917480739753b253b072537174317031) = box27020_2_gram20_run32 :=
  run_from_eq row27020Orientation.signs 32 15 0xb054b053b043b472b372b072703274215421502132402140423042b732b732b5b394b453b253935292b6b394b253b4719341b394b1749174b573b1739753b35293529341b450b597b38792b6b086917480739753b253b072537174317031 box27020_2_gram20_run0_eq (box27020_2_gram20_run32_eq)

def box27020_2_gram20 : Tree 12 := .close 47 0xb054b053b043b472b372b072703274215421502132402140423042b732b732b5b394b453b253935292b6b394b253b4719341b394b1749174b573b1739753b35293529341b450b597b38792b6b086917480739753b253b072537174317031
private theorem box27020_2_gram20_checked : box27020_2_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27020_2_gram20_run (by decide +kernel)

private def box27020_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram19_right.bind (run row27020Orientation.signs 28 0x32b7b3949354b453b25393525321b45054103210b59792b6b086b5739753b072b352b28170515041502121308273b3725471327174317031))).map Grid.toRows)
private def box27020_2_gram21_run0 : Option (Grid 12) := box27020_2_gram21_run0Rows.map Grid.ofRows
private theorem box27020_2_gram21_run0_eq : (box27020_2_gram19_right.bind (run row27020Orientation.signs 28 0x32b7b3949354b453b25393525321b45054103210b59792b6b086b5739753b072b352b28170515041502121308273b3725471327174317031)) = box27020_2_gram21_run0 := by decide +kernel

private theorem box27020_2_gram21_run : box27020_2_gram19_right.bind (run row27020Orientation.signs 28 0x32b7b3949354b453b25393525321b45054103210b59792b6b086b5739753b072b352b28170515041502121308273b3725471327174317031) = box27020_2_gram21_run0 :=
  box27020_2_gram21_run0_eq

def box27020_2_gram21 : Tree 12 := .close 28 0x32b7b3949354b453b25393525321b45054103210b59792b6b086b5739753b072b352b28170515041502121308273b3725471327174317031
private theorem box27020_2_gram21_checked : box27020_2_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram21_run (by decide +kernel)

def box27020_2_gram19 : Tree 12 := .split 18 0xb2533210b49542315021213042103210605293415041213096a7a7815471327174517431 3 7 (80113272209721) box27020_2_gram20 box27020_2_gram21
private theorem box27020_2_gram19_checked : box27020_2_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27020_2_gram19_run box27020_2_gram19_left_eq box27020_2_gram19_right_eq box27020_2_gram20_checked box27020_2_gram21_checked

private def box27020_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram18_right.bind (run row27020Orientation.signs 3 0xb25354717431))).map Grid.toRows)
private def box27020_2_gram22_run0 : Option (Grid 12) := box27020_2_gram22_run0Rows.map Grid.ofRows
private theorem box27020_2_gram22_run0_eq : (box27020_2_gram18_right.bind (run row27020Orientation.signs 3 0xb25354717431)) = box27020_2_gram22_run0 := by decide +kernel

private theorem box27020_2_gram22_run : box27020_2_gram18_right.bind (run row27020Orientation.signs 3 0xb25354717431) = box27020_2_gram22_run0 :=
  box27020_2_gram22_run0_eq

private def box27020_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram22_run0 0 0 3 7 (80113272209721) false).map Grid.toRows)
private def box27020_2_gram22_left : Option (Grid 12) := box27020_2_gram22_leftRows.map Grid.ofRows
private theorem box27020_2_gram22_left_eq : splitChild? row27020Orientation.signs box27020_2_gram22_run0 0 0 3 7 (80113272209721) false = box27020_2_gram22_left := by decide +kernel

private def box27020_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram22_run0 0 0 3 7 (80113272209721) true).map Grid.toRows)
private def box27020_2_gram22_right : Option (Grid 12) := box27020_2_gram22_rightRows.map Grid.ofRows
private theorem box27020_2_gram22_right_eq : splitChild? row27020Orientation.signs box27020_2_gram22_run0 0 0 3 7 (80113272209721) true = box27020_2_gram22_right := by decide +kernel

private def box27020_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram22_left.bind (run row27020Orientation.signs 24 0x321032b721b7b394b173b453b253b3529352b37193413270b45092b7b597b387b075b17491749753b072974174317031))).map Grid.toRows)
private def box27020_2_gram23_run0 : Option (Grid 12) := box27020_2_gram23_run0Rows.map Grid.ofRows
private theorem box27020_2_gram23_run0_eq : (box27020_2_gram22_left.bind (run row27020Orientation.signs 24 0x321032b721b7b394b173b453b253b3529352b37193413270b45092b7b597b387b075b17491749753b072974174317031)) = box27020_2_gram23_run0 := by decide +kernel

private theorem box27020_2_gram23_run : box27020_2_gram22_left.bind (run row27020Orientation.signs 24 0x321032b721b7b394b173b453b253b3529352b37193413270b45092b7b597b387b075b17491749753b072974174317031) = box27020_2_gram23_run0 :=
  box27020_2_gram23_run0_eq

def box27020_2_gram23 : Tree 12 := .close 24 0x321032b721b7b394b173b453b253b3529352b37193413270b45092b7b597b387b075b17491749753b072974174317031
private theorem box27020_2_gram23_checked : box27020_2_gram23.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box27020_2_gram23_run (by decide +kernel)

private def box27020_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram22_right.bind (run row27020Orientation.signs 32 0x40b7b054b053b472b072b35270425491b28182713241423121403210b3944253b18293524231502121804210321042b792b682b6b175b25393412180b45096a7b597b375b0759174827381738073a7539753b072537174317031))).map Grid.toRows)
private def box27020_2_gram24_run0 : Option (Grid 12) := box27020_2_gram24_run0Rows.map Grid.ofRows
private theorem box27020_2_gram24_run0_eq : (box27020_2_gram22_right.bind (run row27020Orientation.signs 32 0x40b7b054b053b472b072b35270425491b28182713241423121403210b3944253b18293524231502121804210321042b792b682b6b175b25393412180b45096a7b597b375b0759174827381738073a7539753b072537174317031)) = box27020_2_gram24_run0 := by decide +kernel

private def box27020_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram24_run0.bind (run row27020Orientation.signs 13 0x40b7b054b053b472b072b35270425491b2818271324142312140))).map Grid.toRows)
private def box27020_2_gram24_run32 : Option (Grid 12) := box27020_2_gram24_run32Rows.map Grid.ofRows
private theorem box27020_2_gram24_run32_eq : (box27020_2_gram24_run0.bind (run row27020Orientation.signs 13 0x40b7b054b053b472b072b35270425491b2818271324142312140)) = box27020_2_gram24_run32 := by decide +kernel

private theorem box27020_2_gram24_run : box27020_2_gram22_right.bind (run row27020Orientation.signs 45 0x40b7b054b053b472b072b35270425491b28182713241423121403210b3944253b18293524231502121804210321042b792b682b6b175b25393412180b45096a7b597b375b0759174827381738073a7539753b072537174317031) = box27020_2_gram24_run32 :=
  run_from_eq row27020Orientation.signs 32 13 0x40b7b054b053b472b072b35270425491b28182713241423121403210b3944253b18293524231502121804210321042b792b682b6b175b25393412180b45096a7b597b375b0759174827381738073a7539753b072537174317031 box27020_2_gram24_run0_eq (box27020_2_gram24_run32_eq)

def box27020_2_gram24 : Tree 12 := .close 45 0x40b7b054b053b472b072b35270425491b28182713241423121403210b3944253b18293524231502121804210321042b792b682b6b175b25393412180b45096a7b597b375b0759174827381738073a7539753b072537174317031
private theorem box27020_2_gram24_checked : box27020_2_gram24.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram24_run (by decide +kernel)

def box27020_2_gram22 : Tree 12 := .split 3 0xb25354717431 3 7 (80113272209721) box27020_2_gram23 box27020_2_gram24
private theorem box27020_2_gram22_checked : box27020_2_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box27020_2_gram22_run box27020_2_gram22_left_eq box27020_2_gram22_right_eq box27020_2_gram23_checked box27020_2_gram24_checked

def box27020_2_gram18 : Tree 12 := .split 2 0xb375b597 1 7 (-86682027774671) box27020_2_gram19 box27020_2_gram22
private theorem box27020_2_gram18_checked : box27020_2_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27020_2_gram18_run box27020_2_gram18_left_eq box27020_2_gram18_right_eq box27020_2_gram19_checked box27020_2_gram22_checked

def box27020_2_gram12 : Tree 12 := .split 2 0xb1877451 3 7 (58660024781109) box27020_2_gram13 box27020_2_gram18
private theorem box27020_2_gram12_checked : box27020_2_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box27020_2_gram12_run box27020_2_gram12_left_eq box27020_2_gram12_right_eq box27020_2_gram13_checked box27020_2_gram18_checked

private def box27020_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram11_right.bind (run row27020Orientation.signs 9 0x7495215074515041b17554919751b5979175))).map Grid.toRows)
private def box27020_2_gram25_run0 : Option (Grid 12) := box27020_2_gram25_run0Rows.map Grid.ofRows
private theorem box27020_2_gram25_run0_eq : (box27020_2_gram11_right.bind (run row27020Orientation.signs 9 0x7495215074515041b17554919751b5979175)) = box27020_2_gram25_run0 := by decide +kernel

private theorem box27020_2_gram25_run : box27020_2_gram11_right.bind (run row27020Orientation.signs 9 0x7495215074515041b17554919751b5979175) = box27020_2_gram25_run0 :=
  box27020_2_gram25_run0_eq

private def box27020_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram25_run0 0 0 3 7 (60911722326352) false).map Grid.toRows)
private def box27020_2_gram25_left : Option (Grid 12) := box27020_2_gram25_leftRows.map Grid.ofRows
private theorem box27020_2_gram25_left_eq : splitChild? row27020Orientation.signs box27020_2_gram25_run0 0 0 3 7 (60911722326352) false = box27020_2_gram25_left := by decide +kernel

private def box27020_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram25_run0 0 0 3 7 (60911722326352) true).map Grid.toRows)
private def box27020_2_gram25_right : Option (Grid 12) := box27020_2_gram25_rightRows.map Grid.ofRows
private theorem box27020_2_gram25_right_eq : splitChild? row27020Orientation.signs box27020_2_gram25_run0 0 0 3 7 (60911722326352) true = box27020_2_gram25_right := by decide +kernel

private def box27020_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram25_left.bind (run row27020Orientation.signs 3 0x714373417431))).map Grid.toRows)
private def box27020_2_gram26_run0 : Option (Grid 12) := box27020_2_gram26_run0Rows.map Grid.ofRows
private theorem box27020_2_gram26_run0_eq : (box27020_2_gram25_left.bind (run row27020Orientation.signs 3 0x714373417431)) = box27020_2_gram26_run0 := by decide +kernel

private theorem box27020_2_gram26_run : box27020_2_gram25_left.bind (run row27020Orientation.signs 3 0x714373417431) = box27020_2_gram26_run0 :=
  box27020_2_gram26_run0_eq

def box27020_2_gram26 : Tree 12 := .close 3 0x714373417431
private theorem box27020_2_gram26_checked : box27020_2_gram26.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box27020_2_gram26_run (by decide +kernel)

private def box27020_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram25_right.bind (run row27020Orientation.signs 23 0x542042b74253b2818271745153414231b45032502150b597b075b0725491b2814251504191748273547174317031))).map Grid.toRows)
private def box27020_2_gram27_run0 : Option (Grid 12) := box27020_2_gram27_run0Rows.map Grid.ofRows
private theorem box27020_2_gram27_run0_eq : (box27020_2_gram25_right.bind (run row27020Orientation.signs 23 0x542042b74253b2818271745153414231b45032502150b597b075b0725491b2814251504191748273547174317031)) = box27020_2_gram27_run0 := by decide +kernel

private theorem box27020_2_gram27_run : box27020_2_gram25_right.bind (run row27020Orientation.signs 23 0x542042b74253b2818271745153414231b45032502150b597b075b0725491b2814251504191748273547174317031) = box27020_2_gram27_run0 :=
  box27020_2_gram27_run0_eq

def box27020_2_gram27 : Tree 12 := .close 23 0x542042b74253b2818271745153414231b45032502150b597b075b0725491b2814251504191748273547174317031
private theorem box27020_2_gram27_checked : box27020_2_gram27.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram27_run (by decide +kernel)

def box27020_2_gram25 : Tree 12 := .split 9 0x7495215074515041b17554919751b5979175 3 7 (60911722326352) box27020_2_gram26 box27020_2_gram27
private theorem box27020_2_gram25_checked : box27020_2_gram25.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27020_2_gram25_run box27020_2_gram25_left_eq box27020_2_gram25_right_eq box27020_2_gram26_checked box27020_2_gram27_checked

def box27020_2_gram11 : Tree 12 := .split 1 0xb387 1 7 (-63039195157743) box27020_2_gram12 box27020_2_gram25
private theorem box27020_2_gram11_checked : box27020_2_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27020_2_gram11_run box27020_2_gram11_left_eq box27020_2_gram11_right_eq box27020_2_gram12_checked box27020_2_gram25_checked

private def box27020_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram10_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_2_gram28_run0 : Option (Grid 12) := box27020_2_gram28_run0Rows.map Grid.ofRows
private theorem box27020_2_gram28_run0_eq : (box27020_2_gram10_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_2_gram28_run0 := by decide +kernel

private theorem box27020_2_gram28_run : box27020_2_gram10_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_2_gram28_run0 :=
  box27020_2_gram28_run0_eq

private def box27020_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram28_run0 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27020_2_gram28_left : Option (Grid 12) := box27020_2_gram28_leftRows.map Grid.ofRows
private theorem box27020_2_gram28_left_eq : splitChild? row27020Orientation.signs box27020_2_gram28_run0 0 0 1 7 (-63039195157743) false = box27020_2_gram28_left := by decide +kernel

private def box27020_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram28_run0 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27020_2_gram28_right : Option (Grid 12) := box27020_2_gram28_rightRows.map Grid.ofRows
private theorem box27020_2_gram28_right_eq : splitChild? row27020Orientation.signs box27020_2_gram28_run0 0 0 1 7 (-63039195157743) true = box27020_2_gram28_right := by decide +kernel

private def box27020_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram28_left.bind (run row27020Orientation.signs 23 0x31949352915221303210328792b682b6b253b372b281827173417421532142302130321042312130b187b1753271))).map Grid.toRows)
private def box27020_2_gram29_run0 : Option (Grid 12) := box27020_2_gram29_run0Rows.map Grid.ofRows
private theorem box27020_2_gram29_run0_eq : (box27020_2_gram28_left.bind (run row27020Orientation.signs 23 0x31949352915221303210328792b682b6b253b372b281827173417421532142302130321042312130b187b1753271)) = box27020_2_gram29_run0 := by decide +kernel

private theorem box27020_2_gram29_run : box27020_2_gram28_left.bind (run row27020Orientation.signs 23 0x31949352915221303210328792b682b6b253b372b281827173417421532142302130321042312130b187b1753271) = box27020_2_gram29_run0 :=
  box27020_2_gram29_run0_eq

def box27020_2_gram29 : Tree 12 := .close 23 0x31949352915221303210328792b682b6b253b372b281827173417421532142302130321042312130b187b1753271
private theorem box27020_2_gram29_checked : box27020_2_gram29.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box27020_2_gram29_run (by decide +kernel)

private def box27020_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram28_right.bind (run row27020Orientation.signs 7 0x21505041b59754919751b1759175))).map Grid.toRows)
private def box27020_2_gram30_run0 : Option (Grid 12) := box27020_2_gram30_run0Rows.map Grid.ofRows
private theorem box27020_2_gram30_run0_eq : (box27020_2_gram28_right.bind (run row27020Orientation.signs 7 0x21505041b59754919751b1759175)) = box27020_2_gram30_run0 := by decide +kernel

private theorem box27020_2_gram30_run : box27020_2_gram28_right.bind (run row27020Orientation.signs 7 0x21505041b59754919751b1759175) = box27020_2_gram30_run0 :=
  box27020_2_gram30_run0_eq

private def box27020_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram30_run0 0 0 3 7 (144398653098169) false).map Grid.toRows)
private def box27020_2_gram30_left : Option (Grid 12) := box27020_2_gram30_leftRows.map Grid.ofRows
private theorem box27020_2_gram30_left_eq : splitChild? row27020Orientation.signs box27020_2_gram30_run0 0 0 3 7 (144398653098169) false = box27020_2_gram30_left := by decide +kernel

private def box27020_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_2_gram30_run0 0 0 3 7 (144398653098169) true).map Grid.toRows)
private def box27020_2_gram30_right : Option (Grid 12) := box27020_2_gram30_rightRows.map Grid.ofRows
private theorem box27020_2_gram30_right_eq : splitChild? row27020Orientation.signs box27020_2_gram30_run0 0 0 3 7 (144398653098169) true = box27020_2_gram30_right := by decide +kernel

private def box27020_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram30_left.bind (run row27020Orientation.signs 14 0x321021b7328782b6b182b28182712130328782b6b253b372b2818273))).map Grid.toRows)
private def box27020_2_gram31_run0 : Option (Grid 12) := box27020_2_gram31_run0Rows.map Grid.ofRows
private theorem box27020_2_gram31_run0_eq : (box27020_2_gram30_left.bind (run row27020Orientation.signs 14 0x321021b7328782b6b182b28182712130328782b6b253b372b2818273)) = box27020_2_gram31_run0 := by decide +kernel

private theorem box27020_2_gram31_run : box27020_2_gram30_left.bind (run row27020Orientation.signs 14 0x321021b7328782b6b182b28182712130328782b6b253b372b2818273) = box27020_2_gram31_run0 :=
  box27020_2_gram31_run0_eq

def box27020_2_gram31 : Tree 12 := .close 14 0x321021b7328782b6b182b28182712130328782b6b253b372b2818273
private theorem box27020_2_gram31_checked : box27020_2_gram31.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27020_2_gram31_run (by decide +kernel)

private def box27020_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_2_gram30_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275))).map Grid.toRows)
private def box27020_2_gram32_run0 : Option (Grid 12) := box27020_2_gram32_run0Rows.map Grid.ofRows
private theorem box27020_2_gram32_run0_eq : (box27020_2_gram30_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275)) = box27020_2_gram32_run0 := by decide +kernel

private theorem box27020_2_gram32_run : box27020_2_gram30_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275) = box27020_2_gram32_run0 :=
  box27020_2_gram32_run0_eq

def box27020_2_gram32 : Tree 12 := .close 6 0xb86282b1b281827121303275
private theorem box27020_2_gram32_checked : box27020_2_gram32.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box27020_2_gram32_run (by decide +kernel)

def box27020_2_gram30 : Tree 12 := .split 7 0x21505041b59754919751b1759175 3 7 (144398653098169) box27020_2_gram31 box27020_2_gram32
private theorem box27020_2_gram30_checked : box27020_2_gram30.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box27020_2_gram30_run box27020_2_gram30_left_eq box27020_2_gram30_right_eq box27020_2_gram31_checked box27020_2_gram32_checked

def box27020_2_gram28 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-63039195157743) box27020_2_gram29 box27020_2_gram30
private theorem box27020_2_gram28_checked : box27020_2_gram28.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_2_gram28_run box27020_2_gram28_left_eq box27020_2_gram28_right_eq box27020_2_gram29_checked box27020_2_gram30_checked

def box27020_2_gram10 : Tree 12 := .split 2 0x42103210 3 7 (101566519638333) box27020_2_gram11 box27020_2_gram28
private theorem box27020_2_gram10_checked : box27020_2_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_2_gram10_run box27020_2_gram10_left_eq box27020_2_gram10_right_eq box27020_2_gram11_checked box27020_2_gram28_checked

def box27020_2_gram0 : Tree 12 := .split 13 0x5410502121505041502121505491b19592759154a15261525491 1 7 (-110324860391599) box27020_2_gram1 box27020_2_gram10
private theorem box27020_2_gram0_checked : box27020_2_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_2_start = true :=
  Tree.checkToFrom_split_eq box27020_2_gram0_run box27020_2_gram0_left_eq box27020_2_gram0_right_eq box27020_2_gram1_checked box27020_2_gram10_checked

def box27020_2 : CoherenceTree 12 := .box box27020_2_gram0

theorem box27020_2_checked : box27020_2.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27020_2_gram0)
    box27020_2_start_eq box27020_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
