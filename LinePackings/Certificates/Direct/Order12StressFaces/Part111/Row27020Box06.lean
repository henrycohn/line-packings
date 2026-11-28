module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27020_6_start : Option (Grid 12) := box27020_6_startRows.map Grid.ofRows
private theorem box27020_6_start_eq : (some (angleStart row27020Pattern row27020Cuts (206004498580110, 206373934487043))) = box27020_6_start := by decide +kernel

private def box27020_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_start.bind (run row27020Orientation.signs 21 0x549193413210b495749550212150541082715041502121507395b1957195927591545043a15261525491))).map Grid.toRows)
private def box27020_6_gram0_run0 : Option (Grid 12) := box27020_6_gram0_run0Rows.map Grid.ofRows
private theorem box27020_6_gram0_run0_eq : (box27020_6_start.bind (run row27020Orientation.signs 21 0x549193413210b495749550212150541082715041502121507395b1957195927591545043a15261525491)) = box27020_6_gram0_run0 := by decide +kernel

private theorem box27020_6_gram0_run : box27020_6_start.bind (run row27020Orientation.signs 21 0x549193413210b495749550212150541082715041502121507395b1957195927591545043a15261525491) = box27020_6_gram0_run0 :=
  box27020_6_gram0_run0_eq

private def box27020_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram0_run0 0 0 1 7 (-114108016083078) false).map Grid.toRows)
private def box27020_6_gram0_left : Option (Grid 12) := box27020_6_gram0_leftRows.map Grid.ofRows
private theorem box27020_6_gram0_left_eq : splitChild? row27020Orientation.signs box27020_6_gram0_run0 0 0 1 7 (-114108016083078) false = box27020_6_gram0_left := by decide +kernel

private def box27020_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram0_run0 0 0 1 7 (-114108016083078) true).map Grid.toRows)
private def box27020_6_gram0_right : Option (Grid 12) := box27020_6_gram0_rightRows.map Grid.ofRows
private theorem box27020_6_gram0_right_eq : splitChild? row27020Orientation.signs box27020_6_gram0_run0 0 0 1 7 (-114108016083078) true = box27020_6_gram0_right := by decide +kernel

private def box27020_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram0_left.bind (run row27020Orientation.signs 32 0x321021a992b63295b2539143b372935292a1968193412130321092b63295b394b253914398a193412130b3873295b3949253914393417341914393527451934154103210b59792a621a5a175975391439352502161b896a7a287b18792a6a28671a521a5a175a7818271))).map Grid.toRows)
private def box27020_6_gram1_run0 : Option (Grid 12) := box27020_6_gram1_run0Rows.map Grid.ofRows
private theorem box27020_6_gram1_run0_eq : (box27020_6_gram0_left.bind (run row27020Orientation.signs 32 0x321021a992b63295b2539143b372935292a1968193412130321092b63295b394b253914398a193412130b3873295b3949253914393417341914393527451934154103210b59792a621a5a175975391439352502161b896a7a287b18792a6a28671a521a5a175a7818271)) = box27020_6_gram1_run0 := by decide +kernel

private def box27020_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram1_run0.bind (run row27020Orientation.signs 21 0x321021a992b63295b2539143b372935292a1968193412130321092b63295b394b253914398a193412130))).map Grid.toRows)
private def box27020_6_gram1_run32 : Option (Grid 12) := box27020_6_gram1_run32Rows.map Grid.ofRows
private theorem box27020_6_gram1_run32_eq : (box27020_6_gram1_run0.bind (run row27020Orientation.signs 21 0x321021a992b63295b2539143b372935292a1968193412130321092b63295b394b253914398a193412130)) = box27020_6_gram1_run32 := by decide +kernel

private theorem box27020_6_gram1_run : box27020_6_gram0_left.bind (run row27020Orientation.signs 53 0x321021a992b63295b2539143b372935292a1968193412130321092b63295b394b253914398a193412130b3873295b3949253914393417341914393527451934154103210b59792a621a5a175975391439352502161b896a7a287b18792a6a28671a521a5a175a7818271) = box27020_6_gram1_run32 :=
  run_from_eq row27020Orientation.signs 32 21 0x321021a992b63295b2539143b372935292a1968193412130321092b63295b394b253914398a193412130b3873295b3949253914393417341914393527451934154103210b59792a621a5a175975391439352502161b896a7a287b18792a6a28671a521a5a175a7818271 box27020_6_gram1_run0_eq (box27020_6_gram1_run32_eq)

def box27020_6_gram1 : Tree 12 := .close 53 0x321021a992b63295b2539143b372935292a1968193412130321092b63295b394b253914398a193412130b3873295b3949253914393417341914393527451934154103210b59792a621a5a175975391439352502161b896a7a287b18792a6a28671a521a5a175a7818271
private theorem box27020_6_gram1_checked : box27020_6_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_6_gram1_run (by decide +kernel)

private theorem box27020_6_gram2_run : box27020_6_gram0_right.bind (run row27020Orientation.signs 0 0x0) = box27020_6_gram0_right :=
  run_from_zero row27020Orientation.signs 0 box27020_6_gram0_right

private def box27020_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram0_right 0 0 3 7 (100332104379002) false).map Grid.toRows)
private def box27020_6_gram2_left : Option (Grid 12) := box27020_6_gram2_leftRows.map Grid.ofRows
private theorem box27020_6_gram2_left_eq : splitChild? row27020Orientation.signs box27020_6_gram0_right 0 0 3 7 (100332104379002) false = box27020_6_gram2_left := by decide +kernel

private def box27020_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram0_right 0 0 3 7 (100332104379002) true).map Grid.toRows)
private def box27020_6_gram2_right : Option (Grid 12) := box27020_6_gram2_rightRows.map Grid.ofRows
private theorem box27020_6_gram2_right_eq : splitChild? row27020Orientation.signs box27020_6_gram0_right 0 0 3 7 (100332104379002) true = box27020_6_gram2_right := by decide +kernel

private def box27020_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_6_gram3_run0 : Option (Grid 12) := box27020_6_gram3_run0Rows.map Grid.ofRows
private theorem box27020_6_gram3_run0_eq : (box27020_6_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_6_gram3_run0 := by decide +kernel

private theorem box27020_6_gram3_run : box27020_6_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_6_gram3_run0 :=
  box27020_6_gram3_run0_eq

private def box27020_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram3_run0 0 0 1 7 (-67975056881096) false).map Grid.toRows)
private def box27020_6_gram3_left : Option (Grid 12) := box27020_6_gram3_leftRows.map Grid.ofRows
private theorem box27020_6_gram3_left_eq : splitChild? row27020Orientation.signs box27020_6_gram3_run0 0 0 1 7 (-67975056881096) false = box27020_6_gram3_left := by decide +kernel

private def box27020_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram3_run0 0 0 1 7 (-67975056881096) true).map Grid.toRows)
private def box27020_6_gram3_right : Option (Grid 12) := box27020_6_gram3_rightRows.map Grid.ofRows
private theorem box27020_6_gram3_right_eq : splitChild? row27020Orientation.signs box27020_6_gram3_run0 0 0 1 7 (-67975056881096) true = box27020_6_gram3_right := by decide +kernel

private def box27020_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451))).map Grid.toRows)
private def box27020_6_gram4_run0 : Option (Grid 12) := box27020_6_gram4_run0Rows.map Grid.ofRows
private theorem box27020_6_gram4_run0_eq : (box27020_6_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451)) = box27020_6_gram4_run0 := by decide +kernel

private theorem box27020_6_gram4_run : box27020_6_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451) = box27020_6_gram4_run0 :=
  box27020_6_gram4_run0_eq

private def box27020_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram4_run0 0 0 3 7 (60198106232490) false).map Grid.toRows)
private def box27020_6_gram4_left : Option (Grid 12) := box27020_6_gram4_leftRows.map Grid.ofRows
private theorem box27020_6_gram4_left_eq : splitChild? row27020Orientation.signs box27020_6_gram4_run0 0 0 3 7 (60198106232490) false = box27020_6_gram4_left := by decide +kernel

private def box27020_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram4_run0 0 0 3 7 (60198106232490) true).map Grid.toRows)
private def box27020_6_gram4_right : Option (Grid 12) := box27020_6_gram4_rightRows.map Grid.ofRows
private theorem box27020_6_gram4_right_eq : splitChild? row27020Orientation.signs box27020_6_gram4_run0 0 0 3 7 (60198106232490) true = box27020_6_gram4_right := by decide +kernel

private theorem box27020_6_gram5_run : box27020_6_gram4_left.bind (run row27020Orientation.signs 0 0x0) = box27020_6_gram4_left :=
  run_from_zero row27020Orientation.signs 0 box27020_6_gram4_left

private def box27020_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram4_left 0 0 1 7 (-91041536482087) false).map Grid.toRows)
private def box27020_6_gram5_left : Option (Grid 12) := box27020_6_gram5_leftRows.map Grid.ofRows
private theorem box27020_6_gram5_left_eq : splitChild? row27020Orientation.signs box27020_6_gram4_left 0 0 1 7 (-91041536482087) false = box27020_6_gram5_left := by decide +kernel

private def box27020_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram4_left 0 0 1 7 (-91041536482087) true).map Grid.toRows)
private def box27020_6_gram5_right : Option (Grid 12) := box27020_6_gram5_rightRows.map Grid.ofRows
private theorem box27020_6_gram5_right_eq : splitChild? row27020Orientation.signs box27020_6_gram4_left 0 0 1 7 (-91041536482087) true = box27020_6_gram5_right := by decide +kernel

private def box27020_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram5_left.bind (run row27020Orientation.signs 14 0x321021509341504192a6b174915496a7b187a286a781547182717431))).map Grid.toRows)
private def box27020_6_gram6_run0 : Option (Grid 12) := box27020_6_gram6_run0Rows.map Grid.ofRows
private theorem box27020_6_gram6_run0_eq : (box27020_6_gram5_left.bind (run row27020Orientation.signs 14 0x321021509341504192a6b174915496a7b187a286a781547182717431)) = box27020_6_gram6_run0 := by decide +kernel

private theorem box27020_6_gram6_run : box27020_6_gram5_left.bind (run row27020Orientation.signs 14 0x321021509341504192a6b174915496a7b187a286a781547182717431) = box27020_6_gram6_run0 :=
  box27020_6_gram6_run0_eq

private def box27020_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram6_run0 0 0 3 7 (40131107159234) false).map Grid.toRows)
private def box27020_6_gram6_left : Option (Grid 12) := box27020_6_gram6_leftRows.map Grid.ofRows
private theorem box27020_6_gram6_left_eq : splitChild? row27020Orientation.signs box27020_6_gram6_run0 0 0 3 7 (40131107159234) false = box27020_6_gram6_left := by decide +kernel

private def box27020_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram6_run0 0 0 3 7 (40131107159234) true).map Grid.toRows)
private def box27020_6_gram6_right : Option (Grid 12) := box27020_6_gram6_rightRows.map Grid.ofRows
private theorem box27020_6_gram6_right_eq : splitChild? row27020Orientation.signs box27020_6_gram6_run0 0 0 3 7 (40131107159234) true = box27020_6_gram6_right := by decide +kernel

private def box27020_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram6_left.bind (run row27020Orientation.signs 21 0x312032b7b394b2539352b471934153413270b597b394b174917497539352b47154715371974174317031))).map Grid.toRows)
private def box27020_6_gram7_run0 : Option (Grid 12) := box27020_6_gram7_run0Rows.map Grid.ofRows
private theorem box27020_6_gram7_run0_eq : (box27020_6_gram6_left.bind (run row27020Orientation.signs 21 0x312032b7b394b2539352b471934153413270b597b394b174917497539352b47154715371974174317031)) = box27020_6_gram7_run0 := by decide +kernel

private theorem box27020_6_gram7_run : box27020_6_gram6_left.bind (run row27020Orientation.signs 21 0x312032b7b394b2539352b471934153413270b597b394b174917497539352b47154715371974174317031) = box27020_6_gram7_run0 :=
  box27020_6_gram7_run0_eq

def box27020_6_gram7 : Tree 12 := .close 21 0x312032b7b394b2539352b471934153413270b597b394b174917497539352b47154715371974174317031
private theorem box27020_6_gram7_checked : box27020_6_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27020_6_gram7_run (by decide +kernel)

private def box27020_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram6_right.bind (run row27020Orientation.signs 29 0x321032b721b7b394b174b173b253b3729352213032b792b6b394b253935292b6b394b253b4719341b597b394b174917497539352b47153717431))).map Grid.toRows)
private def box27020_6_gram8_run0 : Option (Grid 12) := box27020_6_gram8_run0Rows.map Grid.ofRows
private theorem box27020_6_gram8_run0_eq : (box27020_6_gram6_right.bind (run row27020Orientation.signs 29 0x321032b721b7b394b174b173b253b3729352213032b792b6b394b253935292b6b394b253b4719341b597b394b174917497539352b47153717431)) = box27020_6_gram8_run0 := by decide +kernel

private theorem box27020_6_gram8_run : box27020_6_gram6_right.bind (run row27020Orientation.signs 29 0x321032b721b7b394b174b173b253b3729352213032b792b6b394b253935292b6b394b253b4719341b597b394b174917497539352b47153717431) = box27020_6_gram8_run0 :=
  box27020_6_gram8_run0_eq

def box27020_6_gram8 : Tree 12 := .close 29 0x321032b721b7b394b174b173b253b3729352213032b792b6b394b253935292b6b394b253b4719341b597b394b174917497539352b47153717431
private theorem box27020_6_gram8_checked : box27020_6_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27020_6_gram8_run (by decide +kernel)

def box27020_6_gram6 : Tree 12 := .split 14 0x321021509341504192a6b174915496a7b187a286a781547182717431 3 7 (40131107159234) box27020_6_gram7 box27020_6_gram8
private theorem box27020_6_gram6_checked : box27020_6_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27020_6_gram6_run box27020_6_gram6_left_eq box27020_6_gram6_right_eq box27020_6_gram7_checked box27020_6_gram8_checked

private def box27020_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram5_right.bind (run row27020Orientation.signs 18 0x54b0b450b540b0725491b281b471b0515041b597b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_6_gram9_run0 : Option (Grid 12) := box27020_6_gram9_run0Rows.map Grid.ofRows
private theorem box27020_6_gram9_run0_eq : (box27020_6_gram5_right.bind (run row27020Orientation.signs 18 0x54b0b450b540b0725491b281b471b0515041b597b1749174547197517451974174317031)) = box27020_6_gram9_run0 := by decide +kernel

private theorem box27020_6_gram9_run : box27020_6_gram5_right.bind (run row27020Orientation.signs 18 0x54b0b450b540b0725491b281b471b0515041b597b1749174547197517451974174317031) = box27020_6_gram9_run0 :=
  box27020_6_gram9_run0_eq

def box27020_6_gram9 : Tree 12 := .close 18 0x54b0b450b540b0725491b281b471b0515041b597b1749174547197517451974174317031
private theorem box27020_6_gram9_checked : box27020_6_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_6_gram9_run (by decide +kernel)

def box27020_6_gram5 : Tree 12 := .split 0 0x0 1 7 (-91041536482087) box27020_6_gram6 box27020_6_gram9
private theorem box27020_6_gram5_checked : box27020_6_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_6_gram5_run box27020_6_gram5_left_eq box27020_6_gram5_right_eq box27020_6_gram6_checked box27020_6_gram9_checked

private def box27020_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753))).map Grid.toRows)
private def box27020_6_gram10_run0 : Option (Grid 12) := box27020_6_gram10_run0Rows.map Grid.ofRows
private theorem box27020_6_gram10_run0_eq : (box27020_6_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753)) = box27020_6_gram10_run0 := by decide +kernel

private theorem box27020_6_gram10_run : box27020_6_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753) = box27020_6_gram10_run0 :=
  box27020_6_gram10_run0_eq

private def box27020_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram10_run0 0 0 1 7 (-91041536482087) false).map Grid.toRows)
private def box27020_6_gram10_left : Option (Grid 12) := box27020_6_gram10_leftRows.map Grid.ofRows
private theorem box27020_6_gram10_left_eq : splitChild? row27020Orientation.signs box27020_6_gram10_run0 0 0 1 7 (-91041536482087) false = box27020_6_gram10_left := by decide +kernel

private def box27020_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram10_run0 0 0 1 7 (-91041536482087) true).map Grid.toRows)
private def box27020_6_gram10_right : Option (Grid 12) := box27020_6_gram10_rightRows.map Grid.ofRows
private theorem box27020_6_gram10_right_eq : splitChild? row27020Orientation.signs box27020_6_gram10_run0 0 0 1 7 (-91041536482087) true = box27020_6_gram10_right := by decide +kernel

private def box27020_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram10_left.bind (run row27020Orientation.signs 32 0x319493529152527153212130321032b792b6b394b453b253b352935293412130b59792b6b495b394b5739753b2539143b3529352934192b6b495b394b573b2539143b3529352934154103210b59792b6b4959753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7813271))).map Grid.toRows)
private def box27020_6_gram11_run0 : Option (Grid 12) := box27020_6_gram11_run0Rows.map Grid.ofRows
private theorem box27020_6_gram11_run0_eq : (box27020_6_gram10_left.bind (run row27020Orientation.signs 32 0x319493529152527153212130321032b792b6b394b453b253b352935293412130b59792b6b495b394b5739753b2539143b3529352934192b6b495b394b573b2539143b3529352934154103210b59792b6b4959753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7813271)) = box27020_6_gram11_run0 := by decide +kernel

private def box27020_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram11_run0.bind (run row27020Orientation.signs 30 0x319493529152527153212130321032b792b6b394b453b253b352935293412130b59792b6b495b394b5739753b2539143b3529352934192b6b495b394))).map Grid.toRows)
private def box27020_6_gram11_run32 : Option (Grid 12) := box27020_6_gram11_run32Rows.map Grid.ofRows
private theorem box27020_6_gram11_run32_eq : (box27020_6_gram11_run0.bind (run row27020Orientation.signs 30 0x319493529152527153212130321032b792b6b394b453b253b352935293412130b59792b6b495b394b5739753b2539143b3529352934192b6b495b394)) = box27020_6_gram11_run32 := by decide +kernel

private theorem box27020_6_gram11_run : box27020_6_gram10_left.bind (run row27020Orientation.signs 62 0x319493529152527153212130321032b792b6b394b453b253b352935293412130b59792b6b495b394b5739753b2539143b3529352934192b6b495b394b573b2539143b3529352934154103210b59792b6b4959753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7813271) = box27020_6_gram11_run32 :=
  run_from_eq row27020Orientation.signs 32 30 0x319493529152527153212130321032b792b6b394b453b253b352935293412130b59792b6b495b394b5739753b2539143b3529352934192b6b495b394b573b2539143b3529352934154103210b59792b6b4959753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7813271 box27020_6_gram11_run0_eq (box27020_6_gram11_run32_eq)

def box27020_6_gram11 : Tree 12 := .close 62 0x319493529152527153212130321032b792b6b394b453b253b352935293412130b59792b6b495b394b5739753b2539143b3529352934192b6b495b394b573b2539143b3529352934154103210b59792b6b4959753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7813271
private theorem box27020_6_gram11_checked : box27020_6_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_6_gram11_run (by decide +kernel)

private def box27020_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram10_right.bind (run row27020Orientation.signs 8 0xb25332102150b05150415491b1759154))).map Grid.toRows)
private def box27020_6_gram12_run0 : Option (Grid 12) := box27020_6_gram12_run0Rows.map Grid.ofRows
private theorem box27020_6_gram12_run0_eq : (box27020_6_gram10_right.bind (run row27020Orientation.signs 8 0xb25332102150b05150415491b1759154)) = box27020_6_gram12_run0 := by decide +kernel

private theorem box27020_6_gram12_run : box27020_6_gram10_right.bind (run row27020Orientation.signs 8 0xb25332102150b05150415491b1759154) = box27020_6_gram12_run0 :=
  box27020_6_gram12_run0_eq

private def box27020_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram12_run0 0 0 3 7 (80265105305746) false).map Grid.toRows)
private def box27020_6_gram12_left : Option (Grid 12) := box27020_6_gram12_leftRows.map Grid.ofRows
private theorem box27020_6_gram12_left_eq : splitChild? row27020Orientation.signs box27020_6_gram12_run0 0 0 3 7 (80265105305746) false = box27020_6_gram12_left := by decide +kernel

private def box27020_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram12_run0 0 0 3 7 (80265105305746) true).map Grid.toRows)
private def box27020_6_gram12_right : Option (Grid 12) := box27020_6_gram12_rightRows.map Grid.ofRows
private theorem box27020_6_gram12_right_eq : splitChild? row27020Orientation.signs box27020_6_gram12_run0 0 0 3 7 (80265105305746) true = box27020_6_gram12_right := by decide +kernel

private def box27020_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram12_left.bind (run row27020Orientation.signs 32 0x54325341423154b0b54042302130321042b721b7b59732b5b394b174b054b1739753b453b253b053b072b35293525491b281b371b05197419341534150413270b450b597b38792b6b1749174827381739753b253b072b4715471537174317031))).map Grid.toRows)
private def box27020_6_gram13_run0 : Option (Grid 12) := box27020_6_gram13_run0Rows.map Grid.ofRows
private theorem box27020_6_gram13_run0_eq : (box27020_6_gram12_left.bind (run row27020Orientation.signs 32 0x54325341423154b0b54042302130321042b721b7b59732b5b394b174b054b1739753b453b253b053b072b35293525491b281b371b05197419341534150413270b450b597b38792b6b1749174827381739753b253b072b4715471537174317031)) = box27020_6_gram13_run0 := by decide +kernel

private def box27020_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram13_run0.bind (run row27020Orientation.signs 16 0x54325341423154b0b54042302130321042b721b7b59732b5b394b174b054b173))).map Grid.toRows)
private def box27020_6_gram13_run32 : Option (Grid 12) := box27020_6_gram13_run32Rows.map Grid.ofRows
private theorem box27020_6_gram13_run32_eq : (box27020_6_gram13_run0.bind (run row27020Orientation.signs 16 0x54325341423154b0b54042302130321042b721b7b59732b5b394b174b054b173)) = box27020_6_gram13_run32 := by decide +kernel

private theorem box27020_6_gram13_run : box27020_6_gram12_left.bind (run row27020Orientation.signs 48 0x54325341423154b0b54042302130321042b721b7b59732b5b394b174b054b1739753b453b253b053b072b35293525491b281b371b05197419341534150413270b450b597b38792b6b1749174827381739753b253b072b4715471537174317031) = box27020_6_gram13_run32 :=
  run_from_eq row27020Orientation.signs 32 16 0x54325341423154b0b54042302130321042b721b7b59732b5b394b174b054b1739753b453b253b053b072b35293525491b281b371b05197419341534150413270b450b597b38792b6b1749174827381739753b253b072b4715471537174317031 box27020_6_gram13_run0_eq (box27020_6_gram13_run32_eq)

def box27020_6_gram13 : Tree 12 := .close 48 0x54325341423154b0b54042302130321042b721b7b59732b5b394b174b054b1739753b453b253b053b072b35293525491b281b371b05197419341534150413270b450b597b38792b6b1749174827381739753b253b072b4715471537174317031
private theorem box27020_6_gram13_checked : box27020_6_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27020_6_gram13_run (by decide +kernel)

private def box27020_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram12_right.bind (run row27020Orientation.signs 32 0x312032b7b39493529341321092b696b59174b5739753b453b352935221303210b59792b6b253b372b450213096a7b375a7539753b253b072b3715371327174317031))).map Grid.toRows)
private def box27020_6_gram14_run0 : Option (Grid 12) := box27020_6_gram14_run0Rows.map Grid.ofRows
private theorem box27020_6_gram14_run0_eq : (box27020_6_gram12_right.bind (run row27020Orientation.signs 32 0x312032b7b39493529341321092b696b59174b5739753b453b352935221303210b59792b6b253b372b450213096a7b375a7539753b253b072b3715371327174317031)) = box27020_6_gram14_run0 := by decide +kernel

private def box27020_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram14_run0.bind (run row27020Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27020_6_gram14_run32 : Option (Grid 12) := box27020_6_gram14_run32Rows.map Grid.ofRows
private theorem box27020_6_gram14_run32_eq : (box27020_6_gram14_run0.bind (run row27020Orientation.signs 1 0x3120)) = box27020_6_gram14_run32 := by decide +kernel

private theorem box27020_6_gram14_run : box27020_6_gram12_right.bind (run row27020Orientation.signs 33 0x312032b7b39493529341321092b696b59174b5739753b453b352935221303210b59792b6b253b372b450213096a7b375a7539753b253b072b3715371327174317031) = box27020_6_gram14_run32 :=
  run_from_eq row27020Orientation.signs 32 1 0x312032b7b39493529341321092b696b59174b5739753b453b352935221303210b59792b6b253b372b450213096a7b375a7539753b253b072b3715371327174317031 box27020_6_gram14_run0_eq (box27020_6_gram14_run32_eq)

def box27020_6_gram14 : Tree 12 := .close 33 0x312032b7b39493529341321092b696b59174b5739753b453b352935221303210b59792b6b253b372b450213096a7b375a7539753b253b072b3715371327174317031
private theorem box27020_6_gram14_checked : box27020_6_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27020_6_gram14_run (by decide +kernel)

def box27020_6_gram12 : Tree 12 := .split 8 0xb25332102150b05150415491b1759154 3 7 (80265105305746) box27020_6_gram13 box27020_6_gram14
private theorem box27020_6_gram12_checked : box27020_6_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_6_gram12_run box27020_6_gram12_left_eq box27020_6_gram12_right_eq box27020_6_gram13_checked box27020_6_gram14_checked

def box27020_6_gram10 : Tree 12 := .split 3 0xb375b5979753 1 7 (-91041536482087) box27020_6_gram11 box27020_6_gram12
private theorem box27020_6_gram10_checked : box27020_6_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_6_gram10_run box27020_6_gram10_left_eq box27020_6_gram10_right_eq box27020_6_gram11_checked box27020_6_gram12_checked

def box27020_6_gram4 : Tree 12 := .split 5 0x96a7b187a78182717451 3 7 (60198106232490) box27020_6_gram5 box27020_6_gram10
private theorem box27020_6_gram4_checked : box27020_6_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_6_gram4_run box27020_6_gram4_left_eq box27020_6_gram4_right_eq box27020_6_gram5_checked box27020_6_gram10_checked

private def box27020_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram3_right.bind (run row27020Orientation.signs 32 0xb394b253b072b450b394b253b072b450b394b253b072b450b394b253b072b450b075b394b253b0727031b450b394b253b0727341b4507495b075b394b253b0727031b4503210b075b394b253b07273417031b4502150541032107495b075b0727341502121505410b2537052745150417031b597b3945491937197519341734191757451))).map Grid.toRows)
private def box27020_6_gram15_run0 : Option (Grid 12) := box27020_6_gram15_run0Rows.map Grid.ofRows
private theorem box27020_6_gram15_run0_eq : (box27020_6_gram3_right.bind (run row27020Orientation.signs 32 0xb394b253b072b450b394b253b072b450b394b253b072b450b394b253b072b450b075b394b253b0727031b450b394b253b0727341b4507495b075b394b253b0727031b4503210b075b394b253b07273417031b4502150541032107495b075b0727341502121505410b2537052745150417031b597b3945491937197519341734191757451)) = box27020_6_gram15_run0 := by decide +kernel

private def box27020_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram15_run0.bind (run row27020Orientation.signs 32 0xb394b253b072b450b394b253b072b450b394b253b072b450b394b253b072b450b075b394b253b0727031b450b394b253b0727341b4507495b075b394b253b0727031b450))).map Grid.toRows)
private def box27020_6_gram15_run32 : Option (Grid 12) := box27020_6_gram15_run32Rows.map Grid.ofRows
private theorem box27020_6_gram15_run32_eq : (box27020_6_gram15_run0.bind (run row27020Orientation.signs 32 0xb394b253b072b450b394b253b072b450b394b253b072b450b394b253b072b450b075b394b253b0727031b450b394b253b0727341b4507495b075b394b253b0727031b450)) = box27020_6_gram15_run32 := by decide +kernel

private def box27020_6_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram15_run32.bind (run row27020Orientation.signs 2 0xb394b253))).map Grid.toRows)
private def box27020_6_gram15_run64 : Option (Grid 12) := box27020_6_gram15_run64Rows.map Grid.ofRows
private theorem box27020_6_gram15_run64_eq : (box27020_6_gram15_run32.bind (run row27020Orientation.signs 2 0xb394b253)) = box27020_6_gram15_run64 := by decide +kernel

private theorem box27020_6_gram15_run : box27020_6_gram3_right.bind (run row27020Orientation.signs 66 0xb394b253b072b450b394b253b072b450b394b253b072b450b394b253b072b450b075b394b253b0727031b450b394b253b0727341b4507495b075b394b253b0727031b4503210b075b394b253b07273417031b4502150541032107495b075b0727341502121505410b2537052745150417031b597b3945491937197519341734191757451) = box27020_6_gram15_run64 :=
  run_from_eq row27020Orientation.signs 32 34 0xb394b253b072b450b394b253b072b450b394b253b072b450b394b253b072b450b075b394b253b0727031b450b394b253b0727341b4507495b075b394b253b0727031b4503210b075b394b253b07273417031b4502150541032107495b075b0727341502121505410b2537052745150417031b597b3945491937197519341734191757451 box27020_6_gram15_run0_eq (run_from_eq row27020Orientation.signs 32 2 0xb394b253b072b450b394b253b072b450b394b253b072b450b394b253b072b450b075b394b253b0727031b450b394b253b0727341b4507495b075b394b253b0727031b450 box27020_6_gram15_run32_eq (box27020_6_gram15_run64_eq))

private def box27020_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram15_run64 0 0 3 7 (62914723498365) false).map Grid.toRows)
private def box27020_6_gram15_left : Option (Grid 12) := box27020_6_gram15_leftRows.map Grid.ofRows
private theorem box27020_6_gram15_left_eq : splitChild? row27020Orientation.signs box27020_6_gram15_run64 0 0 3 7 (62914723498365) false = box27020_6_gram15_left := by decide +kernel

private def box27020_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram15_run64 0 0 3 7 (62914723498365) true).map Grid.toRows)
private def box27020_6_gram15_right : Option (Grid 12) := box27020_6_gram15_rightRows.map Grid.ofRows
private theorem box27020_6_gram15_right_eq : splitChild? row27020Orientation.signs box27020_6_gram15_run64 0 0 3 7 (62914723498365) true = box27020_6_gram15_right := by decide +kernel

private def box27020_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431))).map Grid.toRows)
private def box27020_6_gram16_run0 : Option (Grid 12) := box27020_6_gram16_run0Rows.map Grid.ofRows
private theorem box27020_6_gram16_run0_eq : (box27020_6_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431)) = box27020_6_gram16_run0 := by decide +kernel

private theorem box27020_6_gram16_run : box27020_6_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431) = box27020_6_gram16_run0 :=
  box27020_6_gram16_run0_eq

def box27020_6_gram16 : Tree 12 := .close 3 0x417371437431
private theorem box27020_6_gram16_checked : box27020_6_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27020_6_gram16_run (by decide +kernel)

private def box27020_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram15_right.bind (run row27020Orientation.signs 32 0xb043b472b072b3527042b281827132414231b54042302130321042b721b782b632b5b175b194b354b054b573b453b253b072b352549153412150b59732b5b3949174b2537053b372549193719751934153415041b450b075b3949174b253b072547174317031b450))).map Grid.toRows)
private def box27020_6_gram17_run0 : Option (Grid 12) := box27020_6_gram17_run0Rows.map Grid.ofRows
private theorem box27020_6_gram17_run0_eq : (box27020_6_gram15_right.bind (run row27020Orientation.signs 32 0xb043b472b072b3527042b281827132414231b54042302130321042b721b782b632b5b175b194b354b054b573b453b253b072b352549153412150b59732b5b3949174b2537053b372549193719751934153415041b450b075b3949174b253b072547174317031b450)) = box27020_6_gram17_run0 := by decide +kernel

private def box27020_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram17_run0.bind (run row27020Orientation.signs 20 0xb043b472b072b3527042b281827132414231b54042302130321042b721b782b632b5b175b194b354))).map Grid.toRows)
private def box27020_6_gram17_run32 : Option (Grid 12) := box27020_6_gram17_run32Rows.map Grid.ofRows
private theorem box27020_6_gram17_run32_eq : (box27020_6_gram17_run0.bind (run row27020Orientation.signs 20 0xb043b472b072b3527042b281827132414231b54042302130321042b721b782b632b5b175b194b354)) = box27020_6_gram17_run32 := by decide +kernel

private theorem box27020_6_gram17_run : box27020_6_gram15_right.bind (run row27020Orientation.signs 52 0xb043b472b072b3527042b281827132414231b54042302130321042b721b782b632b5b175b194b354b054b573b453b253b072b352549153412150b59732b5b3949174b2537053b372549193719751934153415041b450b075b3949174b253b072547174317031b450) = box27020_6_gram17_run32 :=
  run_from_eq row27020Orientation.signs 32 20 0xb043b472b072b3527042b281827132414231b54042302130321042b721b782b632b5b175b194b354b054b573b453b253b072b352549153412150b59732b5b3949174b2537053b372549193719751934153415041b450b075b3949174b253b072547174317031b450 box27020_6_gram17_run0_eq (box27020_6_gram17_run32_eq)

def box27020_6_gram17 : Tree 12 := .close 52 0xb043b472b072b3527042b281827132414231b54042302130321042b721b782b632b5b175b194b354b054b573b453b253b072b352549153412150b59732b5b3949174b2537053b372549193719751934153415041b450b075b3949174b253b072547174317031b450
private theorem box27020_6_gram17_checked : box27020_6_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27020_6_gram17_run (by decide +kernel)

def box27020_6_gram15 : Tree 12 := .split 66 0xb394b253b072b450b394b253b072b450b394b253b072b450b394b253b072b450b075b394b253b0727031b450b394b253b0727341b4507495b075b394b253b0727031b4503210b075b394b253b07273417031b4502150541032107495b075b0727341502121505410b2537052745150417031b597b3945491937197519341734191757451 3 7 (62914723498365) box27020_6_gram16 box27020_6_gram17
private theorem box27020_6_gram15_checked : box27020_6_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27020_6_gram15_run box27020_6_gram15_left_eq box27020_6_gram15_right_eq box27020_6_gram16_checked box27020_6_gram17_checked

def box27020_6_gram3 : Tree 12 := .split 1 0xb387 1 7 (-67975056881096) box27020_6_gram4 box27020_6_gram15
private theorem box27020_6_gram3_checked : box27020_6_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_6_gram3_run box27020_6_gram3_left_eq box27020_6_gram3_right_eq box27020_6_gram4_checked box27020_6_gram15_checked

private def box27020_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_6_gram18_run0 : Option (Grid 12) := box27020_6_gram18_run0Rows.map Grid.ofRows
private theorem box27020_6_gram18_run0_eq : (box27020_6_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_6_gram18_run0 := by decide +kernel

private theorem box27020_6_gram18_run : box27020_6_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_6_gram18_run0 :=
  box27020_6_gram18_run0_eq

private def box27020_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram18_run0 0 0 1 7 (-67975056881096) false).map Grid.toRows)
private def box27020_6_gram18_left : Option (Grid 12) := box27020_6_gram18_leftRows.map Grid.ofRows
private theorem box27020_6_gram18_left_eq : splitChild? row27020Orientation.signs box27020_6_gram18_run0 0 0 1 7 (-67975056881096) false = box27020_6_gram18_left := by decide +kernel

private def box27020_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram18_run0 0 0 1 7 (-67975056881096) true).map Grid.toRows)
private def box27020_6_gram18_right : Option (Grid 12) := box27020_6_gram18_rightRows.map Grid.ofRows
private theorem box27020_6_gram18_right_eq : splitChild? row27020Orientation.signs box27020_6_gram18_run0 0 0 1 7 (-67975056881096) true = box27020_6_gram18_right := by decide +kernel

private def box27020_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram18_left.bind (run row27020Orientation.signs 32 0xb074b0545473b45370437492b072b35297427032927142319721742154217321423021303210b597328792b682b69753b25392539143b3729352b281732153212130321092b68273b2817341423121304210b187b1758271327174517431))).map Grid.toRows)
private def box27020_6_gram19_run0 : Option (Grid 12) := box27020_6_gram19_run0Rows.map Grid.ofRows
private theorem box27020_6_gram19_run0_eq : (box27020_6_gram18_left.bind (run row27020Orientation.signs 32 0xb074b0545473b45370437492b072b35297427032927142319721742154217321423021303210b597328792b682b69753b25392539143b3729352b281732153212130321092b68273b2817341423121304210b187b1758271327174517431)) = box27020_6_gram19_run0 := by decide +kernel

private def box27020_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram19_run0.bind (run row27020Orientation.signs 15 0xb074b0545473b45370437492b072b3529742703292714231972174215421))).map Grid.toRows)
private def box27020_6_gram19_run32 : Option (Grid 12) := box27020_6_gram19_run32Rows.map Grid.ofRows
private theorem box27020_6_gram19_run32_eq : (box27020_6_gram19_run0.bind (run row27020Orientation.signs 15 0xb074b0545473b45370437492b072b3529742703292714231972174215421)) = box27020_6_gram19_run32 := by decide +kernel

private theorem box27020_6_gram19_run : box27020_6_gram18_left.bind (run row27020Orientation.signs 47 0xb074b0545473b45370437492b072b35297427032927142319721742154217321423021303210b597328792b682b69753b25392539143b3729352b281732153212130321092b68273b2817341423121304210b187b1758271327174517431) = box27020_6_gram19_run32 :=
  run_from_eq row27020Orientation.signs 32 15 0xb074b0545473b45370437492b072b35297427032927142319721742154217321423021303210b597328792b682b69753b25392539143b3729352b281732153212130321092b68273b2817341423121304210b187b1758271327174517431 box27020_6_gram19_run0_eq (box27020_6_gram19_run32_eq)

def box27020_6_gram19 : Tree 12 := .close 47 0xb074b0545473b45370437492b072b35297427032927142319721742154217321423021303210b597328792b682b69753b25392539143b3729352b281732153212130321092b68273b2817341423121304210b187b1758271327174517431
private theorem box27020_6_gram19_checked : box27020_6_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27020_6_gram19_run (by decide +kernel)

private def box27020_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram18_right.bind (run row27020Orientation.signs 10 0x925332102150b375b1755041b597975193419175))).map Grid.toRows)
private def box27020_6_gram20_run0 : Option (Grid 12) := box27020_6_gram20_run0Rows.map Grid.ofRows
private theorem box27020_6_gram20_run0_eq : (box27020_6_gram18_right.bind (run row27020Orientation.signs 10 0x925332102150b375b1755041b597975193419175)) = box27020_6_gram20_run0 := by decide +kernel

private theorem box27020_6_gram20_run : box27020_6_gram18_right.bind (run row27020Orientation.signs 10 0x925332102150b375b1755041b597975193419175) = box27020_6_gram20_run0 :=
  box27020_6_gram20_run0_eq

private def box27020_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram20_run0 0 0 3 7 (140466102525514) false).map Grid.toRows)
private def box27020_6_gram20_left : Option (Grid 12) := box27020_6_gram20_leftRows.map Grid.ofRows
private theorem box27020_6_gram20_left_eq : splitChild? row27020Orientation.signs box27020_6_gram20_run0 0 0 3 7 (140466102525514) false = box27020_6_gram20_left := by decide +kernel

private def box27020_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_6_gram20_run0 0 0 3 7 (140466102525514) true).map Grid.toRows)
private def box27020_6_gram20_right : Option (Grid 12) := box27020_6_gram20_rightRows.map Grid.ofRows
private theorem box27020_6_gram20_right_eq : splitChild? row27020Orientation.signs box27020_6_gram20_run0 0 0 3 7 (140466102525514) true = box27020_6_gram20_right := by decide +kernel

private def box27020_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram20_left.bind (run row27020Orientation.signs 32 0x312021b7328782b6b175b253b182b372827121303210328782b6b253b372213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273))).map Grid.toRows)
private def box27020_6_gram21_run0 : Option (Grid 12) := box27020_6_gram21_run0Rows.map Grid.ofRows
private theorem box27020_6_gram21_run0_eq : (box27020_6_gram20_left.bind (run row27020Orientation.signs 32 0x312021b7328782b6b175b253b182b372827121303210328782b6b253b372213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273)) = box27020_6_gram21_run0 := by decide +kernel

private def box27020_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram21_run0.bind (run row27020Orientation.signs 2 0x312021b7))).map Grid.toRows)
private def box27020_6_gram21_run32 : Option (Grid 12) := box27020_6_gram21_run32Rows.map Grid.ofRows
private theorem box27020_6_gram21_run32_eq : (box27020_6_gram21_run0.bind (run row27020Orientation.signs 2 0x312021b7)) = box27020_6_gram21_run32 := by decide +kernel

private theorem box27020_6_gram21_run : box27020_6_gram20_left.bind (run row27020Orientation.signs 34 0x312021b7328782b6b175b253b182b372827121303210328782b6b253b372213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273) = box27020_6_gram21_run32 :=
  run_from_eq row27020Orientation.signs 32 2 0x312021b7328782b6b175b253b182b372827121303210328782b6b253b372213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273 box27020_6_gram21_run0_eq (box27020_6_gram21_run32_eq)

def box27020_6_gram21 : Tree 12 := .close 34 0x312021b7328782b6b175b253b182b372827121303210328782b6b253b372213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273
private theorem box27020_6_gram21_checked : box27020_6_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27020_6_gram21_run (by decide +kernel)

private def box27020_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_6_gram20_right.bind (run row27020Orientation.signs 10 0x91439372917292719721213092b7937532759753))).map Grid.toRows)
private def box27020_6_gram22_run0 : Option (Grid 12) := box27020_6_gram22_run0Rows.map Grid.ofRows
private theorem box27020_6_gram22_run0_eq : (box27020_6_gram20_right.bind (run row27020Orientation.signs 10 0x91439372917292719721213092b7937532759753)) = box27020_6_gram22_run0 := by decide +kernel

private theorem box27020_6_gram22_run : box27020_6_gram20_right.bind (run row27020Orientation.signs 10 0x91439372917292719721213092b7937532759753) = box27020_6_gram22_run0 :=
  box27020_6_gram22_run0_eq

def box27020_6_gram22 : Tree 12 := .close 10 0x91439372917292719721213092b7937532759753
private theorem box27020_6_gram22_checked : box27020_6_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box27020_6_gram22_run (by decide +kernel)

def box27020_6_gram20 : Tree 12 := .split 10 0x925332102150b375b1755041b597975193419175 3 7 (140466102525514) box27020_6_gram21 box27020_6_gram22
private theorem box27020_6_gram20_checked : box27020_6_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box27020_6_gram20_run box27020_6_gram20_left_eq box27020_6_gram20_right_eq box27020_6_gram21_checked box27020_6_gram22_checked

def box27020_6_gram18 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-67975056881096) box27020_6_gram19 box27020_6_gram20
private theorem box27020_6_gram18_checked : box27020_6_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_6_gram18_run box27020_6_gram18_left_eq box27020_6_gram18_right_eq box27020_6_gram19_checked box27020_6_gram20_checked

def box27020_6_gram2 : Tree 12 := .split 0 0x0 3 7 (100332104379002) box27020_6_gram3 box27020_6_gram18
private theorem box27020_6_gram2_checked : box27020_6_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_6_gram2_run box27020_6_gram2_left_eq box27020_6_gram2_right_eq box27020_6_gram3_checked box27020_6_gram18_checked

def box27020_6_gram0 : Tree 12 := .split 21 0x549193413210b495749550212150541082715041502121507395b1957195927591545043a15261525491 1 7 (-114108016083078) box27020_6_gram1 box27020_6_gram2
private theorem box27020_6_gram0_checked : box27020_6_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_6_start = true :=
  Tree.checkToFrom_split_eq box27020_6_gram0_run box27020_6_gram0_left_eq box27020_6_gram0_right_eq box27020_6_gram1_checked box27020_6_gram2_checked

def box27020_6 : CoherenceTree 12 := .box box27020_6_gram0

theorem box27020_6_checked : box27020_6.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27020_6_gram0)
    box27020_6_start_eq box27020_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
