module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27921_6_start : Option (Grid 12) := box27921_6_startRows.map Grid.ofRows
private theorem box27921_6_start_eq : (some (angleStart row27921Pattern row27921Cuts (207851678114774, 208221114021707))) = box27921_6_start := by decide +kernel

private def box27921_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_start.bind (run row27921Orientation.signs 9 0x64a86481502161a8a1848593b093b1526152))).map Grid.toRows)
private def box27921_6_gram0_run0 : Option (Grid 12) := box27921_6_gram0_run0Rows.map Grid.ofRows
private theorem box27921_6_gram0_run0_eq : (box27921_6_start.bind (run row27921Orientation.signs 9 0x64a86481502161a8a1848593b093b1526152)) = box27921_6_gram0_run0 := by decide +kernel

private theorem box27921_6_gram0_run : box27921_6_start.bind (run row27921Orientation.signs 9 0x64a86481502161a8a1848593b093b1526152) = box27921_6_gram0_run0 :=
  box27921_6_gram0_run0_eq

private def box27921_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_6_gram0_run0 0 0 1 11 (101547116483913) false).map Grid.toRows)
private def box27921_6_gram0_left : Option (Grid 12) := box27921_6_gram0_leftRows.map Grid.ofRows
private theorem box27921_6_gram0_left_eq : splitChild? row27921Orientation.signs box27921_6_gram0_run0 0 0 1 11 (101547116483913) false = box27921_6_gram0_left := by decide +kernel

private def box27921_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_6_gram0_run0 0 0 1 11 (101547116483913) true).map Grid.toRows)
private def box27921_6_gram0_right : Option (Grid 12) := box27921_6_gram0_rightRows.map Grid.ofRows
private theorem box27921_6_gram0_right_eq : splitChild? row27921Orientation.signs box27921_6_gram0_run0 0 0 1 11 (101547116483913) true = box27921_6_gram0_right := by decide +kernel

private def box27921_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram0_left.bind (run row27921Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27921_6_gram1_run0 : Option (Grid 12) := box27921_6_gram1_run0Rows.map Grid.ofRows
private theorem box27921_6_gram1_run0_eq : (box27921_6_gram0_left.bind (run row27921Orientation.signs 2 0x91b881b3)) = box27921_6_gram1_run0 := by decide +kernel

private theorem box27921_6_gram1_run : box27921_6_gram0_left.bind (run row27921Orientation.signs 2 0x91b881b3) = box27921_6_gram1_run0 :=
  box27921_6_gram1_run0_eq

private def box27921_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_6_gram1_run0 0 0 1 11 (70558735841741) false).map Grid.toRows)
private def box27921_6_gram1_left : Option (Grid 12) := box27921_6_gram1_leftRows.map Grid.ofRows
private theorem box27921_6_gram1_left_eq : splitChild? row27921Orientation.signs box27921_6_gram1_run0 0 0 1 11 (70558735841741) false = box27921_6_gram1_left := by decide +kernel

private def box27921_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_6_gram1_run0 0 0 1 11 (70558735841741) true).map Grid.toRows)
private def box27921_6_gram1_right : Option (Grid 12) := box27921_6_gram1_rightRows.map Grid.ofRows
private theorem box27921_6_gram1_right_eq : splitChild? row27921Orientation.signs box27921_6_gram1_run0 0 0 1 11 (70558735841741) true = box27921_6_gram1_right := by decide +kernel

private def box27921_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram1_left.bind (run row27921Orientation.signs 11 0xb26161b021b0b21061a821b5a18481b3b251b051b031))).map Grid.toRows)
private def box27921_6_gram2_run0 : Option (Grid 12) := box27921_6_gram2_run0Rows.map Grid.ofRows
private theorem box27921_6_gram2_run0_eq : (box27921_6_gram1_left.bind (run row27921Orientation.signs 11 0xb26161b021b0b21061a821b5a18481b3b251b051b031)) = box27921_6_gram2_run0 := by decide +kernel

private theorem box27921_6_gram2_run : box27921_6_gram1_left.bind (run row27921Orientation.signs 11 0xb26161b021b0b21061a821b5a18481b3b251b051b031) = box27921_6_gram2_run0 :=
  box27921_6_gram2_run0_eq

def box27921_6_gram2 : Tree 12 := .close 11 0xb26161b021b0b21061a821b5a18481b3b251b051b031
private theorem box27921_6_gram2_checked : box27921_6_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_6_gram2_run (by decide +kernel)

private def box27921_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram1_right.bind (run row27921Orientation.signs 32 0x32b1213032b121303210b2a632b1a281213082b332b1213032105287b2a682a632b1a281213082a682b332b163103210b2a6a28121b082b332b1ba81b26161b021b0321054b861a860b4a1848193b261b45161b021b054b861a8a184608485b391b381b380b3b25353b1b481b451b031))).map Grid.toRows)
private def box27921_6_gram3_run0 : Option (Grid 12) := box27921_6_gram3_run0Rows.map Grid.ofRows
private theorem box27921_6_gram3_run0_eq : (box27921_6_gram1_right.bind (run row27921Orientation.signs 32 0x32b1213032b121303210b2a632b1a281213082b332b1213032105287b2a682a632b1a281213082a682b332b163103210b2a6a28121b082b332b1ba81b26161b021b0321054b861a860b4a1848193b261b45161b021b054b861a8a184608485b391b381b380b3b25353b1b481b451b031)) = box27921_6_gram3_run0 := by decide +kernel

private def box27921_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram3_run0.bind (run row27921Orientation.signs 24 0x32b1213032b121303210b2a632b1a281213082b332b1213032105287b2a682a632b1a281213082a682b332b163103210))).map Grid.toRows)
private def box27921_6_gram3_run32 : Option (Grid 12) := box27921_6_gram3_run32Rows.map Grid.ofRows
private theorem box27921_6_gram3_run32_eq : (box27921_6_gram3_run0.bind (run row27921Orientation.signs 24 0x32b1213032b121303210b2a632b1a281213082b332b1213032105287b2a682a632b1a281213082a682b332b163103210)) = box27921_6_gram3_run32 := by decide +kernel

private theorem box27921_6_gram3_run : box27921_6_gram1_right.bind (run row27921Orientation.signs 56 0x32b1213032b121303210b2a632b1a281213082b332b1213032105287b2a682a632b1a281213082a682b332b163103210b2a6a28121b082b332b1ba81b26161b021b0321054b861a860b4a1848193b261b45161b021b054b861a8a184608485b391b381b380b3b25353b1b481b451b031) = box27921_6_gram3_run32 :=
  run_from_eq row27921Orientation.signs 32 24 0x32b1213032b121303210b2a632b1a281213082b332b1213032105287b2a682a632b1a281213082a682b332b163103210b2a6a28121b082b332b1ba81b26161b021b0321054b861a860b4a1848193b261b45161b021b054b861a8a184608485b391b381b380b3b25353b1b481b451b031 box27921_6_gram3_run0_eq (box27921_6_gram3_run32_eq)

private def box27921_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_6_gram3_run32 0 0 1 11 (86052926162827) false).map Grid.toRows)
private def box27921_6_gram3_left : Option (Grid 12) := box27921_6_gram3_leftRows.map Grid.ofRows
private theorem box27921_6_gram3_left_eq : splitChild? row27921Orientation.signs box27921_6_gram3_run32 0 0 1 11 (86052926162827) false = box27921_6_gram3_left := by decide +kernel

private def box27921_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_6_gram3_run32 0 0 1 11 (86052926162827) true).map Grid.toRows)
private def box27921_6_gram3_right : Option (Grid 12) := box27921_6_gram3_rightRows.map Grid.ofRows
private theorem box27921_6_gram3_right_eq : splitChild? row27921Orientation.signs box27921_6_gram3_run32 0 0 1 11 (86052926162827) true = box27921_6_gram3_right := by decide +kernel

private def box27921_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram3_left.bind (run row27921Orientation.signs 4 0xb162b23161b03210))).map Grid.toRows)
private def box27921_6_gram4_run0 : Option (Grid 12) := box27921_6_gram4_run0Rows.map Grid.ofRows
private theorem box27921_6_gram4_run0_eq : (box27921_6_gram3_left.bind (run row27921Orientation.signs 4 0xb162b23161b03210)) = box27921_6_gram4_run0 := by decide +kernel

private theorem box27921_6_gram4_run : box27921_6_gram3_left.bind (run row27921Orientation.signs 4 0xb162b23161b03210) = box27921_6_gram4_run0 :=
  box27921_6_gram4_run0_eq

def box27921_6_gram4 : Tree 12 := .close 4 0xb162b23161b03210
private theorem box27921_6_gram4_checked : box27921_6_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27921_6_gram4_run (by decide +kernel)

private def box27921_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram3_right.bind (run row27921Orientation.signs 13 0x321021b661b561b465b3b25353b132b1b481b451213063203210))).map Grid.toRows)
private def box27921_6_gram5_run0 : Option (Grid 12) := box27921_6_gram5_run0Rows.map Grid.ofRows
private theorem box27921_6_gram5_run0_eq : (box27921_6_gram3_right.bind (run row27921Orientation.signs 13 0x321021b661b561b465b3b25353b132b1b481b451213063203210)) = box27921_6_gram5_run0 := by decide +kernel

private theorem box27921_6_gram5_run : box27921_6_gram3_right.bind (run row27921Orientation.signs 13 0x321021b661b561b465b3b25353b132b1b481b451213063203210) = box27921_6_gram5_run0 :=
  box27921_6_gram5_run0_eq

def box27921_6_gram5 : Tree 12 := .close 13 0x321021b661b561b465b3b25353b132b1b481b451213063203210
private theorem box27921_6_gram5_checked : box27921_6_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27921_6_gram5_run (by decide +kernel)

def box27921_6_gram3 : Tree 12 := .split 56 0x32b1213032b121303210b2a632b1a281213082b332b1213032105287b2a682a632b1a281213082a682b332b163103210b2a6a28121b082b332b1ba81b26161b021b0321054b861a860b4a1848193b261b45161b021b054b861a8a184608485b391b381b380b3b25353b1b481b451b031 1 11 (86052926162827) box27921_6_gram4 box27921_6_gram5
private theorem box27921_6_gram3_checked : box27921_6_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27921_6_gram3_run box27921_6_gram3_left_eq box27921_6_gram3_right_eq box27921_6_gram4_checked box27921_6_gram5_checked

def box27921_6_gram1 : Tree 12 := .split 2 0x91b881b3 1 11 (70558735841741) box27921_6_gram2 box27921_6_gram3
private theorem box27921_6_gram1_checked : box27921_6_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_6_gram1_run box27921_6_gram1_left_eq box27921_6_gram1_right_eq box27921_6_gram2_checked box27921_6_gram3_checked

private def box27921_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram0_right.bind (run row27921Orientation.signs 32 0x43b871b581b471b4b1845091b781b45171b4b18495b3b4515341b184b04343b1b451b184b45143b8b184b451b184b451b184b451a3b8ba84b184b4513210b184b451547171b591b3b781b481))).map Grid.toRows)
private def box27921_6_gram6_run0 : Option (Grid 12) := box27921_6_gram6_run0Rows.map Grid.ofRows
private theorem box27921_6_gram6_run0_eq : (box27921_6_gram0_right.bind (run row27921Orientation.signs 32 0x43b871b581b471b4b1845091b781b45171b4b18495b3b4515341b184b04343b1b451b184b45143b8b184b451b184b451b184b451a3b8ba84b184b4513210b184b451547171b591b3b781b481)) = box27921_6_gram6_run0 := by decide +kernel

private def box27921_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram6_run0.bind (run row27921Orientation.signs 6 0x43b871b581b471b4b1845091))).map Grid.toRows)
private def box27921_6_gram6_run32 : Option (Grid 12) := box27921_6_gram6_run32Rows.map Grid.ofRows
private theorem box27921_6_gram6_run32_eq : (box27921_6_gram6_run0.bind (run row27921Orientation.signs 6 0x43b871b581b471b4b1845091)) = box27921_6_gram6_run32 := by decide +kernel

private theorem box27921_6_gram6_run : box27921_6_gram0_right.bind (run row27921Orientation.signs 38 0x43b871b581b471b4b1845091b781b45171b4b18495b3b4515341b184b04343b1b451b184b45143b8b184b451b184b451b184b451a3b8ba84b184b4513210b184b451547171b591b3b781b481) = box27921_6_gram6_run32 :=
  run_from_eq row27921Orientation.signs 32 6 0x43b871b581b471b4b1845091b781b45171b4b18495b3b4515341b184b04343b1b451b184b45143b8b184b451b184b451b184b451a3b8ba84b184b4513210b184b451547171b591b3b781b481 box27921_6_gram6_run0_eq (box27921_6_gram6_run32_eq)

private def box27921_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_6_gram6_run32 0 0 1 11 (122102261158571) false).map Grid.toRows)
private def box27921_6_gram6_left : Option (Grid 12) := box27921_6_gram6_leftRows.map Grid.ofRows
private theorem box27921_6_gram6_left_eq : splitChild? row27921Orientation.signs box27921_6_gram6_run32 0 0 1 11 (122102261158571) false = box27921_6_gram6_left := by decide +kernel

private def box27921_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_6_gram6_run32 0 0 1 11 (122102261158571) true).map Grid.toRows)
private def box27921_6_gram6_right : Option (Grid 12) := box27921_6_gram6_rightRows.map Grid.ofRows
private theorem box27921_6_gram6_right_eq : splitChild? row27921Orientation.signs box27921_6_gram6_run32 0 0 1 11 (122102261158571) true = box27921_6_gram6_right := by decide +kernel

private def box27921_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram6_left.bind (run row27921Orientation.signs 32 0x20b6b2a660b4b064b25360b2ba62b062b05250b1a2818271b251534121b03250a8b964a85287b2a682a686b460b4ba84b06485b3a253a543ba81b4815471a541534140313250a3b943b864a871b586b471b460b4ba84a18482b381b384b143b150b1ba81b781b4815471b451b0313250))).map Grid.toRows)
private def box27921_6_gram7_run0 : Option (Grid 12) := box27921_6_gram7_run0Rows.map Grid.ofRows
private theorem box27921_6_gram7_run0_eq : (box27921_6_gram6_left.bind (run row27921Orientation.signs 32 0x20b6b2a660b4b064b25360b2ba62b062b05250b1a2818271b251534121b03250a8b964a85287b2a682a686b460b4ba84b06485b3a253a543ba81b4815471a541534140313250a3b943b864a871b586b471b460b4ba84a18482b381b384b143b150b1ba81b781b4815471b451b0313250)) = box27921_6_gram7_run0 := by decide +kernel

private def box27921_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram7_run0.bind (run row27921Orientation.signs 24 0x20b6b2a660b4b064b25360b2ba62b062b05250b1a2818271b251534121b03250a8b964a85287b2a682a686b460b4ba84))).map Grid.toRows)
private def box27921_6_gram7_run32 : Option (Grid 12) := box27921_6_gram7_run32Rows.map Grid.ofRows
private theorem box27921_6_gram7_run32_eq : (box27921_6_gram7_run0.bind (run row27921Orientation.signs 24 0x20b6b2a660b4b064b25360b2ba62b062b05250b1a2818271b251534121b03250a8b964a85287b2a682a686b460b4ba84)) = box27921_6_gram7_run32 := by decide +kernel

private theorem box27921_6_gram7_run : box27921_6_gram6_left.bind (run row27921Orientation.signs 56 0x20b6b2a660b4b064b25360b2ba62b062b05250b1a2818271b251534121b03250a8b964a85287b2a682a686b460b4ba84b06485b3a253a543ba81b4815471a541534140313250a3b943b864a871b586b471b460b4ba84a18482b381b384b143b150b1ba81b781b4815471b451b0313250) = box27921_6_gram7_run32 :=
  run_from_eq row27921Orientation.signs 32 24 0x20b6b2a660b4b064b25360b2ba62b062b05250b1a2818271b251534121b03250a8b964a85287b2a682a686b460b4ba84b06485b3a253a543ba81b4815471a541534140313250a3b943b864a871b586b471b460b4ba84a18482b381b384b143b150b1ba81b781b4815471b451b0313250 box27921_6_gram7_run0_eq (box27921_6_gram7_run32_eq)

def box27921_6_gram7 : Tree 12 := .close 56 0x20b6b2a660b4b064b25360b2ba62b062b05250b1a2818271b251534121b03250a8b964a85287b2a682a686b460b4ba84b06485b3a253a543ba81b4815471a541534140313250a3b943b864a871b586b471b460b4ba84a18482b381b384b143b150b1ba81b781b4815471b451b0313250
private theorem box27921_6_gram7_checked : box27921_6_gram7.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27921_6_gram7_run (by decide +kernel)

private def box27921_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_6_gram6_right.bind (run row27921Orientation.signs 3 0xb48343b1b451))).map Grid.toRows)
private def box27921_6_gram8_run0 : Option (Grid 12) := box27921_6_gram8_run0Rows.map Grid.ofRows
private theorem box27921_6_gram8_run0_eq : (box27921_6_gram6_right.bind (run row27921Orientation.signs 3 0xb48343b1b451)) = box27921_6_gram8_run0 := by decide +kernel

private theorem box27921_6_gram8_run : box27921_6_gram6_right.bind (run row27921Orientation.signs 3 0xb48343b1b451) = box27921_6_gram8_run0 :=
  box27921_6_gram8_run0_eq

def box27921_6_gram8 : Tree 12 := .close 3 0xb48343b1b451
private theorem box27921_6_gram8_checked : box27921_6_gram8.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27921_6_gram8_run (by decide +kernel)

def box27921_6_gram6 : Tree 12 := .split 38 0x43b871b581b471b4b1845091b781b45171b4b18495b3b4515341b184b04343b1b451b184b45143b8b184b451b184b451b184b451a3b8ba84b184b4513210b184b451547171b591b3b781b481 1 11 (122102261158571) box27921_6_gram7 box27921_6_gram8
private theorem box27921_6_gram6_checked : box27921_6_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27921_6_gram6_run box27921_6_gram6_left_eq box27921_6_gram6_right_eq box27921_6_gram7_checked box27921_6_gram8_checked

def box27921_6_gram0 : Tree 12 := .split 9 0x64a86481502161a8a1848593b093b1526152 1 11 (101547116483913) box27921_6_gram1 box27921_6_gram6
private theorem box27921_6_gram0_checked : box27921_6_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_6_start = true :=
  Tree.checkToFrom_split_eq box27921_6_gram0_run box27921_6_gram0_left_eq box27921_6_gram0_right_eq box27921_6_gram1_checked box27921_6_gram6_checked

def box27921_6 : CoherenceTree 12 := .box box27921_6_gram0

theorem box27921_6_checked : box27921_6.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27921_6_gram0)
    box27921_6_start_eq box27921_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
