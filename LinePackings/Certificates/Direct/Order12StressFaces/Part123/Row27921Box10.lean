module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27921_10_start : Option (Grid 12) := box27921_10_startRows.map Grid.ofRows
private theorem box27921_10_start_eq : (some (angleStart row27921Pattern row27921Cuts (209329421742506, 209698857649439))) = box27921_10_start := by decide +kernel

private def box27921_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_start.bind (run row27921Orientation.signs 7 0x5481b19885b38593b093b1526152))).map Grid.toRows)
private def box27921_10_gram0_run0 : Option (Grid 12) := box27921_10_gram0_run0Rows.map Grid.ofRows
private theorem box27921_10_gram0_run0_eq : (box27921_10_start.bind (run row27921Orientation.signs 7 0x5481b19885b38593b093b1526152)) = box27921_10_gram0_run0 := by decide +kernel

private theorem box27921_10_gram0_run : box27921_10_start.bind (run row27921Orientation.signs 7 0x5481b19885b38593b093b1526152) = box27921_10_gram0_run0 :=
  box27921_10_gram0_run0_eq

private def box27921_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_10_gram0_run0 0 0 1 11 (103663212319742) false).map Grid.toRows)
private def box27921_10_gram0_left : Option (Grid 12) := box27921_10_gram0_leftRows.map Grid.ofRows
private theorem box27921_10_gram0_left_eq : splitChild? row27921Orientation.signs box27921_10_gram0_run0 0 0 1 11 (103663212319742) false = box27921_10_gram0_left := by decide +kernel

private def box27921_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_10_gram0_run0 0 0 1 11 (103663212319742) true).map Grid.toRows)
private def box27921_10_gram0_right : Option (Grid 12) := box27921_10_gram0_rightRows.map Grid.ofRows
private theorem box27921_10_gram0_right_eq : splitChild? row27921Orientation.signs box27921_10_gram0_run0 0 0 1 11 (103663212319742) true = box27921_10_gram0_right := by decide +kernel

private def box27921_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram0_left.bind (run row27921Orientation.signs 3 0x61a821b5a184))).map Grid.toRows)
private def box27921_10_gram1_run0 : Option (Grid 12) := box27921_10_gram1_run0Rows.map Grid.ofRows
private theorem box27921_10_gram1_run0_eq : (box27921_10_gram0_left.bind (run row27921Orientation.signs 3 0x61a821b5a184)) = box27921_10_gram1_run0 := by decide +kernel

private theorem box27921_10_gram1_run : box27921_10_gram0_left.bind (run row27921Orientation.signs 3 0x61a821b5a184) = box27921_10_gram1_run0 :=
  box27921_10_gram1_run0_eq

private def box27921_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_10_gram1_run0 0 0 1 11 (76521346270089) false).map Grid.toRows)
private def box27921_10_gram1_left : Option (Grid 12) := box27921_10_gram1_leftRows.map Grid.ofRows
private theorem box27921_10_gram1_left_eq : splitChild? row27921Orientation.signs box27921_10_gram1_run0 0 0 1 11 (76521346270089) false = box27921_10_gram1_left := by decide +kernel

private def box27921_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_10_gram1_run0 0 0 1 11 (76521346270089) true).map Grid.toRows)
private def box27921_10_gram1_right : Option (Grid 12) := box27921_10_gram1_rightRows.map Grid.ofRows
private theorem box27921_10_gram1_right_eq : splitChild? row27921Orientation.signs box27921_10_gram1_run0 0 0 1 11 (76521346270089) true = box27921_10_gram1_right := by decide +kernel

private def box27921_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram1_left.bind (run row27921Orientation.signs 17 0xa186a18481b361b2b162b26161b021b0b21061a8a18481b360b1b251b051b0315021))).map Grid.toRows)
private def box27921_10_gram2_run0 : Option (Grid 12) := box27921_10_gram2_run0Rows.map Grid.ofRows
private theorem box27921_10_gram2_run0_eq : (box27921_10_gram1_left.bind (run row27921Orientation.signs 17 0xa186a18481b361b2b162b26161b021b0b21061a8a18481b360b1b251b051b0315021)) = box27921_10_gram2_run0 := by decide +kernel

private theorem box27921_10_gram2_run : box27921_10_gram1_left.bind (run row27921Orientation.signs 17 0xa186a18481b361b2b162b26161b021b0b21061a8a18481b360b1b251b051b0315021) = box27921_10_gram2_run0 :=
  box27921_10_gram2_run0_eq

def box27921_10_gram2 : Tree 12 := .close 17 0xa186a18481b361b2b162b26161b021b0b21061a8a18481b360b1b251b051b0315021
private theorem box27921_10_gram2_checked : box27921_10_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_10_gram2_run (by decide +kernel)

private def box27921_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram1_right.bind (run row27921Orientation.signs 7 0x54b891b861a8a18481b3b481b451))).map Grid.toRows)
private def box27921_10_gram3_run0 : Option (Grid 12) := box27921_10_gram3_run0Rows.map Grid.ofRows
private theorem box27921_10_gram3_run0_eq : (box27921_10_gram1_right.bind (run row27921Orientation.signs 7 0x54b891b861a8a18481b3b481b451)) = box27921_10_gram3_run0 := by decide +kernel

private theorem box27921_10_gram3_run : box27921_10_gram1_right.bind (run row27921Orientation.signs 7 0x54b891b861a8a18481b3b481b451) = box27921_10_gram3_run0 :=
  box27921_10_gram3_run0_eq

private def box27921_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_10_gram3_run0 0 0 1 11 (90092279294915) false).map Grid.toRows)
private def box27921_10_gram3_left : Option (Grid 12) := box27921_10_gram3_leftRows.map Grid.ofRows
private theorem box27921_10_gram3_left_eq : splitChild? row27921Orientation.signs box27921_10_gram3_run0 0 0 1 11 (90092279294915) false = box27921_10_gram3_left := by decide +kernel

private def box27921_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_10_gram3_run0 0 0 1 11 (90092279294915) true).map Grid.toRows)
private def box27921_10_gram3_right : Option (Grid 12) := box27921_10_gram3_rightRows.map Grid.ofRows
private theorem box27921_10_gram3_right_eq : splitChild? row27921Orientation.signs box27921_10_gram3_run0 0 0 1 11 (90092279294915) true = box27921_10_gram3_right := by decide +kernel

private def box27921_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram3_left.bind (run row27921Orientation.signs 13 0x321021b632b1b26161b021b0b21061a8a18481b3b25353b1b031))).map Grid.toRows)
private def box27921_10_gram4_run0 : Option (Grid 12) := box27921_10_gram4_run0Rows.map Grid.ofRows
private theorem box27921_10_gram4_run0_eq : (box27921_10_gram3_left.bind (run row27921Orientation.signs 13 0x321021b632b1b26161b021b0b21061a8a18481b3b25353b1b031)) = box27921_10_gram4_run0 := by decide +kernel

private theorem box27921_10_gram4_run : box27921_10_gram3_left.bind (run row27921Orientation.signs 13 0x321021b632b1b26161b021b0b21061a8a18481b3b25353b1b031) = box27921_10_gram4_run0 :=
  box27921_10_gram4_run0_eq

def box27921_10_gram4 : Tree 12 := .close 13 0x321021b632b1b26161b021b0b21061a8a18481b3b25353b1b031
private theorem box27921_10_gram4_checked : box27921_10_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27921_10_gram4_run (by decide +kernel)

private def box27921_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram3_right.bind (run row27921Orientation.signs 32 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1a891b781a28121b0ba90a590a1903210a3b964a85287b2a682a686b471b4ba84a184a062a891a091a281827121b0ba9064a8b2a682a67195ba84a184a574a06254b140b1a891a791b481a281a0818271903121b097b8a0b6b7957195b785a784a184715495b385b391b381b380b3b25384b154b153b160b150b1ba81b451b031))).map Grid.toRows)
private def box27921_10_gram5_run0 : Option (Grid 12) := box27921_10_gram5_run0Rows.map Grid.ofRows
private theorem box27921_10_gram5_run0_eq : (box27921_10_gram3_right.bind (run row27921Orientation.signs 32 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1a891b781a28121b0ba90a590a1903210a3b964a85287b2a682a686b471b4ba84a184a062a891a091a281827121b0ba9064a8b2a682a67195ba84a184a574a06254b140b1a891a791b481a281a0818271903121b097b8a0b6b7957195b785a784a184715495b385b391b381b380b3b25384b154b153b160b150b1ba81b451b031)) = box27921_10_gram5_run0 := by decide +kernel

private def box27921_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram5_run0.bind (run row27921Orientation.signs 32 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1a891b781a28121b0ba90a590a1903210a3b964a85287b2a682a686b471b4ba84a184a062a891a091a281827121b0ba9064a8b2a682a67195ba84a184a574a062))).map Grid.toRows)
private def box27921_10_gram5_run32 : Option (Grid 12) := box27921_10_gram5_run32Rows.map Grid.ofRows
private theorem box27921_10_gram5_run32_eq : (box27921_10_gram5_run0.bind (run row27921Orientation.signs 32 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1a891b781a28121b0ba90a590a1903210a3b964a85287b2a682a686b471b4ba84a184a062a891a091a281827121b0ba9064a8b2a682a67195ba84a184a574a062)) = box27921_10_gram5_run32 := by decide +kernel

private def box27921_10_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram5_run32.bind (run row27921Orientation.signs 32 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1))).map Grid.toRows)
private def box27921_10_gram5_run64 : Option (Grid 12) := box27921_10_gram5_run64Rows.map Grid.ofRows
private theorem box27921_10_gram5_run64_eq : (box27921_10_gram5_run32.bind (run row27921Orientation.signs 32 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1)) = box27921_10_gram5_run64 := by decide +kernel

private def box27921_10_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram5_run64.bind (run row27921Orientation.signs 2 0x321032b9))).map Grid.toRows)
private def box27921_10_gram5_run96 : Option (Grid 12) := box27921_10_gram5_run96Rows.map Grid.ofRows
private theorem box27921_10_gram5_run96_eq : (box27921_10_gram5_run64.bind (run row27921Orientation.signs 2 0x321032b9)) = box27921_10_gram5_run96 := by decide +kernel

private theorem box27921_10_gram5_run : box27921_10_gram3_right.bind (run row27921Orientation.signs 98 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1a891b781a28121b0ba90a590a1903210a3b964a85287b2a682a686b471b4ba84a184a062a891a091a281827121b0ba9064a8b2a682a67195ba84a184a574a06254b140b1a891a791b481a281a0818271903121b097b8a0b6b7957195b785a784a184715495b385b391b381b380b3b25384b154b153b160b150b1ba81b451b031) = box27921_10_gram5_run96 :=
  run_from_eq row27921Orientation.signs 32 66 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1a891b781a28121b0ba90a590a1903210a3b964a85287b2a682a686b471b4ba84a184a062a891a091a281827121b0ba9064a8b2a682a67195ba84a184a574a06254b140b1a891a791b481a281a0818271903121b097b8a0b6b7957195b785a784a184715495b385b391b381b380b3b25384b154b153b160b150b1ba81b451b031 box27921_10_gram5_run0_eq (run_from_eq row27921Orientation.signs 32 34 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1a891b781a28121b0ba90a590a1903210a3b964a85287b2a682a686b471b4ba84a184a062a891a091a281827121b0ba9064a8b2a682a67195ba84a184a574a062 box27921_10_gram5_run32_eq (run_from_eq row27921Orientation.signs 32 2 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1 box27921_10_gram5_run64_eq (box27921_10_gram5_run96_eq)))

def box27921_10_gram5 : Tree 12 := .close 98 0x321032b921b6b2a692a561b4a57492b3b253a791a72161b021b0ba90a590a190321097b864a85287a2b6b2a682a692a586b471b460b4ba84a184b064b253a253a06232b1a891b781a28121b0ba90a590a1903210a3b964a85287b2a682a686b471b4ba84a184a062a891a091a281827121b0ba9064a8b2a682a67195ba84a184a574a06254b140b1a891a791b481a281a0818271903121b097b8a0b6b7957195b785a784a184715495b385b391b381b380b3b25384b154b153b160b150b1ba81b451b031
private theorem box27921_10_gram5_checked : box27921_10_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box27921_10_gram5_run (by decide +kernel)

def box27921_10_gram3 : Tree 12 := .split 7 0x54b891b861a8a18481b3b481b451 1 11 (90092279294915) box27921_10_gram4 box27921_10_gram5
private theorem box27921_10_gram3_checked : box27921_10_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27921_10_gram3_run box27921_10_gram3_left_eq box27921_10_gram3_right_eq box27921_10_gram4_checked box27921_10_gram5_checked

def box27921_10_gram1 : Tree 12 := .split 3 0x61a821b5a184 1 11 (76521346270089) box27921_10_gram2 box27921_10_gram3
private theorem box27921_10_gram1_checked : box27921_10_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_10_gram1_run box27921_10_gram1_left_eq box27921_10_gram1_right_eq box27921_10_gram2_checked box27921_10_gram3_checked

private def box27921_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_10_gram0_right.bind (run row27921Orientation.signs 22 0x5174547171b5b78181b471b4b781b45171b571b4b18484b1b781b45171b4b184b45154b8b184b781b481b451))).map Grid.toRows)
private def box27921_10_gram6_run0 : Option (Grid 12) := box27921_10_gram6_run0Rows.map Grid.ofRows
private theorem box27921_10_gram6_run0_eq : (box27921_10_gram0_right.bind (run row27921Orientation.signs 22 0x5174547171b5b78181b471b4b781b45171b571b4b18484b1b781b45171b4b184b45154b8b184b781b481b451)) = box27921_10_gram6_run0 := by decide +kernel

private theorem box27921_10_gram6_run : box27921_10_gram0_right.bind (run row27921Orientation.signs 22 0x5174547171b5b78181b471b4b781b45171b571b4b18484b1b781b45171b4b184b45154b8b184b781b481b451) = box27921_10_gram6_run0 :=
  box27921_10_gram6_run0_eq

def box27921_10_gram6 : Tree 12 := .close 22 0x5174547171b5b78181b471b4b781b45171b571b4b18484b1b781b45171b4b184b45154b8b184b781b481b451
private theorem box27921_10_gram6_checked : box27921_10_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box27921_10_gram6_run (by decide +kernel)

def box27921_10_gram0 : Tree 12 := .split 7 0x5481b19885b38593b093b1526152 1 11 (103663212319742) box27921_10_gram1 box27921_10_gram6
private theorem box27921_10_gram0_checked : box27921_10_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_10_start = true :=
  Tree.checkToFrom_split_eq box27921_10_gram0_run box27921_10_gram0_left_eq box27921_10_gram0_right_eq box27921_10_gram1_checked box27921_10_gram6_checked

def box27921_10 : CoherenceTree 12 := .box box27921_10_gram0

theorem box27921_10_checked : box27921_10.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27921_10_gram0)
    box27921_10_start_eq box27921_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
