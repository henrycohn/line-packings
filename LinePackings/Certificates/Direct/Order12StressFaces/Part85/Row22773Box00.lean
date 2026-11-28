module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box22773_0_start : Option (Grid 12) := box22773_0_startRows.map Grid.ofRows
private theorem box22773_0_start_eq : (some (angleStart row22773Pattern row22773Cuts (203787883138514, 204526754952379))) = box22773_0_start := by decide +kernel

private def box22773_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_start.bind (run row22773Orientation.signs 17 0x8430805150212130321021533210ba85b375a694b781857173516490439021303210))).map Grid.toRows)
private def box22773_0_gram0_run0 : Option (Grid 12) := box22773_0_gram0_run0Rows.map Grid.ofRows
private theorem box22773_0_gram0_run0_eq : (box22773_0_start.bind (run row22773Orientation.signs 17 0x8430805150212130321021533210ba85b375a694b781857173516490439021303210)) = box22773_0_gram0_run0 := by decide +kernel

private theorem box22773_0_gram0_run : box22773_0_start.bind (run row22773Orientation.signs 17 0x8430805150212130321021533210ba85b375a694b781857173516490439021303210) = box22773_0_gram0_run0 :=
  box22773_0_gram0_run0_eq

private def box22773_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_0_gram0_run0 0 0 4 8 (-109929365947558) false).map Grid.toRows)
private def box22773_0_gram0_left : Option (Grid 12) := box22773_0_gram0_leftRows.map Grid.ofRows
private theorem box22773_0_gram0_left_eq : splitChild? row22773Orientation.signs box22773_0_gram0_run0 0 0 4 8 (-109929365947558) false = box22773_0_gram0_left := by decide +kernel

private def box22773_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_0_gram0_run0 0 0 4 8 (-109929365947558) true).map Grid.toRows)
private def box22773_0_gram0_right : Option (Grid 12) := box22773_0_gram0_rightRows.map Grid.ofRows
private theorem box22773_0_gram0_right_eq : splitChild? row22773Orientation.signs box22773_0_gram0_run0 0 0 4 8 (-109929365947558) true = box22773_0_gram0_right := by decide +kernel

private def box22773_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_gram0_left.bind (run row22773Orientation.signs 32 0x42b742b642a6a6b5b26442b1b27165b0a690b210b4a8428771b4b064b05284b1b2718271a051502121303210b4a8b296b974976492a32153a13284b121303210b4a876b4215384b121303210b4a82153b48121303210))).map Grid.toRows)
private def box22773_0_gram1_run0 : Option (Grid 12) := box22773_0_gram1_run0Rows.map Grid.ofRows
private theorem box22773_0_gram1_run0_eq : (box22773_0_gram0_left.bind (run row22773Orientation.signs 32 0x42b742b642a6a6b5b26442b1b27165b0a690b210b4a8428771b4b064b05284b1b2718271a051502121303210b4a8b296b974976492a32153a13284b121303210b4a876b4215384b121303210b4a82153b48121303210)) = box22773_0_gram1_run0 := by decide +kernel

private def box22773_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_gram1_run0.bind (run row22773Orientation.signs 11 0x42b742b642a6a6b5b26442b1b27165b0a690b210b4a8))).map Grid.toRows)
private def box22773_0_gram1_run32 : Option (Grid 12) := box22773_0_gram1_run32Rows.map Grid.ofRows
private theorem box22773_0_gram1_run32_eq : (box22773_0_gram1_run0.bind (run row22773Orientation.signs 11 0x42b742b642a6a6b5b26442b1b27165b0a690b210b4a8)) = box22773_0_gram1_run32 := by decide +kernel

private theorem box22773_0_gram1_run : box22773_0_gram0_left.bind (run row22773Orientation.signs 43 0x42b742b642a6a6b5b26442b1b27165b0a690b210b4a8428771b4b064b05284b1b2718271a051502121303210b4a8b296b974976492a32153a13284b121303210b4a876b4215384b121303210b4a82153b48121303210) = box22773_0_gram1_run32 :=
  run_from_eq row22773Orientation.signs 32 11 0x42b742b642a6a6b5b26442b1b27165b0a690b210b4a8428771b4b064b05284b1b2718271a051502121303210b4a8b296b974976492a32153a13284b121303210b4a876b4215384b121303210b4a82153b48121303210 box22773_0_gram1_run0_eq (box22773_0_gram1_run32_eq)

def box22773_0_gram1 : Tree 12 := .close 43 0x42b742b642a6a6b5b26442b1b27165b0a690b210b4a8428771b4b064b05284b1b2718271a051502121303210b4a8b296b974976492a32153a13284b121303210b4a876b4215384b121303210b4a82153b48121303210
private theorem box22773_0_gram1_checked : box22773_0_gram1.checkToFrom row22773Orientation.signs (fun _ => false) box22773_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box22773_0_gram1_run (by decide +kernel)

private def box22773_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_gram0_right.bind (run row22773Orientation.signs 23 0x6152a69065a2a0515021a690213032102153a132a05121303210215343a2a13221303210215321303210b4872153))).map Grid.toRows)
private def box22773_0_gram2_run0 : Option (Grid 12) := box22773_0_gram2_run0Rows.map Grid.ofRows
private theorem box22773_0_gram2_run0_eq : (box22773_0_gram0_right.bind (run row22773Orientation.signs 23 0x6152a69065a2a0515021a690213032102153a132a05121303210215343a2a13221303210215321303210b4872153)) = box22773_0_gram2_run0 := by decide +kernel

private theorem box22773_0_gram2_run : box22773_0_gram0_right.bind (run row22773Orientation.signs 23 0x6152a69065a2a0515021a690213032102153a132a05121303210215343a2a13221303210215321303210b4872153) = box22773_0_gram2_run0 :=
  box22773_0_gram2_run0_eq

private def box22773_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_0_gram2_run0 0 0 3 4 (114750426387453) false).map Grid.toRows)
private def box22773_0_gram2_left : Option (Grid 12) := box22773_0_gram2_leftRows.map Grid.ofRows
private theorem box22773_0_gram2_left_eq : splitChild? row22773Orientation.signs box22773_0_gram2_run0 0 0 3 4 (114750426387453) false = box22773_0_gram2_left := by decide +kernel

private def box22773_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_0_gram2_run0 0 0 3 4 (114750426387453) true).map Grid.toRows)
private def box22773_0_gram2_right : Option (Grid 12) := box22773_0_gram2_rightRows.map Grid.ofRows
private theorem box22773_0_gram2_right_eq : splitChild? row22773Orientation.signs box22773_0_gram2_run0 0 0 3 4 (114750426387453) true = box22773_0_gram2_right := by decide +kernel

private def box22773_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_gram2_left.bind (run row22773Orientation.signs 32 0xa632a6b0321063a9a086a6b521b5b1a586b480b4ba74b264b08365b0b460b340a120b210b064a064b083a6b56584806486b1867461a276b142a0a120a06461a2a096a6b5a7846540b4a5b475847554a36193914354316340))).map Grid.toRows)
private def box22773_0_gram3_run0 : Option (Grid 12) := box22773_0_gram3_run0Rows.map Grid.ofRows
private theorem box22773_0_gram3_run0_eq : (box22773_0_gram2_left.bind (run row22773Orientation.signs 32 0xa632a6b0321063a9a086a6b521b5b1a586b480b4ba74b264b08365b0b460b340a120b210b064a064b083a6b56584806486b1867461a276b142a0a120a06461a2a096a6b5a7846540b4a5b475847554a36193914354316340)) = box22773_0_gram3_run0 := by decide +kernel

private def box22773_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_gram3_run0.bind (run row22773Orientation.signs 12 0xa632a6b0321063a9a086a6b521b5b1a586b480b4ba74b264))).map Grid.toRows)
private def box22773_0_gram3_run32 : Option (Grid 12) := box22773_0_gram3_run32Rows.map Grid.ofRows
private theorem box22773_0_gram3_run32_eq : (box22773_0_gram3_run0.bind (run row22773Orientation.signs 12 0xa632a6b0321063a9a086a6b521b5b1a586b480b4ba74b264)) = box22773_0_gram3_run32 := by decide +kernel

private theorem box22773_0_gram3_run : box22773_0_gram2_left.bind (run row22773Orientation.signs 44 0xa632a6b0321063a9a086a6b521b5b1a586b480b4ba74b264b08365b0b460b340a120b210b064a064b083a6b56584806486b1867461a276b142a0a120a06461a2a096a6b5a7846540b4a5b475847554a36193914354316340) = box22773_0_gram3_run32 :=
  run_from_eq row22773Orientation.signs 32 12 0xa632a6b0321063a9a086a6b521b5b1a586b480b4ba74b264b08365b0b460b340a120b210b064a064b083a6b56584806486b1867461a276b142a0a120a06461a2a096a6b5a7846540b4a5b475847554a36193914354316340 box22773_0_gram3_run0_eq (box22773_0_gram3_run32_eq)

def box22773_0_gram3 : Tree 12 := .close 44 0xa632a6b0321063a9a086a6b521b5b1a586b480b4ba74b264b08365b0b460b340a120b210b064a064b083a6b56584806486b1867461a276b142a0a120a06461a2a096a6b5a7846540b4a5b475847554a36193914354316340
private theorem box22773_0_gram3_checked : box22773_0_gram3.checkToFrom row22773Orientation.signs (fun _ => false) box22773_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box22773_0_gram3_run (by decide +kernel)

private def box22773_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_gram2_right.bind (run row22773Orientation.signs 32 0xb176b1a561b471a461a4ba74a764a164619361a2b462764276b1b271634142a063a942a6b296a6b5b1a571a4b974a764976465a2b4627642a04276b1b27142a0a6409240a120a064619363a261a2a04242a0a120a6b59264a06465a26490a6409140a096a6b565a240316490a64043a2a042423140316490a78442a3914343a242314031))).map Grid.toRows)
private def box22773_0_gram4_run0 : Option (Grid 12) := box22773_0_gram4_run0Rows.map Grid.ofRows
private theorem box22773_0_gram4_run0_eq : (box22773_0_gram2_right.bind (run row22773Orientation.signs 32 0xb176b1a561b471a461a4ba74a764a164619361a2b462764276b1b271634142a063a942a6b296a6b5b1a571a4b974a764976465a2b4627642a04276b1b27142a0a6409240a120a064619363a261a2a04242a0a120a6b59264a06465a26490a6409140a096a6b565a240316490a64043a2a042423140316490a78442a3914343a242314031)) = box22773_0_gram4_run0 := by decide +kernel

private def box22773_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_gram4_run0.bind (run row22773Orientation.signs 32 0xb176b1a561b471a461a4ba74a764a164619361a2b462764276b1b271634142a063a942a6b296a6b5b1a571a4b974a764976465a2b4627642a04276b1b27142a0a6409240))).map Grid.toRows)
private def box22773_0_gram4_run32 : Option (Grid 12) := box22773_0_gram4_run32Rows.map Grid.ofRows
private theorem box22773_0_gram4_run32_eq : (box22773_0_gram4_run0.bind (run row22773Orientation.signs 32 0xb176b1a561b471a461a4ba74a764a164619361a2b462764276b1b271634142a063a942a6b296a6b5b1a571a4b974a764976465a2b4627642a04276b1b27142a0a6409240)) = box22773_0_gram4_run32 := by decide +kernel

private def box22773_0_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_0_gram4_run32.bind (run row22773Orientation.signs 2 0xb176b1a5))).map Grid.toRows)
private def box22773_0_gram4_run64 : Option (Grid 12) := box22773_0_gram4_run64Rows.map Grid.ofRows
private theorem box22773_0_gram4_run64_eq : (box22773_0_gram4_run32.bind (run row22773Orientation.signs 2 0xb176b1a5)) = box22773_0_gram4_run64 := by decide +kernel

private theorem box22773_0_gram4_run : box22773_0_gram2_right.bind (run row22773Orientation.signs 66 0xb176b1a561b471a461a4ba74a764a164619361a2b462764276b1b271634142a063a942a6b296a6b5b1a571a4b974a764976465a2b4627642a04276b1b27142a0a6409240a120a064619363a261a2a04242a0a120a6b59264a06465a26490a6409140a096a6b565a240316490a64043a2a042423140316490a78442a3914343a242314031) = box22773_0_gram4_run64 :=
  run_from_eq row22773Orientation.signs 32 34 0xb176b1a561b471a461a4ba74a764a164619361a2b462764276b1b271634142a063a942a6b296a6b5b1a571a4b974a764976465a2b4627642a04276b1b27142a0a6409240a120a064619363a261a2a04242a0a120a6b59264a06465a26490a6409140a096a6b565a240316490a64043a2a042423140316490a78442a3914343a242314031 box22773_0_gram4_run0_eq (run_from_eq row22773Orientation.signs 32 2 0xb176b1a561b471a461a4ba74a764a164619361a2b462764276b1b271634142a063a942a6b296a6b5b1a571a4b974a764976465a2b4627642a04276b1b27142a0a6409240 box22773_0_gram4_run32_eq (box22773_0_gram4_run64_eq))

def box22773_0_gram4 : Tree 12 := .close 66 0xb176b1a561b471a461a4ba74a764a164619361a2b462764276b1b271634142a063a942a6b296a6b5b1a571a4b974a764976465a2b4627642a04276b1b27142a0a6409240a120a064619363a261a2a04242a0a120a6b59264a06465a26490a6409140a096a6b565a240316490a64043a2a042423140316490a78442a3914343a242314031
private theorem box22773_0_gram4_checked : box22773_0_gram4.checkToFrom row22773Orientation.signs (fun _ => false) box22773_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box22773_0_gram4_run (by decide +kernel)

def box22773_0_gram2 : Tree 12 := .split 23 0x6152a69065a2a0515021a690213032102153a132a05121303210215343a2a13221303210215321303210b4872153 3 4 (114750426387453) box22773_0_gram3 box22773_0_gram4
private theorem box22773_0_gram2_checked : box22773_0_gram2.checkToFrom row22773Orientation.signs (fun _ => false) box22773_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box22773_0_gram2_run box22773_0_gram2_left_eq box22773_0_gram2_right_eq box22773_0_gram3_checked box22773_0_gram4_checked

def box22773_0_gram0 : Tree 12 := .split 17 0x8430805150212130321021533210ba85b375a694b781857173516490439021303210 4 8 (-109929365947558) box22773_0_gram1 box22773_0_gram2
private theorem box22773_0_gram0_checked : box22773_0_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_0_start = true :=
  Tree.checkToFrom_split_eq box22773_0_gram0_run box22773_0_gram0_left_eq box22773_0_gram0_right_eq box22773_0_gram1_checked box22773_0_gram2_checked

def box22773_0 : CoherenceTree 12 := .box box22773_0_gram0

theorem box22773_0_checked : box22773_0.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box22773_0_gram0)
    box22773_0_start_eq box22773_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
