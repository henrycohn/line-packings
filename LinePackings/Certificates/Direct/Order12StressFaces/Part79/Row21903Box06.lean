module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21903 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21903_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21903Pattern row21903Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box21903_6_start : Option (Grid 12) := box21903_6_startRows.map Grid.ofRows
private theorem box21903_6_start_eq : (some (angleStart row21903Pattern row21903Cuts (208959985835573, 209329421742506))) = box21903_6_start := by decide +kernel

private def box21903_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_start.bind (run row21903Orientation.signs 32 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a0213032107385b175215340b1b7815371b051a051503121303210a1b57385b1752153b7815371213032107385b1752153b78175815371b751a32121303210a1b5b4a5738571852185b1758175a154b7817581b081857153718271805150212130321054bab4a5738571852185b175817554b1b78175818571547153718271735121303210))).map Grid.toRows)
private def box21903_6_gram0_run0 : Option (Grid 12) := box21903_6_gram0_run0Rows.map Grid.ofRows
private theorem box21903_6_gram0_run0_eq : (box21903_6_start.bind (run row21903Orientation.signs 32 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a0213032107385b175215340b1b7815371b051a051503121303210a1b57385b1752153b7815371213032107385b1752153b78175815371b751a32121303210a1b5b4a5738571852185b1758175a154b7817581b081857153718271805150212130321054bab4a5738571852185b175817554b1b78175818571547153718271735121303210)) = box21903_6_gram0_run0 := by decide +kernel

private def box21903_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram0_run0.bind (run row21903Orientation.signs 32 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a0213032107385b175215340b1b7815371b051a051503121303210a1b57385b1752153b7815371213032107385b1752153b78175815371b751a32121303210a1b5b4a57385))).map Grid.toRows)
private def box21903_6_gram0_run32 : Option (Grid 12) := box21903_6_gram0_run32Rows.map Grid.ofRows
private theorem box21903_6_gram0_run32_eq : (box21903_6_gram0_run0.bind (run row21903Orientation.signs 32 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a0213032107385b175215340b1b7815371b051a051503121303210a1b57385b1752153b7815371213032107385b1752153b78175815371b751a32121303210a1b5b4a57385)) = box21903_6_gram0_run32 := by decide +kernel

private def box21903_6_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram0_run32.bind (run row21903Orientation.signs 32 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a021303210))).map Grid.toRows)
private def box21903_6_gram0_run64 : Option (Grid 12) := box21903_6_gram0_run64Rows.map Grid.ofRows
private theorem box21903_6_gram0_run64_eq : (box21903_6_gram0_run32.bind (run row21903Orientation.signs 32 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a021303210)) = box21903_6_gram0_run64 := by decide +kernel

private theorem box21903_6_gram0_run : box21903_6_start.bind (run row21903Orientation.signs 96 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a0213032107385b175215340b1b7815371b051a051503121303210a1b57385b1752153b7815371213032107385b1752153b78175815371b751a32121303210a1b5b4a5738571852185b1758175a154b7817581b081857153718271805150212130321054bab4a5738571852185b175817554b1b78175818571547153718271735121303210) = box21903_6_gram0_run64 :=
  run_from_eq row21903Orientation.signs 32 64 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a0213032107385b175215340b1b7815371b051a051503121303210a1b57385b1752153b7815371213032107385b1752153b78175815371b751a32121303210a1b5b4a5738571852185b1758175a154b7817581b081857153718271805150212130321054bab4a5738571852185b175817554b1b78175818571547153718271735121303210 box21903_6_gram0_run0_eq (run_from_eq row21903Orientation.signs 32 32 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a0213032107385b175215340b1b7815371b051a051503121303210a1b57385b1752153b7815371213032107385b1752153b78175815371b751a32121303210a1b5b4a57385 box21903_6_gram0_run32_eq (box21903_6_gram0_run64_eq))

private def box21903_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_6_gram0_run64 0 0 2 4 (-81259924539278) false).map Grid.toRows)
private def box21903_6_gram0_left : Option (Grid 12) := box21903_6_gram0_leftRows.map Grid.ofRows
private theorem box21903_6_gram0_left_eq : splitChild? row21903Orientation.signs box21903_6_gram0_run64 0 0 2 4 (-81259924539278) false = box21903_6_gram0_left := by decide +kernel

private def box21903_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_6_gram0_run64 0 0 2 4 (-81259924539278) true).map Grid.toRows)
private def box21903_6_gram0_right : Option (Grid 12) := box21903_6_gram0_rightRows.map Grid.ofRows
private theorem box21903_6_gram0_right_eq : splitChild? row21903Orientation.signs box21903_6_gram0_run64 0 0 2 4 (-81259924539278) true = box21903_6_gram0_right := by decide +kernel

private def box21903_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram0_left.bind (run row21903Orientation.signs 21 0x63a992a6a67465a3a25363727642a7322130321063a94296b3a592a3a2532153a7b1a35194a021303210))).map Grid.toRows)
private def box21903_6_gram1_run0 : Option (Grid 12) := box21903_6_gram1_run0Rows.map Grid.ofRows
private theorem box21903_6_gram1_run0_eq : (box21903_6_gram0_left.bind (run row21903Orientation.signs 21 0x63a992a6a67465a3a25363727642a7322130321063a94296b3a592a3a2532153a7b1a35194a021303210)) = box21903_6_gram1_run0 := by decide +kernel

private theorem box21903_6_gram1_run : box21903_6_gram0_left.bind (run row21903Orientation.signs 21 0x63a992a6a67465a3a25363727642a7322130321063a94296b3a592a3a2532153a7b1a35194a021303210) = box21903_6_gram1_run0 :=
  box21903_6_gram1_run0_eq

private def box21903_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_6_gram1_run0 0 0 1 2 (88639467844687) false).map Grid.toRows)
private def box21903_6_gram1_left : Option (Grid 12) := box21903_6_gram1_leftRows.map Grid.ofRows
private theorem box21903_6_gram1_left_eq : splitChild? row21903Orientation.signs box21903_6_gram1_run0 0 0 1 2 (88639467844687) false = box21903_6_gram1_left := by decide +kernel

private def box21903_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_6_gram1_run0 0 0 1 2 (88639467844687) true).map Grid.toRows)
private def box21903_6_gram1_right : Option (Grid 12) := box21903_6_gram1_rightRows.map Grid.ofRows
private theorem box21903_6_gram1_right_eq : splitChild? row21903Orientation.signs box21903_6_gram1_run0 0 0 1 2 (88639467844687) true = box21903_6_gram1_right := by decide +kernel

private def box21903_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram1_left.bind (run row21903Orientation.signs 32 0x32b9b2a992a6b396a296a6b5b6a5b3a5b265a67465a392a3b693a753a25363a2a392a932a73275326532a321321063a992a6a2b5a67465a392a321536372a732b271b251a3213210))).map Grid.toRows)
private def box21903_6_gram2_run0 : Option (Grid 12) := box21903_6_gram2_run0Rows.map Grid.ofRows
private theorem box21903_6_gram2_run0_eq : (box21903_6_gram1_left.bind (run row21903Orientation.signs 32 0x32b9b2a992a6b396a296a6b5b6a5b3a5b265a67465a392a3b693a753a25363a2a392a932a73275326532a321321063a992a6a2b5a67465a392a321536372a732b271b251a3213210)) = box21903_6_gram2_run0 := by decide +kernel

private def box21903_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram2_run0.bind (run row21903Orientation.signs 4 0x32b9b2a992a6b396))).map Grid.toRows)
private def box21903_6_gram2_run32 : Option (Grid 12) := box21903_6_gram2_run32Rows.map Grid.ofRows
private theorem box21903_6_gram2_run32_eq : (box21903_6_gram2_run0.bind (run row21903Orientation.signs 4 0x32b9b2a992a6b396)) = box21903_6_gram2_run32 := by decide +kernel

private theorem box21903_6_gram2_run : box21903_6_gram1_left.bind (run row21903Orientation.signs 36 0x32b9b2a992a6b396a296a6b5b6a5b3a5b265a67465a392a3b693a753a25363a2a392a932a73275326532a321321063a992a6a2b5a67465a392a321536372a732b271b251a3213210) = box21903_6_gram2_run32 :=
  run_from_eq row21903Orientation.signs 32 4 0x32b9b2a992a6b396a296a6b5b6a5b3a5b265a67465a392a3b693a753a25363a2a392a932a73275326532a321321063a992a6a2b5a67465a392a321536372a732b271b251a3213210 box21903_6_gram2_run0_eq (box21903_6_gram2_run32_eq)

def box21903_6_gram2 : Tree 12 := .close 36 0x32b9b2a992a6b396a296a6b5b6a5b3a5b265a67465a392a3b693a753a25363a2a392a932a73275326532a321321063a992a6a2b5a67465a392a321536372a732b271b251a3213210
private theorem box21903_6_gram2_checked : box21903_6_gram2.checkToFrom row21903Orientation.signs (fun _ => false) box21903_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21903_6_gram2_run (by decide +kernel)

private def box21903_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram1_right.bind (run row21903Orientation.signs 24 0x32b8b396b296b6a5a67465a392a3b693a753a253a3926372b352a73275326532b27182713271b251a321732121303210))).map Grid.toRows)
private def box21903_6_gram3_run0 : Option (Grid 12) := box21903_6_gram3_run0Rows.map Grid.ofRows
private theorem box21903_6_gram3_run0_eq : (box21903_6_gram1_right.bind (run row21903Orientation.signs 24 0x32b8b396b296b6a5a67465a392a3b693a753a253a3926372b352a73275326532b27182713271b251a321732121303210)) = box21903_6_gram3_run0 := by decide +kernel

private theorem box21903_6_gram3_run : box21903_6_gram1_right.bind (run row21903Orientation.signs 24 0x32b8b396b296b6a5a67465a392a3b693a753a253a3926372b352a73275326532b27182713271b251a321732121303210) = box21903_6_gram3_run0 :=
  box21903_6_gram3_run0_eq

def box21903_6_gram3 : Tree 12 := .close 24 0x32b8b396b296b6a5a67465a392a3b693a753a253a3926372b352a73275326532b27182713271b251a321732121303210
private theorem box21903_6_gram3_checked : box21903_6_gram3.checkToFrom row21903Orientation.signs (fun _ => false) box21903_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21903_6_gram3_run (by decide +kernel)

def box21903_6_gram1 : Tree 12 := .split 21 0x63a992a6a67465a3a25363727642a7322130321063a94296b3a592a3a2532153a7b1a35194a021303210 1 2 (88639467844687) box21903_6_gram2 box21903_6_gram3
private theorem box21903_6_gram1_checked : box21903_6_gram1.checkToFrom row21903Orientation.signs (fun _ => false) box21903_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21903_6_gram1_run box21903_6_gram1_left_eq box21903_6_gram1_right_eq box21903_6_gram2_checked box21903_6_gram3_checked

private def box21903_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram0_right.bind (run row21903Orientation.signs 32 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130321063b932a992a6a2b5b4a5b3a5b17521b4a674b27492a32173a25363724372a342a73275325432435140319460b640b240321054ba4276b4a521a42173a25343727642a342543240b14351321054ba4276b4a521a4a25343727642543243512130321054ba427621a4a253437260727642a7b1a351b0515031b4a021303210))).map Grid.toRows)
private def box21903_6_gram4_run0 : Option (Grid 12) := box21903_6_gram4_run0Rows.map Grid.ofRows
private theorem box21903_6_gram4_run0_eq : (box21903_6_gram0_right.bind (run row21903Orientation.signs 32 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130321063b932a992a6a2b5b4a5b3a5b17521b4a674b27492a32173a25363724372a342a73275325432435140319460b640b240321054ba4276b4a521a42173a25343727642a342543240b14351321054ba4276b4a521a4a25343727642543243512130321054ba427621a4a253437260727642a7b1a351b0515031b4a021303210)) = box21903_6_gram4_run0 := by decide +kernel

private def box21903_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram4_run0.bind (run row21903Orientation.signs 32 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130321063b932a992a6a2b5b4a5b3a5b17521b4a674b27492a32173a25363724372a342a73275325432435140319460b640b240321054ba4276b4a521a42173a253))).map Grid.toRows)
private def box21903_6_gram4_run32 : Option (Grid 12) := box21903_6_gram4_run32Rows.map Grid.ofRows
private theorem box21903_6_gram4_run32_eq : (box21903_6_gram4_run0.bind (run row21903Orientation.signs 32 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130321063b932a992a6a2b5b4a5b3a5b17521b4a674b27492a32173a25363724372a342a73275325432435140319460b640b240321054ba4276b4a521a42173a253)) = box21903_6_gram4_run32 := by decide +kernel

private def box21903_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_6_gram4_run32.bind (run row21903Orientation.signs 13 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130))).map Grid.toRows)
private def box21903_6_gram4_run64 : Option (Grid 12) := box21903_6_gram4_run64Rows.map Grid.ofRows
private theorem box21903_6_gram4_run64_eq : (box21903_6_gram4_run32.bind (run row21903Orientation.signs 13 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130)) = box21903_6_gram4_run64 := by decide +kernel

private theorem box21903_6_gram4_run : box21903_6_gram0_right.bind (run row21903Orientation.signs 77 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130321063b932a992a6a2b5b4a5b3a5b17521b4a674b27492a32173a25363724372a342a73275325432435140319460b640b240321054ba4276b4a521a42173a25343727642a342543240b14351321054ba4276b4a521a4a25343727642543243512130321054ba427621a4a253437260727642a7b1a351b0515031b4a021303210) = box21903_6_gram4_run64 :=
  run_from_eq row21903Orientation.signs 32 45 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130321063b932a992a6a2b5b4a5b3a5b17521b4a674b27492a32173a25363724372a342a73275325432435140319460b640b240321054ba4276b4a521a42173a25343727642a342543240b14351321054ba4276b4a521a4a25343727642543243512130321054ba427621a4a253437260727642a7b1a351b0515031b4a021303210 box21903_6_gram4_run0_eq (run_from_eq row21903Orientation.signs 32 13 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130321063b932a992a6a2b5b4a5b3a5b17521b4a674b27492a32173a25363724372a342a73275325432435140319460b640b240321054ba4276b4a521a42173a253 box21903_6_gram4_run32_eq (box21903_6_gram4_run64_eq))

def box21903_6_gram4 : Tree 12 := .close 77 0xa253a24343a2a3924362a942a342943242b1b241b421b2402130321063b932a992a6a2b5b4a5b3a5b17521b4a674b27492a32173a25363724372a342a73275325432435140319460b640b240321054ba4276b4a521a42173a25343727642a342543240b14351321054ba4276b4a521a4a25343727642543243512130321054ba427621a4a253437260727642a7b1a351b0515031b4a021303210
private theorem box21903_6_gram4_checked : box21903_6_gram4.checkToFrom row21903Orientation.signs (fun _ => false) box21903_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box21903_6_gram4_run (by decide +kernel)

def box21903_6_gram0 : Tree 12 := .split 96 0x4287a1b57385b175825321537053a73284b140b1b7815371b051a05170315031b4a021303210a1b57385b175215340b1b7815371b051a0515031b4a0213032107385b175215340b1b7815371b051a051503121303210a1b57385b1752153b7815371213032107385b1752153b78175815371b751a32121303210a1b5b4a5738571852185b1758175a154b7817581b081857153718271805150212130321054bab4a5738571852185b175817554b1b78175818571547153718271735121303210 2 4 (-81259924539278) box21903_6_gram1 box21903_6_gram4
private theorem box21903_6_gram0_checked : box21903_6_gram0.checkToFrom row21903Orientation.signs (fun _ => false) box21903_6_start = true :=
  Tree.checkToFrom_split_eq box21903_6_gram0_run box21903_6_gram0_left_eq box21903_6_gram0_right_eq box21903_6_gram1_checked box21903_6_gram4_checked

def box21903_6 : CoherenceTree 12 := .box box21903_6_gram0

theorem box21903_6_checked : box21903_6.withAngles row21903Pattern row21903Orientation.signs row21903Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21903Pattern) (s := row21903Orientation.signs) (cuts := row21903Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21903_6_gram0)
    box21903_6_start_eq box21903_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
