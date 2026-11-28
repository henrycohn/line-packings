module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box11.Bounds

/-! # Gram checks for row 19921 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram0_left.bind (run row19921Orientation.signs 19 0x4231502121303210215361522130321021532130321021532130321021532130321061b52153))).map Grid.toRows)
private def box19921_11_gram1_run0 : Option (Grid 12) := box19921_11_gram1_run0Rows.map Grid.ofRows
private theorem box19921_11_gram1_run0_eq : (box19921_11_gram0_left.bind (run row19921Orientation.signs 19 0x4231502121303210215361522130321021532130321021532130321021532130321061b52153)) = box19921_11_gram1_run0 := by decide +kernel

private theorem box19921_11_gram1_run : box19921_11_gram0_left.bind (run row19921Orientation.signs 19 0x4231502121303210215361522130321021532130321021532130321021532130321061b52153) = box19921_11_gram1_run0 :=
  box19921_11_gram1_run0_eq

private def box19921_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram1_run0 0 0 1 11 (70264533747437) false).map Grid.toRows)
private def box19921_11_gram1_left : Option (Grid 12) := box19921_11_gram1_leftRows.map Grid.ofRows
private theorem box19921_11_gram1_left_eq : splitChild? row19921Orientation.signs box19921_11_gram1_run0 0 0 1 11 (70264533747437) false = box19921_11_gram1_left := by decide +kernel

private def box19921_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram1_run0 0 0 1 11 (70264533747437) true).map Grid.toRows)
private def box19921_11_gram1_right : Option (Grid 12) := box19921_11_gram1_rightRows.map Grid.ofRows
private theorem box19921_11_gram1_right_eq : splitChild? row19921Orientation.signs box19921_11_gram1_run0 0 0 1 11 (70264533747437) true = box19921_11_gram1_right := by decide +kernel

private def box19921_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram1_left.bind (run row19921Orientation.signs 29 0x32b1b23121303210b3a721b5b2656532213063203210a3b763a721b5b2656052653276b1b32150212130321063a761b521b5b26565b276b1b251))).map Grid.toRows)
private def box19921_11_gram2_run0 : Option (Grid 12) := box19921_11_gram2_run0Rows.map Grid.ofRows
private theorem box19921_11_gram2_run0_eq : (box19921_11_gram1_left.bind (run row19921Orientation.signs 29 0x32b1b23121303210b3a721b5b2656532213063203210a3b763a721b5b2656052653276b1b32150212130321063a761b521b5b26565b276b1b251)) = box19921_11_gram2_run0 := by decide +kernel

private theorem box19921_11_gram2_run : box19921_11_gram1_left.bind (run row19921Orientation.signs 29 0x32b1b23121303210b3a721b5b2656532213063203210a3b763a721b5b2656052653276b1b32150212130321063a761b521b5b26565b276b1b251) = box19921_11_gram2_run0 :=
  box19921_11_gram2_run0_eq

def box19921_11_gram2 : Tree 12 := .close 29 0x32b1b23121303210b3a721b5b2656532213063203210a3b763a721b5b2656052653276b1b32150212130321063a761b521b5b26565b276b1b251
private theorem box19921_11_gram2_checked : box19921_11_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram2_run (by decide +kernel)

private def box19921_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram1_right.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_11_gram3_run0 : Option (Grid 12) := box19921_11_gram3_run0Rows.map Grid.ofRows
private theorem box19921_11_gram3_run0_eq : (box19921_11_gram1_right.bind (run row19921Orientation.signs 1 0xb051)) = box19921_11_gram3_run0 := by decide +kernel

private theorem box19921_11_gram3_run : box19921_11_gram1_right.bind (run row19921Orientation.signs 1 0xb051) = box19921_11_gram3_run0 :=
  box19921_11_gram3_run0_eq

private def box19921_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram3_run0 0 0 3 11 (-86148966538073) false).map Grid.toRows)
private def box19921_11_gram3_left : Option (Grid 12) := box19921_11_gram3_leftRows.map Grid.ofRows
private theorem box19921_11_gram3_left_eq : splitChild? row19921Orientation.signs box19921_11_gram3_run0 0 0 3 11 (-86148966538073) false = box19921_11_gram3_left := by decide +kernel

private def box19921_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram3_run0 0 0 3 11 (-86148966538073) true).map Grid.toRows)
private def box19921_11_gram3_right : Option (Grid 12) := box19921_11_gram3_rightRows.map Grid.ofRows
private theorem box19921_11_gram3_right_eq : splitChild? row19921Orientation.signs box19921_11_gram3_run0 0 0 3 11 (-86148966538073) true = box19921_11_gram3_right := by decide +kernel

private def box19921_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram3_left.bind (run row19921Orientation.signs 14 0xb3a787b3a5b3a3b7b3a7b073b25363a8a3b7b3a7a3b7b3a772a3a3b7))).map Grid.toRows)
private def box19921_11_gram4_run0 : Option (Grid 12) := box19921_11_gram4_run0Rows.map Grid.ofRows
private theorem box19921_11_gram4_run0_eq : (box19921_11_gram3_left.bind (run row19921Orientation.signs 14 0xb3a787b3a5b3a3b7b3a7b073b25363a8a3b7b3a7a3b7b3a772a3a3b7)) = box19921_11_gram4_run0 := by decide +kernel

private theorem box19921_11_gram4_run : box19921_11_gram3_left.bind (run row19921Orientation.signs 14 0xb3a787b3a5b3a3b7b3a7b073b25363a8a3b7b3a7a3b7b3a772a3a3b7) = box19921_11_gram4_run0 :=
  box19921_11_gram4_run0_eq

private def box19921_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram4_run0 0 0 1 11 (92648815418606) false).map Grid.toRows)
private def box19921_11_gram4_left : Option (Grid 12) := box19921_11_gram4_leftRows.map Grid.ofRows
private theorem box19921_11_gram4_left_eq : splitChild? row19921Orientation.signs box19921_11_gram4_run0 0 0 1 11 (92648815418606) false = box19921_11_gram4_left := by decide +kernel

private def box19921_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram4_run0 0 0 1 11 (92648815418606) true).map Grid.toRows)
private def box19921_11_gram4_right : Option (Grid 12) := box19921_11_gram4_rightRows.map Grid.ofRows
private theorem box19921_11_gram4_right_eq : splitChild? row19921Orientation.signs box19921_11_gram4_run0 0 0 1 11 (92648815418606) true = box19921_11_gram4_right := by decide +kernel

private def box19921_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram4_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a264b14271b4212130321063a742a621b5a263b253a253725363b276b164b163b061b02130321063a721b561a472b3b073b253605276b160b1b251502164b02130321021b561a470a3b25361526052b4a1a051502164b021303210a1b7a1b521b565b2605250b1b451b251b051))).map Grid.toRows)
private def box19921_11_gram5_run0 : Option (Grid 12) := box19921_11_gram5_run0Rows.map Grid.ofRows
private theorem box19921_11_gram5_run0_eq : (box19921_11_gram4_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a264b14271b4212130321063a742a621b5a263b253a253725363b276b164b163b061b02130321063a721b561a472b3b073b253605276b160b1b251502164b02130321021b561a470a3b25361526052b4a1a051502164b021303210a1b7a1b521b565b2605250b1b451b251b051)) = box19921_11_gram5_run0 := by decide +kernel

private def box19921_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram5_run0.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a264b14271b4212130321063a742a621b5a263b253a253725363b276b164b163b061b02130321063a721b561a4))).map Grid.toRows)
private def box19921_11_gram5_run32 : Option (Grid 12) := box19921_11_gram5_run32Rows.map Grid.ofRows
private theorem box19921_11_gram5_run32_eq : (box19921_11_gram5_run0.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a264b14271b4212130321063a742a621b5a263b253a253725363b276b164b163b061b02130321063a721b561a4)) = box19921_11_gram5_run32 := by decide +kernel

private theorem box19921_11_gram5_run : box19921_11_gram4_left.bind (run row19921Orientation.signs 64 0xa342423143212130321042a621a4a263a25343a264b14271b4212130321063a742a621b5a263b253a253725363b276b164b163b061b02130321063a721b561a472b3b073b253605276b160b1b251502164b02130321021b561a470a3b25361526052b4a1a051502164b021303210a1b7a1b521b565b2605250b1b451b251b051) = box19921_11_gram5_run32 :=
  run_from_eq row19921Orientation.signs 32 32 0xa342423143212130321042a621a4a263a25343a264b14271b4212130321063a742a621b5a263b253a253725363b276b164b163b061b02130321063a721b561a472b3b073b253605276b160b1b251502164b02130321021b561a470a3b25361526052b4a1a051502164b021303210a1b7a1b521b565b2605250b1b451b251b051 box19921_11_gram5_run0_eq (box19921_11_gram5_run32_eq)

def box19921_11_gram5 : Tree 12 := .close 64 0xa342423143212130321042a621a4a263a25343a264b14271b4212130321063a742a621b5a263b253a253725363b276b164b163b061b02130321063a721b561a472b3b073b253605276b160b1b251502164b02130321021b561a470a3b25361526052b4a1a051502164b021303210a1b7a1b521b565b2605250b1b451b251b051
private theorem box19921_11_gram5_checked : box19921_11_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram5_run (by decide +kernel)

private theorem box19921_11_gram6_run : box19921_11_gram4_right.bind (run row19921Orientation.signs 0 0x0) = box19921_11_gram4_right :=
  run_from_zero row19921Orientation.signs 0 box19921_11_gram4_right

private def box19921_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram4_right 0 0 1 11 (103840956254191) false).map Grid.toRows)
private def box19921_11_gram6_left : Option (Grid 12) := box19921_11_gram6_leftRows.map Grid.ofRows
private theorem box19921_11_gram6_left_eq : splitChild? row19921Orientation.signs box19921_11_gram4_right 0 0 1 11 (103840956254191) false = box19921_11_gram6_left := by decide +kernel

private def box19921_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram4_right 0 0 1 11 (103840956254191) true).map Grid.toRows)
private def box19921_11_gram6_right : Option (Grid 12) := box19921_11_gram6_rightRows.map Grid.ofRows
private theorem box19921_11_gram6_right_eq : splitChild? row19921Orientation.signs box19921_11_gram4_right 0 0 1 11 (103840956254191) true = box19921_11_gram6_right := by decide +kernel

private def box19921_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram6_left.bind (run row19921Orientation.signs 14 0x61a4b073615264b02130321070b8a1b7a1b521b5605250b1b451b051))).map Grid.toRows)
private def box19921_11_gram7_run0 : Option (Grid 12) := box19921_11_gram7_run0Rows.map Grid.ofRows
private theorem box19921_11_gram7_run0_eq : (box19921_11_gram6_left.bind (run row19921Orientation.signs 14 0x61a4b073615264b02130321070b8a1b7a1b521b5605250b1b451b051)) = box19921_11_gram7_run0 := by decide +kernel

private theorem box19921_11_gram7_run : box19921_11_gram6_left.bind (run row19921Orientation.signs 14 0x61a4b073615264b02130321070b8a1b7a1b521b5605250b1b451b051) = box19921_11_gram7_run0 :=
  box19921_11_gram7_run0_eq

private def box19921_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram7_run0 0 0 3 11 (-95515725522344) false).map Grid.toRows)
private def box19921_11_gram7_left : Option (Grid 12) := box19921_11_gram7_leftRows.map Grid.ofRows
private theorem box19921_11_gram7_left_eq : splitChild? row19921Orientation.signs box19921_11_gram7_run0 0 0 3 11 (-95515725522344) false = box19921_11_gram7_left := by decide +kernel

private def box19921_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram7_run0 0 0 3 11 (-95515725522344) true).map Grid.toRows)
private def box19921_11_gram7_right : Option (Grid 12) := box19921_11_gram7_rightRows.map Grid.ofRows
private theorem box19921_11_gram7_right_eq : splitChild? row19921Orientation.signs box19921_11_gram7_run0 0 0 3 11 (-95515725522344) true = box19921_11_gram7_right := by decide +kernel

private def box19921_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram7_left.bind (run row19921Orientation.signs 32 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3b073a263b253a253725364b160b1b451b25163b061b0213063203210b3a7a1b521b561a4a5b3b073b253605264b160b150b15471b45161b021303210a3b7b3a7a1b521b561a4a5b375b3b073b253605264b150b1547161b021303210a3b7b3a7a1b521b561a4a5b375b370b3b07364b0a3b7b3a7605260b150b1a3b7b073b253))).map Grid.toRows)
private def box19921_11_gram8_run0 : Option (Grid 12) := box19921_11_gram8_run0Rows.map Grid.ofRows
private theorem box19921_11_gram8_run0_eq : (box19921_11_gram7_left.bind (run row19921Orientation.signs 32 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3b073a263b253a253725364b160b1b451b25163b061b0213063203210b3a7a1b521b561a4a5b3b073b253605264b160b150b15471b45161b021303210a3b7b3a7a1b521b561a4a5b375b3b073b253605264b150b1547161b021303210a3b7b3a7a1b521b561a4a5b375b370b3b07364b0a3b7b3a7605260b150b1a3b7b073b253)) = box19921_11_gram8_run0 := by decide +kernel

private def box19921_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram8_run0.bind (run row19921Orientation.signs 32 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3b073a263b253a253725364b160b1b451b25163b061b0213063203210b3a7a1b521b561a4a5b3b073b253605264b160b150b15471b45161b021303210a3b7b3a7))).map Grid.toRows)
private def box19921_11_gram8_run32 : Option (Grid 12) := box19921_11_gram8_run32Rows.map Grid.ofRows
private theorem box19921_11_gram8_run32_eq : (box19921_11_gram8_run0.bind (run row19921Orientation.signs 32 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3b073a263b253a253725364b160b1b451b25163b061b0213063203210b3a7a1b521b561a4a5b3b073b253605264b160b150b15471b45161b021303210a3b7b3a7)) = box19921_11_gram8_run32 := by decide +kernel

private def box19921_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram8_run32.bind (run row19921Orientation.signs 32 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3))).map Grid.toRows)
private def box19921_11_gram8_run64 : Option (Grid 12) := box19921_11_gram8_run64Rows.map Grid.ofRows
private theorem box19921_11_gram8_run64_eq : (box19921_11_gram8_run32.bind (run row19921Orientation.signs 32 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3)) = box19921_11_gram8_run64 := by decide +kernel

private def box19921_11_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram8_run64.bind (run row19921Orientation.signs 18 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4))).map Grid.toRows)
private def box19921_11_gram8_run96 : Option (Grid 12) := box19921_11_gram8_run96Rows.map Grid.ofRows
private theorem box19921_11_gram8_run96_eq : (box19921_11_gram8_run64.bind (run row19921Orientation.signs 18 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4)) = box19921_11_gram8_run96 := by decide +kernel

private theorem box19921_11_gram8_run : box19921_11_gram7_left.bind (run row19921Orientation.signs 114 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3b073a263b253a253725364b160b1b451b25163b061b0213063203210b3a7a1b521b561a4a5b3b073b253605264b160b150b15471b45161b021303210a3b7b3a7a1b521b561a4a5b375b3b073b253605264b150b1547161b021303210a3b7b3a7a1b521b561a4a5b375b370b3b07364b0a3b7b3a7605260b150b1a3b7b073b253) = box19921_11_gram8_run96 :=
  run_from_eq row19921Orientation.signs 32 82 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3b073a263b253a253725364b160b1b451b25163b061b0213063203210b3a7a1b521b561a4a5b3b073b253605264b160b150b15471b45161b021303210a3b7b3a7a1b521b561a4a5b375b3b073b253605264b150b1547161b021303210a3b7b3a7a1b521b561a4a5b375b370b3b07364b0a3b7b3a7605260b150b1a3b7b073b253 box19921_11_gram8_run0_eq (run_from_eq row19921Orientation.signs 32 50 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3b073a263b253a253725364b160b1b451b25163b061b0213063203210b3a7a1b521b561a4a5b3b073b253605264b160b150b15471b45161b021303210a3b7b3a7 box19921_11_gram8_run32_eq (run_from_eq row19921Orientation.signs 32 18 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3 box19921_11_gram8_run64_eq (box19921_11_gram8_run96_eq)))

def box19921_11_gram8 : Tree 12 := .close 114 0xa4323241423143212130321042a621a4a263a25343a2423121306320321042a6a1b521a4a5b3a263a25343a260b14231213063203210b3a743a742a621b561a4a263b253a25343a264b160b14271b421213063203210a3b742a6a1b521b561a4a5b372b3b073a263b253a253725364b160b1b451b25163b061b0213063203210b3a7a1b521b561a4a5b3b073b253605264b160b150b15471b45161b021303210a3b7b3a7a1b521b561a4a5b375b3b073b253605264b150b1547161b021303210a3b7b3a7a1b521b561a4a5b375b370b3b07364b0a3b7b3a7605260b150b1a3b7b073b253
private theorem box19921_11_gram8_checked : box19921_11_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram8_run (by decide +kernel)

private def box19921_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram7_right.bind (run row19921Orientation.signs 32 0x43212130321043ba42a621a4a263b42121306320321042a6a2b3b253a25360b14271b26161a472b361b264b1b4a1b25163b061b021303210a3b7a1b521b5a5b3b073b25360b1))).map Grid.toRows)
private def box19921_11_gram9_run0 : Option (Grid 12) := box19921_11_gram9_run0Rows.map Grid.ofRows
private theorem box19921_11_gram9_run0_eq : (box19921_11_gram7_right.bind (run row19921Orientation.signs 32 0x43212130321043ba42a621a4a263b42121306320321042a6a2b3b253a25360b14271b26161a472b361b264b1b4a1b25163b061b021303210a3b7a1b521b5a5b3b073b25360b1)) = box19921_11_gram9_run0 := by decide +kernel

private def box19921_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram9_run0.bind (run row19921Orientation.signs 3 0x432121303210))).map Grid.toRows)
private def box19921_11_gram9_run32 : Option (Grid 12) := box19921_11_gram9_run32Rows.map Grid.ofRows
private theorem box19921_11_gram9_run32_eq : (box19921_11_gram9_run0.bind (run row19921Orientation.signs 3 0x432121303210)) = box19921_11_gram9_run32 := by decide +kernel

private theorem box19921_11_gram9_run : box19921_11_gram7_right.bind (run row19921Orientation.signs 35 0x43212130321043ba42a621a4a263b42121306320321042a6a2b3b253a25360b14271b26161a472b361b264b1b4a1b25163b061b021303210a3b7a1b521b5a5b3b073b25360b1) = box19921_11_gram9_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0x43212130321043ba42a621a4a263b42121306320321042a6a2b3b253a25360b14271b26161a472b361b264b1b4a1b25163b061b021303210a3b7a1b521b5a5b3b073b25360b1 box19921_11_gram9_run0_eq (box19921_11_gram9_run32_eq)

def box19921_11_gram9 : Tree 12 := .close 35 0x43212130321043ba42a621a4a263b42121306320321042a6a2b3b253a25360b14271b26161a472b361b264b1b4a1b25163b061b021303210a3b7a1b521b5a5b3b073b25360b1
private theorem box19921_11_gram9_checked : box19921_11_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram9_run (by decide +kernel)

def box19921_11_gram7 : Tree 12 := .split 14 0x61a4b073615264b02130321070b8a1b7a1b521b5605250b1b451b051 3 11 (-95515725522344) box19921_11_gram8 box19921_11_gram9
private theorem box19921_11_gram7_checked : box19921_11_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram7_run box19921_11_gram7_left_eq box19921_11_gram7_right_eq box19921_11_gram8_checked box19921_11_gram9_checked

private def box19921_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram6_right.bind (run row19921Orientation.signs 6 0x807370b8a1b7605250b1b051))).map Grid.toRows)
private def box19921_11_gram10_run0 : Option (Grid 12) := box19921_11_gram10_run0Rows.map Grid.ofRows
private theorem box19921_11_gram10_run0_eq : (box19921_11_gram6_right.bind (run row19921Orientation.signs 6 0x807370b8a1b7605250b1b051)) = box19921_11_gram10_run0 := by decide +kernel

private theorem box19921_11_gram10_run : box19921_11_gram6_right.bind (run row19921Orientation.signs 6 0x807370b8a1b7605250b1b051) = box19921_11_gram10_run0 :=
  box19921_11_gram10_run0_eq

private def box19921_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram10_run0 0 0 3 11 (-95515725522344) false).map Grid.toRows)
private def box19921_11_gram10_left : Option (Grid 12) := box19921_11_gram10_leftRows.map Grid.ofRows
private theorem box19921_11_gram10_left_eq : splitChild? row19921Orientation.signs box19921_11_gram10_run0 0 0 3 11 (-95515725522344) false = box19921_11_gram10_left := by decide +kernel

private def box19921_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram10_run0 0 0 3 11 (-95515725522344) true).map Grid.toRows)
private def box19921_11_gram10_right : Option (Grid 12) := box19921_11_gram10_rightRows.map Grid.ofRows
private theorem box19921_11_gram10_right_eq : splitChild? row19921Orientation.signs box19921_11_gram10_run0 0 0 3 11 (-95515725522344) true = box19921_11_gram10_right := by decide +kernel

private def box19921_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram10_left.bind (run row19921Orientation.signs 32 0x21b561a4b253608164b063b02130321021b561a4b253605250b1608164b02130321086b921b561a4a5b3a1b381b3b0738073b253b4a121303210a3b7b3a764b021303210a3b7b3a721b587b3a1b370b3b073b25353b1a3b7b3a7a3b7b3a7a3b7b3a7b9a8a3b7))).map Grid.toRows)
private def box19921_11_gram11_run0 : Option (Grid 12) := box19921_11_gram11_run0Rows.map Grid.ofRows
private theorem box19921_11_gram11_run0_eq : (box19921_11_gram10_left.bind (run row19921Orientation.signs 32 0x21b561a4b253608164b063b02130321021b561a4b253605250b1608164b02130321086b921b561a4a5b3a1b381b3b0738073b253b4a121303210a3b7b3a764b021303210a3b7b3a721b587b3a1b370b3b073b25353b1a3b7b3a7a3b7b3a7a3b7b3a7b9a8a3b7)) = box19921_11_gram11_run0 := by decide +kernel

private def box19921_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram11_run0.bind (run row19921Orientation.signs 19 0x21b561a4b253608164b063b02130321021b561a4b253605250b1608164b02130321086b921b5))).map Grid.toRows)
private def box19921_11_gram11_run32 : Option (Grid 12) := box19921_11_gram11_run32Rows.map Grid.ofRows
private theorem box19921_11_gram11_run32_eq : (box19921_11_gram11_run0.bind (run row19921Orientation.signs 19 0x21b561a4b253608164b063b02130321021b561a4b253605250b1608164b02130321086b921b5)) = box19921_11_gram11_run32 := by decide +kernel

private theorem box19921_11_gram11_run : box19921_11_gram10_left.bind (run row19921Orientation.signs 51 0x21b561a4b253608164b063b02130321021b561a4b253605250b1608164b02130321086b921b561a4a5b3a1b381b3b0738073b253b4a121303210a3b7b3a764b021303210a3b7b3a721b587b3a1b370b3b073b25353b1a3b7b3a7a3b7b3a7a3b7b3a7b9a8a3b7) = box19921_11_gram11_run32 :=
  run_from_eq row19921Orientation.signs 32 19 0x21b561a4b253608164b063b02130321021b561a4b253605250b1608164b02130321086b921b561a4a5b3a1b381b3b0738073b253b4a121303210a3b7b3a764b021303210a3b7b3a721b587b3a1b370b3b073b25353b1a3b7b3a7a3b7b3a7a3b7b3a7b9a8a3b7 box19921_11_gram11_run0_eq (box19921_11_gram11_run32_eq)

private def box19921_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram11_run32 0 0 1 11 (109437026671983) false).map Grid.toRows)
private def box19921_11_gram11_left : Option (Grid 12) := box19921_11_gram11_leftRows.map Grid.ofRows
private theorem box19921_11_gram11_left_eq : splitChild? row19921Orientation.signs box19921_11_gram11_run32 0 0 1 11 (109437026671983) false = box19921_11_gram11_left := by decide +kernel

private def box19921_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram11_run32 0 0 1 11 (109437026671983) true).map Grid.toRows)
private def box19921_11_gram11_right : Option (Grid 12) := box19921_11_gram11_rightRows.map Grid.ofRows
private theorem box19921_11_gram11_right_eq : splitChild? row19921Orientation.signs box19921_11_gram11_run32 0 0 1 11 (109437026671983) true = box19921_11_gram11_right := by decide +kernel

private def box19921_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram11_left.bind (run row19921Orientation.signs 32 0x4321216021306120321043ba42a661a421a4a263a2536052653265b164b160b1b0514231b42161b021306320321042a643a561a421a4a263b253a25350626052653265b164b154b163b142b160b1b4a1547161b02130321042a621b561a4a5b3a1b371b3a263b253a2536052653264b163b153b150b1b4a1b05161b021303210))).map Grid.toRows)
private def box19921_11_gram12_run0 : Option (Grid 12) := box19921_11_gram12_run0Rows.map Grid.ofRows
private theorem box19921_11_gram12_run0_eq : (box19921_11_gram11_left.bind (run row19921Orientation.signs 32 0x4321216021306120321043ba42a661a421a4a263a2536052653265b164b160b1b0514231b42161b021306320321042a643a561a421a4a263b253a25350626052653265b164b154b163b142b160b1b4a1547161b02130321042a621b561a4a5b3a1b371b3a263b253a2536052653264b163b153b150b1b4a1b05161b021303210)) = box19921_11_gram12_run0 := by decide +kernel

private def box19921_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram12_run0.bind (run row19921Orientation.signs 32 0x4321216021306120321043ba42a661a421a4a263a2536052653265b164b160b1b0514231b42161b021306320321042a643a561a421a4a263b253a25350626052))).map Grid.toRows)
private def box19921_11_gram12_run32 : Option (Grid 12) := box19921_11_gram12_run32Rows.map Grid.ofRows
private theorem box19921_11_gram12_run32_eq : (box19921_11_gram12_run0.bind (run row19921Orientation.signs 32 0x4321216021306120321043ba42a661a421a4a263a2536052653265b164b160b1b0514231b42161b021306320321042a643a561a421a4a263b253a25350626052)) = box19921_11_gram12_run32 := by decide +kernel

private theorem box19921_11_gram12_run : box19921_11_gram11_left.bind (run row19921Orientation.signs 64 0x4321216021306120321043ba42a661a421a4a263a2536052653265b164b160b1b0514231b42161b021306320321042a643a561a421a4a263b253a25350626052653265b164b154b163b142b160b1b4a1547161b02130321042a621b561a4a5b3a1b371b3a263b253a2536052653264b163b153b150b1b4a1b05161b021303210) = box19921_11_gram12_run32 :=
  run_from_eq row19921Orientation.signs 32 32 0x4321216021306120321043ba42a661a421a4a263a2536052653265b164b160b1b0514231b42161b021306320321042a643a561a421a4a263b253a25350626052653265b164b154b163b142b160b1b4a1547161b02130321042a621b561a4a5b3a1b371b3a263b253a2536052653264b163b153b150b1b4a1b05161b021303210 box19921_11_gram12_run0_eq (box19921_11_gram12_run32_eq)

def box19921_11_gram12 : Tree 12 := .close 64 0x4321216021306120321043ba42a661a421a4a263a2536052653265b164b160b1b0514231b42161b021306320321042a643a561a421a4a263b253a25350626052653265b164b154b163b142b160b1b4a1547161b02130321042a621b561a4a5b3a1b371b3a263b253a2536052653264b163b153b150b1b4a1b05161b021303210
private theorem box19921_11_gram12_checked : box19921_11_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram12_run (by decide +kernel)

private def box19921_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram11_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_11_gram13_run0 : Option (Grid 12) := box19921_11_gram13_run0Rows.map Grid.ofRows
private theorem box19921_11_gram13_run0_eq : (box19921_11_gram11_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_11_gram13_run0 := by decide +kernel

private theorem box19921_11_gram13_run : box19921_11_gram11_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_11_gram13_run0 :=
  box19921_11_gram13_run0_eq

def box19921_11_gram13 : Tree 12 := .close 1 0xb031
private theorem box19921_11_gram13_checked : box19921_11_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram13_run (by decide +kernel)

def box19921_11_gram11 : Tree 12 := .split 51 0x21b561a4b253608164b063b02130321021b561a4b253605250b1608164b02130321086b921b561a4a5b3a1b381b3b0738073b253b4a121303210a3b7b3a764b021303210a3b7b3a721b587b3a1b370b3b073b25353b1a3b7b3a7a3b7b3a7a3b7b3a7b9a8a3b7 1 11 (109437026671983) box19921_11_gram12 box19921_11_gram13
private theorem box19921_11_gram11_checked : box19921_11_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram11_run box19921_11_gram11_left_eq box19921_11_gram11_right_eq box19921_11_gram12_checked box19921_11_gram13_checked

private def box19921_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram10_right.bind (run row19921Orientation.signs 26 0x61b0615260b12130321021b561a4b25365b26152605250b164b063b0b4802130321063a8a8b7a3b7a1b521b587b3a5b3b073b253))).map Grid.toRows)
private def box19921_11_gram14_run0 : Option (Grid 12) := box19921_11_gram14_run0Rows.map Grid.ofRows
private theorem box19921_11_gram14_run0_eq : (box19921_11_gram10_right.bind (run row19921Orientation.signs 26 0x61b0615260b12130321021b561a4b25365b26152605250b164b063b0b4802130321063a8a8b7a3b7a1b521b587b3a5b3b073b253)) = box19921_11_gram14_run0 := by decide +kernel

private theorem box19921_11_gram14_run : box19921_11_gram10_right.bind (run row19921Orientation.signs 26 0x61b0615260b12130321021b561a4b25365b26152605250b164b063b0b4802130321063a8a8b7a3b7a1b521b587b3a5b3b073b253) = box19921_11_gram14_run0 :=
  box19921_11_gram14_run0_eq

private def box19921_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram14_run0 0 0 1 11 (109437026671983) false).map Grid.toRows)
private def box19921_11_gram14_left : Option (Grid 12) := box19921_11_gram14_leftRows.map Grid.ofRows
private theorem box19921_11_gram14_left_eq : splitChild? row19921Orientation.signs box19921_11_gram14_run0 0 0 1 11 (109437026671983) false = box19921_11_gram14_left := by decide +kernel

private def box19921_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram14_run0 0 0 1 11 (109437026671983) true).map Grid.toRows)
private def box19921_11_gram14_right : Option (Grid 12) := box19921_11_gram14_rightRows.map Grid.ofRows
private theorem box19921_11_gram14_right_eq : splitChild? row19921Orientation.signs box19921_11_gram14_run0 0 0 1 11 (109437026671983) true = box19921_11_gram14_right := by decide +kernel

private def box19921_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram14_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba21744271b42172402130321042a621b572b3a263b253a25321306320321021b564b160b1b451213061a464b13210a1b7a1b570b361b2))).map Grid.toRows)
private def box19921_11_gram15_run0 : Option (Grid 12) := box19921_11_gram15_run0Rows.map Grid.ofRows
private theorem box19921_11_gram15_run0_eq : (box19921_11_gram14_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba21744271b42172402130321042a621b572b3a263b253a25321306320321021b564b160b1b451213061a464b13210a1b7a1b570b361b2)) = box19921_11_gram15_run0 := by decide +kernel

private def box19921_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram15_run0.bind (run row19921Orientation.signs 4 0x7432724132414231))).map Grid.toRows)
private def box19921_11_gram15_run32 : Option (Grid 12) := box19921_11_gram15_run32Rows.map Grid.ofRows
private theorem box19921_11_gram15_run32_eq : (box19921_11_gram15_run0.bind (run row19921Orientation.signs 4 0x7432724132414231)) = box19921_11_gram15_run32 := by decide +kernel

private theorem box19921_11_gram15_run : box19921_11_gram14_left.bind (run row19921Orientation.signs 36 0x743272413241423143212130321074ba43ba21744271b42172402130321042a621b572b3a263b253a25321306320321021b564b160b1b451213061a464b13210a1b7a1b570b361b2) = box19921_11_gram15_run32 :=
  run_from_eq row19921Orientation.signs 32 4 0x743272413241423143212130321074ba43ba21744271b42172402130321042a621b572b3a263b253a25321306320321021b564b160b1b451213061a464b13210a1b7a1b570b361b2 box19921_11_gram15_run0_eq (box19921_11_gram15_run32_eq)

def box19921_11_gram15 : Tree 12 := .close 36 0x743272413241423143212130321074ba43ba21744271b42172402130321042a621b572b3a263b253a25321306320321021b564b160b1b451213061a464b13210a1b7a1b570b361b2
private theorem box19921_11_gram15_checked : box19921_11_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram15_run (by decide +kernel)

private def box19921_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram14_right.bind (run row19921Orientation.signs 11 0x61a464b1321021b561a4a5b3a1b370b3b25361b253b1))).map Grid.toRows)
private def box19921_11_gram16_run0 : Option (Grid 12) := box19921_11_gram16_run0Rows.map Grid.ofRows
private theorem box19921_11_gram16_run0_eq : (box19921_11_gram14_right.bind (run row19921Orientation.signs 11 0x61a464b1321021b561a4a5b3a1b370b3b25361b253b1)) = box19921_11_gram16_run0 := by decide +kernel

private theorem box19921_11_gram16_run : box19921_11_gram14_right.bind (run row19921Orientation.signs 11 0x61a464b1321021b561a4a5b3a1b370b3b25361b253b1) = box19921_11_gram16_run0 :=
  box19921_11_gram16_run0_eq

private def box19921_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram16_run0 0 0 3 11 (-90832346030209) false).map Grid.toRows)
private def box19921_11_gram16_left : Option (Grid 12) := box19921_11_gram16_leftRows.map Grid.ofRows
private theorem box19921_11_gram16_left_eq : splitChild? row19921Orientation.signs box19921_11_gram16_run0 0 0 3 11 (-90832346030209) false = box19921_11_gram16_left := by decide +kernel

private def box19921_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram16_run0 0 0 3 11 (-90832346030209) true).map Grid.toRows)
private def box19921_11_gram16_right : Option (Grid 12) := box19921_11_gram16_rightRows.map Grid.ofRows
private theorem box19921_11_gram16_right_eq : splitChild? row19921Orientation.signs box19921_11_gram16_run0 0 0 3 11 (-90832346030209) true = box19921_11_gram16_right := by decide +kernel

private def box19921_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram16_left.bind (run row19921Orientation.signs 21 0x42a3a263a24343a263b143b142b1b4a1b42121303210a3b721b642a661a4a1b3a263b253a25363b153b1))).map Grid.toRows)
private def box19921_11_gram17_run0 : Option (Grid 12) := box19921_11_gram17_run0Rows.map Grid.ofRows
private theorem box19921_11_gram17_run0_eq : (box19921_11_gram16_left.bind (run row19921Orientation.signs 21 0x42a3a263a24343a263b143b142b1b4a1b42121303210a3b721b642a661a4a1b3a263b253a25363b153b1)) = box19921_11_gram17_run0 := by decide +kernel

private theorem box19921_11_gram17_run : box19921_11_gram16_left.bind (run row19921Orientation.signs 21 0x42a3a263a24343a263b143b142b1b4a1b42121303210a3b721b642a661a4a1b3a263b253a25363b153b1) = box19921_11_gram17_run0 :=
  box19921_11_gram17_run0_eq

def box19921_11_gram17 : Tree 12 := .close 21 0x42a3a263a24343a263b143b142b1b4a1b42121303210a3b721b642a661a4a1b3a263b253a25363b153b1
private theorem box19921_11_gram17_checked : box19921_11_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram17_run (by decide +kernel)

private def box19921_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram16_right.bind (run row19921Orientation.signs 32 0xa34242713261a2417241423174214321a2602130632061206310321021b642a643a572b3b6a3a263b253a25361b2a0626352605265b160b1b2614231213054206320321042a621b543a561a4a5b3a1b3a0b3b253a25363b261b264b160b150b1b4a1547121303210a3b7a1b521b561a4a5b375b3a1b371b3b073b25353b1))).map Grid.toRows)
private def box19921_11_gram18_run0 : Option (Grid 12) := box19921_11_gram18_run0Rows.map Grid.ofRows
private theorem box19921_11_gram18_run0_eq : (box19921_11_gram16_right.bind (run row19921Orientation.signs 32 0xa34242713261a2417241423174214321a2602130632061206310321021b642a643a572b3b6a3a263b253a25361b2a0626352605265b160b1b2614231213054206320321042a621b543a561a4a5b3a1b3a0b3b253a25363b261b264b160b150b1b4a1547121303210a3b7a1b521b561a4a5b375b3a1b371b3b073b25353b1)) = box19921_11_gram18_run0 := by decide +kernel

private def box19921_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram18_run0.bind (run row19921Orientation.signs 31 0xa34242713261a2417241423174214321a2602130632061206310321021b642a643a572b3b6a3a263b253a25361b2a0626352605265b160b1b26142312130))).map Grid.toRows)
private def box19921_11_gram18_run32 : Option (Grid 12) := box19921_11_gram18_run32Rows.map Grid.ofRows
private theorem box19921_11_gram18_run32_eq : (box19921_11_gram18_run0.bind (run row19921Orientation.signs 31 0xa34242713261a2417241423174214321a2602130632061206310321021b642a643a572b3b6a3a263b253a25361b2a0626352605265b160b1b26142312130)) = box19921_11_gram18_run32 := by decide +kernel

private theorem box19921_11_gram18_run : box19921_11_gram16_right.bind (run row19921Orientation.signs 63 0xa34242713261a2417241423174214321a2602130632061206310321021b642a643a572b3b6a3a263b253a25361b2a0626352605265b160b1b2614231213054206320321042a621b543a561a4a5b3a1b3a0b3b253a25363b261b264b160b150b1b4a1547121303210a3b7a1b521b561a4a5b375b3a1b371b3b073b25353b1) = box19921_11_gram18_run32 :=
  run_from_eq row19921Orientation.signs 32 31 0xa34242713261a2417241423174214321a2602130632061206310321021b642a643a572b3b6a3a263b253a25361b2a0626352605265b160b1b2614231213054206320321042a621b543a561a4a5b3a1b3a0b3b253a25363b261b264b160b150b1b4a1547121303210a3b7a1b521b561a4a5b375b3a1b371b3b073b25353b1 box19921_11_gram18_run0_eq (box19921_11_gram18_run32_eq)

def box19921_11_gram18 : Tree 12 := .close 63 0xa34242713261a2417241423174214321a2602130632061206310321021b642a643a572b3b6a3a263b253a25361b2a0626352605265b160b1b2614231213054206320321042a621b543a561a4a5b3a1b3a0b3b253a25363b261b264b160b150b1b4a1547121303210a3b7a1b521b561a4a5b375b3a1b371b3b073b25353b1
private theorem box19921_11_gram18_checked : box19921_11_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram18_run (by decide +kernel)

def box19921_11_gram16 : Tree 12 := .split 11 0x61a464b1321021b561a4a5b3a1b370b3b25361b253b1 3 11 (-90832346030209) box19921_11_gram17 box19921_11_gram18
private theorem box19921_11_gram16_checked : box19921_11_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram16_run box19921_11_gram16_left_eq box19921_11_gram16_right_eq box19921_11_gram17_checked box19921_11_gram18_checked

def box19921_11_gram14 : Tree 12 := .split 26 0x61b0615260b12130321021b561a4b25365b26152605250b164b063b0b4802130321063a8a8b7a3b7a1b521b587b3a5b3b073b253 1 11 (109437026671983) box19921_11_gram15 box19921_11_gram16
private theorem box19921_11_gram14_checked : box19921_11_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram14_run box19921_11_gram14_left_eq box19921_11_gram14_right_eq box19921_11_gram15_checked box19921_11_gram16_checked

def box19921_11_gram10 : Tree 12 := .split 6 0x807370b8a1b7605250b1b051 3 11 (-95515725522344) box19921_11_gram11 box19921_11_gram14
private theorem box19921_11_gram10_checked : box19921_11_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram10_run box19921_11_gram10_left_eq box19921_11_gram10_right_eq box19921_11_gram11_checked box19921_11_gram14_checked

def box19921_11_gram6 : Tree 12 := .split 0 0x0 1 11 (103840956254191) box19921_11_gram7 box19921_11_gram10
private theorem box19921_11_gram6_checked : box19921_11_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram6_run box19921_11_gram6_left_eq box19921_11_gram6_right_eq box19921_11_gram7_checked box19921_11_gram10_checked

def box19921_11_gram4 : Tree 12 := .split 14 0xb3a787b3a5b3a3b7b3a7b073b25363a8a3b7b3a7a3b7b3a772a3a3b7 1 11 (92648815418606) box19921_11_gram5 box19921_11_gram6
private theorem box19921_11_gram4_checked : box19921_11_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram4_run box19921_11_gram4_left_eq box19921_11_gram4_right_eq box19921_11_gram5_checked box19921_11_gram6_checked

private def box19921_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram3_right.bind (run row19921Orientation.signs 18 0xb253615221303210a3b721b5b25365b22130321063b864a8b3a8a8b721b587b3b083b253))).map Grid.toRows)
private def box19921_11_gram19_run0 : Option (Grid 12) := box19921_11_gram19_run0Rows.map Grid.ofRows
private theorem box19921_11_gram19_run0_eq : (box19921_11_gram3_right.bind (run row19921Orientation.signs 18 0xb253615221303210a3b721b5b25365b22130321063b864a8b3a8a8b721b587b3b083b253)) = box19921_11_gram19_run0 := by decide +kernel

private theorem box19921_11_gram19_run : box19921_11_gram3_right.bind (run row19921Orientation.signs 18 0xb253615221303210a3b721b5b25365b22130321063b864a8b3a8a8b721b587b3b083b253) = box19921_11_gram19_run0 :=
  box19921_11_gram19_run0_eq

private def box19921_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram19_run0 0 0 1 11 (92648815418606) false).map Grid.toRows)
private def box19921_11_gram19_left : Option (Grid 12) := box19921_11_gram19_leftRows.map Grid.ofRows
private theorem box19921_11_gram19_left_eq : splitChild? row19921Orientation.signs box19921_11_gram19_run0 0 0 1 11 (92648815418606) false = box19921_11_gram19_left := by decide +kernel

private def box19921_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram19_run0 0 0 1 11 (92648815418606) true).map Grid.toRows)
private def box19921_11_gram19_right : Option (Grid 12) := box19921_11_gram19_rightRows.map Grid.ofRows
private theorem box19921_11_gram19_right_eq : splitChild? row19921Orientation.signs box19921_11_gram19_run0 0 0 1 11 (92648815418606) true = box19921_11_gram19_right := by decide +kernel

private def box19921_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram19_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_11_gram20_run0 : Option (Grid 12) := box19921_11_gram20_run0Rows.map Grid.ofRows
private theorem box19921_11_gram20_run0_eq : (box19921_11_gram19_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_11_gram20_run0 := by decide +kernel

private theorem box19921_11_gram20_run : box19921_11_gram19_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_11_gram20_run0 :=
  box19921_11_gram20_run0_eq

def box19921_11_gram20 : Tree 12 := .close 1 0xb031
private theorem box19921_11_gram20_checked : box19921_11_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram20_run (by decide +kernel)

private def box19921_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram19_right.bind (run row19921Orientation.signs 3 0xa1b7b0513210))).map Grid.toRows)
private def box19921_11_gram21_run0 : Option (Grid 12) := box19921_11_gram21_run0Rows.map Grid.ofRows
private theorem box19921_11_gram21_run0_eq : (box19921_11_gram19_right.bind (run row19921Orientation.signs 3 0xa1b7b0513210)) = box19921_11_gram21_run0 := by decide +kernel

private theorem box19921_11_gram21_run : box19921_11_gram19_right.bind (run row19921Orientation.signs 3 0xa1b7b0513210) = box19921_11_gram21_run0 :=
  box19921_11_gram21_run0_eq

private def box19921_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram21_run0 0 0 3 11 (-71895825458362) false).map Grid.toRows)
private def box19921_11_gram21_left : Option (Grid 12) := box19921_11_gram21_leftRows.map Grid.ofRows
private theorem box19921_11_gram21_left_eq : splitChild? row19921Orientation.signs box19921_11_gram21_run0 0 0 3 11 (-71895825458362) false = box19921_11_gram21_left := by decide +kernel

private def box19921_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram21_run0 0 0 3 11 (-71895825458362) true).map Grid.toRows)
private def box19921_11_gram21_right : Option (Grid 12) := box19921_11_gram21_rightRows.map Grid.ofRows
private theorem box19921_11_gram21_right_eq : splitChild? row19921Orientation.signs box19921_11_gram21_run0 0 0 3 11 (-71895825458362) true = box19921_11_gram21_right := by decide +kernel

private def box19921_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram21_left.bind (run row19921Orientation.signs 11 0x61a42130321070b8a3b7a1b521b587b3a5b3b073b253))).map Grid.toRows)
private def box19921_11_gram22_run0 : Option (Grid 12) := box19921_11_gram22_run0Rows.map Grid.ofRows
private theorem box19921_11_gram22_run0_eq : (box19921_11_gram21_left.bind (run row19921Orientation.signs 11 0x61a42130321070b8a3b7a1b521b587b3a5b3b073b253)) = box19921_11_gram22_run0 := by decide +kernel

private theorem box19921_11_gram22_run : box19921_11_gram21_left.bind (run row19921Orientation.signs 11 0x61a42130321070b8a3b7a1b521b587b3a5b3b073b253) = box19921_11_gram22_run0 :=
  box19921_11_gram22_run0_eq

private def box19921_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram22_run0 0 0 1 11 (103840956254191) false).map Grid.toRows)
private def box19921_11_gram22_left : Option (Grid 12) := box19921_11_gram22_leftRows.map Grid.ofRows
private theorem box19921_11_gram22_left_eq : splitChild? row19921Orientation.signs box19921_11_gram22_run0 0 0 1 11 (103840956254191) false = box19921_11_gram22_left := by decide +kernel

private def box19921_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram22_run0 0 0 1 11 (103840956254191) true).map Grid.toRows)
private def box19921_11_gram22_right : Option (Grid 12) := box19921_11_gram22_rightRows.map Grid.ofRows
private theorem box19921_11_gram22_right_eq : splitChild? row19921Orientation.signs box19921_11_gram22_run0 0 0 1 11 (103840956254191) true = box19921_11_gram22_right := by decide +kernel

private def box19921_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram22_left.bind (run row19921Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19921_11_gram23_run0 : Option (Grid 12) := box19921_11_gram23_run0Rows.map Grid.ofRows
private theorem box19921_11_gram23_run0_eq : (box19921_11_gram22_left.bind (run row19921Orientation.signs 2 0x30b1b031)) = box19921_11_gram23_run0 := by decide +kernel

private theorem box19921_11_gram23_run : box19921_11_gram22_left.bind (run row19921Orientation.signs 2 0x30b1b031) = box19921_11_gram23_run0 :=
  box19921_11_gram23_run0_eq

def box19921_11_gram23 : Tree 12 := .close 2 0x30b1b031
private theorem box19921_11_gram23_checked : box19921_11_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram23_run (by decide +kernel)

private def box19921_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram22_right.bind (run row19921Orientation.signs 11 0x6471b26161b276b1b26161a476a364b1a1b763b261b2))).map Grid.toRows)
private def box19921_11_gram24_run0 : Option (Grid 12) := box19921_11_gram24_run0Rows.map Grid.ofRows
private theorem box19921_11_gram24_run0_eq : (box19921_11_gram22_right.bind (run row19921Orientation.signs 11 0x6471b26161b276b1b26161a476a364b1a1b763b261b2)) = box19921_11_gram24_run0 := by decide +kernel

private theorem box19921_11_gram24_run : box19921_11_gram22_right.bind (run row19921Orientation.signs 11 0x6471b26161b276b1b26161a476a364b1a1b763b261b2) = box19921_11_gram24_run0 :=
  box19921_11_gram24_run0_eq

private def box19921_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram24_run0 0 0 3 11 (-79022395998218) false).map Grid.toRows)
private def box19921_11_gram24_left : Option (Grid 12) := box19921_11_gram24_leftRows.map Grid.ofRows
private theorem box19921_11_gram24_left_eq : splitChild? row19921Orientation.signs box19921_11_gram24_run0 0 0 3 11 (-79022395998218) false = box19921_11_gram24_left := by decide +kernel

private def box19921_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram24_run0 0 0 3 11 (-79022395998218) true).map Grid.toRows)
private def box19921_11_gram24_right : Option (Grid 12) := box19921_11_gram24_rightRows.map Grid.ofRows
private theorem box19921_11_gram24_right_eq : splitChild? row19921Orientation.signs box19921_11_gram24_run0 0 0 3 11 (-79022395998218) true = box19921_11_gram24_right := by decide +kernel

private def box19921_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram24_left.bind (run row19921Orientation.signs 32 0x406260426032324142314031432143ba42a6a26363b264b1b451b42121306320321042a621b5a2b3b253a25360b15471b26121303210a3b721b5a5b375b3b073b253))).map Grid.toRows)
private def box19921_11_gram25_run0 : Option (Grid 12) := box19921_11_gram25_run0Rows.map Grid.ofRows
private theorem box19921_11_gram25_run0_eq : (box19921_11_gram24_left.bind (run row19921Orientation.signs 32 0x406260426032324142314031432143ba42a6a26363b264b1b451b42121306320321042a621b5a2b3b253a25360b15471b26121303210a3b721b5a5b375b3b073b253)) = box19921_11_gram25_run0 := by decide +kernel

private def box19921_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram25_run0.bind (run row19921Orientation.signs 1 0x4062))).map Grid.toRows)
private def box19921_11_gram25_run32 : Option (Grid 12) := box19921_11_gram25_run32Rows.map Grid.ofRows
private theorem box19921_11_gram25_run32_eq : (box19921_11_gram25_run0.bind (run row19921Orientation.signs 1 0x4062)) = box19921_11_gram25_run32 := by decide +kernel

private theorem box19921_11_gram25_run : box19921_11_gram24_left.bind (run row19921Orientation.signs 33 0x406260426032324142314031432143ba42a6a26363b264b1b451b42121306320321042a621b5a2b3b253a25360b15471b26121303210a3b721b5a5b375b3b073b253) = box19921_11_gram25_run32 :=
  run_from_eq row19921Orientation.signs 32 1 0x406260426032324142314031432143ba42a6a26363b264b1b451b42121306320321042a621b5a2b3b253a25360b15471b26121303210a3b721b5a5b375b3b073b253 box19921_11_gram25_run0_eq (box19921_11_gram25_run32_eq)

def box19921_11_gram25 : Tree 12 := .close 33 0x406260426032324142314031432143ba42a6a26363b264b1b451b42121306320321042a621b5a2b3b253a25360b15471b26121303210a3b721b5a5b375b3b073b253
private theorem box19921_11_gram25_checked : box19921_11_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram25_run (by decide +kernel)

private def box19921_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram24_right.bind (run row19921Orientation.signs 16 0x7431432143b0b48071302130321042a6a2b321b380b370b3b073b25353b1b031))).map Grid.toRows)
private def box19921_11_gram26_run0 : Option (Grid 12) := box19921_11_gram26_run0Rows.map Grid.ofRows
private theorem box19921_11_gram26_run0_eq : (box19921_11_gram24_right.bind (run row19921Orientation.signs 16 0x7431432143b0b48071302130321042a6a2b321b380b370b3b073b25353b1b031)) = box19921_11_gram26_run0 := by decide +kernel

private theorem box19921_11_gram26_run : box19921_11_gram24_right.bind (run row19921Orientation.signs 16 0x7431432143b0b48071302130321042a6a2b321b380b370b3b073b25353b1b031) = box19921_11_gram26_run0 :=
  box19921_11_gram26_run0_eq

def box19921_11_gram26 : Tree 12 := .close 16 0x7431432143b0b48071302130321042a6a2b321b380b370b3b073b25353b1b031
private theorem box19921_11_gram26_checked : box19921_11_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram26_run (by decide +kernel)

def box19921_11_gram24 : Tree 12 := .split 11 0x6471b26161b276b1b26161a476a364b1a1b763b261b2 3 11 (-79022395998218) box19921_11_gram25 box19921_11_gram26
private theorem box19921_11_gram24_checked : box19921_11_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram24_run box19921_11_gram24_left_eq box19921_11_gram24_right_eq box19921_11_gram25_checked box19921_11_gram26_checked

def box19921_11_gram22 : Tree 12 := .split 11 0x61a42130321070b8a3b7a1b521b587b3a5b3b073b253 1 11 (103840956254191) box19921_11_gram23 box19921_11_gram24
private theorem box19921_11_gram22_checked : box19921_11_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram22_run box19921_11_gram22_left_eq box19921_11_gram22_right_eq box19921_11_gram23_checked box19921_11_gram24_checked

private def box19921_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram21_right.bind (run row19921Orientation.signs 3 0xb53232b1b231))).map Grid.toRows)
private def box19921_11_gram27_run0 : Option (Grid 12) := box19921_11_gram27_run0Rows.map Grid.ofRows
private theorem box19921_11_gram27_run0_eq : (box19921_11_gram21_right.bind (run row19921Orientation.signs 3 0xb53232b1b231)) = box19921_11_gram27_run0 := by decide +kernel

private theorem box19921_11_gram27_run : box19921_11_gram21_right.bind (run row19921Orientation.signs 3 0xb53232b1b231) = box19921_11_gram27_run0 :=
  box19921_11_gram27_run0_eq

def box19921_11_gram27 : Tree 12 := .close 3 0xb53232b1b231
private theorem box19921_11_gram27_checked : box19921_11_gram27.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram27_run (by decide +kernel)

def box19921_11_gram21 : Tree 12 := .split 3 0xa1b7b0513210 3 11 (-71895825458362) box19921_11_gram22 box19921_11_gram27
private theorem box19921_11_gram21_checked : box19921_11_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram21_run box19921_11_gram21_left_eq box19921_11_gram21_right_eq box19921_11_gram22_checked box19921_11_gram27_checked

def box19921_11_gram19 : Tree 12 := .split 18 0xb253615221303210a3b721b5b25365b22130321063b864a8b3a8a8b721b587b3b083b253 1 11 (92648815418606) box19921_11_gram20 box19921_11_gram21
private theorem box19921_11_gram19_checked : box19921_11_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram19_run box19921_11_gram19_left_eq box19921_11_gram19_right_eq box19921_11_gram20_checked box19921_11_gram21_checked

def box19921_11_gram3 : Tree 12 := .split 1 0xb051 3 11 (-86148966538073) box19921_11_gram4 box19921_11_gram19
private theorem box19921_11_gram3_checked : box19921_11_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram3_run box19921_11_gram3_left_eq box19921_11_gram3_right_eq box19921_11_gram4_checked box19921_11_gram19_checked

def box19921_11_gram1 : Tree 12 := .split 19 0x4231502121303210215361522130321021532130321021532130321021532130321061b52153 1 11 (70264533747437) box19921_11_gram2 box19921_11_gram3
theorem box19921_11_gram1_checked : box19921_11_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram1_run box19921_11_gram1_left_eq box19921_11_gram1_right_eq box19921_11_gram2_checked box19921_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
