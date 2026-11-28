module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

/-! # Gram checks for row 22008 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22008_12_gram45_run : box22008_12_gram44_left.bind (run row22008Orientation.signs 0 0x0) = box22008_12_gram44_left :=
  run_from_zero row22008Orientation.signs 0 box22008_12_gram44_left

private def box22008_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram44_left 0 0 3 11 (-116461529334236) false).map Grid.toRows)
private def box22008_12_gram45_left : Option (Grid 12) := box22008_12_gram45_leftRows.map Grid.ofRows
private theorem box22008_12_gram45_left_eq : splitChild? row22008Orientation.signs box22008_12_gram44_left 0 0 3 11 (-116461529334236) false = box22008_12_gram45_left := by decide +kernel

private def box22008_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram44_left 0 0 3 11 (-116461529334236) true).map Grid.toRows)
private def box22008_12_gram45_right : Option (Grid 12) := box22008_12_gram45_rightRows.map Grid.ofRows
private theorem box22008_12_gram45_right_eq : splitChild? row22008Orientation.signs box22008_12_gram44_left 0 0 3 11 (-116461529334236) true = box22008_12_gram45_right := by decide +kernel

private def box22008_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram45_left.bind (run row22008Orientation.signs 6 0xb08380919183a3b898b391b3))).map Grid.toRows)
private def box22008_12_gram46_run0 : Option (Grid 12) := box22008_12_gram46_run0Rows.map Grid.ofRows
private theorem box22008_12_gram46_run0_eq : (box22008_12_gram45_left.bind (run row22008Orientation.signs 6 0xb08380919183a3b898b391b3)) = box22008_12_gram46_run0 := by decide +kernel

private theorem box22008_12_gram46_run : box22008_12_gram45_left.bind (run row22008Orientation.signs 6 0xb08380919183a3b898b391b3) = box22008_12_gram46_run0 :=
  box22008_12_gram46_run0_eq

private def box22008_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram46_run0 0 0 1 11 (81243439761255) false).map Grid.toRows)
private def box22008_12_gram46_left : Option (Grid 12) := box22008_12_gram46_leftRows.map Grid.ofRows
private theorem box22008_12_gram46_left_eq : splitChild? row22008Orientation.signs box22008_12_gram46_run0 0 0 1 11 (81243439761255) false = box22008_12_gram46_left := by decide +kernel

private def box22008_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram46_run0 0 0 1 11 (81243439761255) true).map Grid.toRows)
private def box22008_12_gram46_right : Option (Grid 12) := box22008_12_gram46_rightRows.map Grid.ofRows
private theorem box22008_12_gram46_right_eq : splitChild? row22008Orientation.signs box22008_12_gram46_run0 0 0 1 11 (81243439761255) true = box22008_12_gram46_right := by decide +kernel

private def box22008_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram46_left.bind (run row22008Orientation.signs 3 0xa08380b3b051))).map Grid.toRows)
private def box22008_12_gram47_run0 : Option (Grid 12) := box22008_12_gram47_run0Rows.map Grid.ofRows
private theorem box22008_12_gram47_run0_eq : (box22008_12_gram46_left.bind (run row22008Orientation.signs 3 0xa08380b3b051)) = box22008_12_gram47_run0 := by decide +kernel

private theorem box22008_12_gram47_run : box22008_12_gram46_left.bind (run row22008Orientation.signs 3 0xa08380b3b051) = box22008_12_gram47_run0 :=
  box22008_12_gram47_run0_eq

private def box22008_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram47_run0 0 0 3 11 (-124831786699747) false).map Grid.toRows)
private def box22008_12_gram47_left : Option (Grid 12) := box22008_12_gram47_leftRows.map Grid.ofRows
private theorem box22008_12_gram47_left_eq : splitChild? row22008Orientation.signs box22008_12_gram47_run0 0 0 3 11 (-124831786699747) false = box22008_12_gram47_left := by decide +kernel

private def box22008_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram47_run0 0 0 3 11 (-124831786699747) true).map Grid.toRows)
private def box22008_12_gram47_right : Option (Grid 12) := box22008_12_gram47_rightRows.map Grid.ofRows
private theorem box22008_12_gram47_right_eq : splitChild? row22008Orientation.signs box22008_12_gram47_run0 0 0 3 11 (-124831786699747) true = box22008_12_gram47_right := by decide +kernel

private def box22008_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram47_left.bind (run row22008Orientation.signs 32 0xa14343a2a342a14242b1b4a1b251a241a2314321213032102196a27691a461a4a19492a3a273a253a7b1a5b194a0a6909460a64021303210219661a4a094a16492a3a273a253a5b14091a690619094603210a1b8a0b3819391839083a273215373b021303210a9b8a3b898b3a7b391b380b370b3b083215353b170b1b031))).map Grid.toRows)
private def box22008_12_gram48_run0 : Option (Grid 12) := box22008_12_gram48_run0Rows.map Grid.ofRows
private theorem box22008_12_gram48_run0_eq : (box22008_12_gram47_left.bind (run row22008Orientation.signs 32 0xa14343a2a342a14242b1b4a1b251a241a2314321213032102196a27691a461a4a19492a3a273a253a7b1a5b194a0a6909460a64021303210219661a4a094a16492a3a273a253a5b14091a690619094603210a1b8a0b3819391839083a273215373b021303210a9b8a3b898b3a7b391b380b370b3b083215353b170b1b031)) = box22008_12_gram48_run0 := by decide +kernel

private def box22008_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram48_run0.bind (run row22008Orientation.signs 31 0xa14343a2a342a14242b1b4a1b251a241a2314321213032102196a27691a461a4a19492a3a273a253a7b1a5b194a0a6909460a64021303210219661a4a094))).map Grid.toRows)
private def box22008_12_gram48_run32 : Option (Grid 12) := box22008_12_gram48_run32Rows.map Grid.ofRows
private theorem box22008_12_gram48_run32_eq : (box22008_12_gram48_run0.bind (run row22008Orientation.signs 31 0xa14343a2a342a14242b1b4a1b251a241a2314321213032102196a27691a461a4a19492a3a273a253a7b1a5b194a0a6909460a64021303210219661a4a094)) = box22008_12_gram48_run32 := by decide +kernel

private theorem box22008_12_gram48_run : box22008_12_gram47_left.bind (run row22008Orientation.signs 63 0xa14343a2a342a14242b1b4a1b251a241a2314321213032102196a27691a461a4a19492a3a273a253a7b1a5b194a0a6909460a64021303210219661a4a094a16492a3a273a253a5b14091a690619094603210a1b8a0b3819391839083a273215373b021303210a9b8a3b898b3a7b391b380b370b3b083215353b170b1b031) = box22008_12_gram48_run32 :=
  run_from_eq row22008Orientation.signs 32 31 0xa14343a2a342a14242b1b4a1b251a241a2314321213032102196a27691a461a4a19492a3a273a253a7b1a5b194a0a6909460a64021303210219661a4a094a16492a3a273a253a5b14091a690619094603210a1b8a0b3819391839083a273215373b021303210a9b8a3b898b3a7b391b380b370b3b083215353b170b1b031 box22008_12_gram48_run0_eq (box22008_12_gram48_run32_eq)

def box22008_12_gram48 : Tree 12 := .close 63 0xa14343a2a342a14242b1b4a1b251a241a2314321213032102196a27691a461a4a19492a3a273a253a7b1a5b194a0a6909460a64021303210219661a4a094a16492a3a273a253a5b14091a690619094603210a1b8a0b3819391839083a273215373b021303210a9b8a3b898b3a7b391b380b370b3b083215353b170b1b031
private theorem box22008_12_gram48_checked : box22008_12_gram48.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram48_run (by decide +kernel)

private def box22008_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram47_right.bind (run row22008Orientation.signs 16 0xa690a0949460a0b39183a0839083a27373b9a9b8a3b873b8a79898b380b3b083))).map Grid.toRows)
private def box22008_12_gram49_run0 : Option (Grid 12) := box22008_12_gram49_run0Rows.map Grid.ofRows
private theorem box22008_12_gram49_run0_eq : (box22008_12_gram47_right.bind (run row22008Orientation.signs 16 0xa690a0949460a0b39183a0839083a27373b9a9b8a3b873b8a79898b380b3b083)) = box22008_12_gram49_run0 := by decide +kernel

private theorem box22008_12_gram49_run : box22008_12_gram47_right.bind (run row22008Orientation.signs 16 0xa690a0949460a0b39183a0839083a27373b9a9b8a3b873b8a79898b380b3b083) = box22008_12_gram49_run0 :=
  box22008_12_gram49_run0_eq

private def box22008_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram49_run0 0 0 1 11 (75996932011000) false).map Grid.toRows)
private def box22008_12_gram49_left : Option (Grid 12) := box22008_12_gram49_leftRows.map Grid.ofRows
private theorem box22008_12_gram49_left_eq : splitChild? row22008Orientation.signs box22008_12_gram49_run0 0 0 1 11 (75996932011000) false = box22008_12_gram49_left := by decide +kernel

private def box22008_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram49_run0 0 0 1 11 (75996932011000) true).map Grid.toRows)
private def box22008_12_gram49_right : Option (Grid 12) := box22008_12_gram49_rightRows.map Grid.ofRows
private theorem box22008_12_gram49_right_eq : splitChild? row22008Orientation.signs box22008_12_gram49_run0 0 0 1 11 (75996932011000) true = box22008_12_gram49_right := by decide +kernel

private def box22008_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram49_left.bind (run row22008Orientation.signs 32 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a381939183a273a25363726190916021303210219661a492a321303210a1b8219692a38193a273a253a5b1213032102196a16492a36190916021303210219661a492a3916021303210a1b8219661a492a381939183a273a253a5b121303210a1b82196a16492a38193a273a253619091602130321061a4a5b161b0b690a1b8a1b3b051))).map Grid.toRows)
private def box22008_12_gram50_run0 : Option (Grid 12) := box22008_12_gram50_run0Rows.map Grid.ofRows
private theorem box22008_12_gram50_run0_eq : (box22008_12_gram49_left.bind (run row22008Orientation.signs 32 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a381939183a273a25363726190916021303210219661a492a321303210a1b8219692a38193a273a253a5b1213032102196a16492a36190916021303210219661a492a3916021303210a1b8219661a492a381939183a273a253a5b121303210a1b82196a16492a38193a273a253619091602130321061a4a5b161b0b690a1b8a1b3b051)) = box22008_12_gram50_run0 := by decide +kernel

private def box22008_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram50_run0.bind (run row22008Orientation.signs 32 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a381939183a273a25363726190916021303210219661a492a321303210a1b8219692a38193a273a253a5b1213032102196a16492a36190916021303210219661a492a3))).map Grid.toRows)
private def box22008_12_gram50_run32 : Option (Grid 12) := box22008_12_gram50_run32Rows.map Grid.ofRows
private theorem box22008_12_gram50_run32_eq : (box22008_12_gram50_run0.bind (run row22008Orientation.signs 32 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a381939183a273a25363726190916021303210219661a492a321303210a1b8219692a38193a273a253a5b1213032102196a16492a36190916021303210219661a492a3)) = box22008_12_gram50_run32 := by decide +kernel

private def box22008_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram50_run32.bind (run row22008Orientation.signs 32 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a38193))).map Grid.toRows)
private def box22008_12_gram50_run64 : Option (Grid 12) := box22008_12_gram50_run64Rows.map Grid.ofRows
private theorem box22008_12_gram50_run64_eq : (box22008_12_gram50_run32.bind (run row22008Orientation.signs 32 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a38193)) = box22008_12_gram50_run64 := by decide +kernel

private def box22008_12_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram50_run64.bind (run row22008Orientation.signs 4 0x219661a4a2b392a3))).map Grid.toRows)
private def box22008_12_gram50_run96 : Option (Grid 12) := box22008_12_gram50_run96Rows.map Grid.ofRows
private theorem box22008_12_gram50_run96_eq : (box22008_12_gram50_run64.bind (run row22008Orientation.signs 4 0x219661a4a2b392a3)) = box22008_12_gram50_run96 := by decide +kernel

private theorem box22008_12_gram50_run : box22008_12_gram49_left.bind (run row22008Orientation.signs 100 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a381939183a273a25363726190916021303210219661a492a321303210a1b8219692a38193a273a253a5b1213032102196a16492a36190916021303210219661a492a3916021303210a1b8219661a492a381939183a273a253a5b121303210a1b82196a16492a38193a273a253619091602130321061a4a5b161b0b690a1b8a1b3b051) = box22008_12_gram50_run96 :=
  run_from_eq row22008Orientation.signs 32 68 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a381939183a273a25363726190916021303210219661a492a321303210a1b8219692a38193a273a253a5b1213032102196a16492a36190916021303210219661a492a3916021303210a1b8219661a492a381939183a273a253a5b121303210a1b82196a16492a38193a273a253619091602130321061a4a5b161b0b690a1b8a1b3b051 box22008_12_gram50_run0_eq (run_from_eq row22008Orientation.signs 32 36 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a381939183a273a25363726190916021303210219661a492a321303210a1b8219692a38193a273a253a5b1213032102196a16492a36190916021303210219661a492a3 box22008_12_gram50_run32_eq (run_from_eq row22008Orientation.signs 32 4 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a38193 box22008_12_gram50_run64_eq (box22008_12_gram50_run96_eq)))

private def box22008_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram50_run96 0 0 3 11 (-120646658016992) false).map Grid.toRows)
private def box22008_12_gram50_left : Option (Grid 12) := box22008_12_gram50_leftRows.map Grid.ofRows
private theorem box22008_12_gram50_left_eq : splitChild? row22008Orientation.signs box22008_12_gram50_run96 0 0 3 11 (-120646658016992) false = box22008_12_gram50_left := by decide +kernel

private def box22008_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram50_run96 0 0 3 11 (-120646658016992) true).map Grid.toRows)
private def box22008_12_gram50_right : Option (Grid 12) := box22008_12_gram50_rightRows.map Grid.ofRows
private theorem box22008_12_gram50_right_eq : splitChild? row22008Orientation.signs box22008_12_gram50_run96 0 0 3 11 (-120646658016992) true = box22008_12_gram50_right := by decide +kernel

private def box22008_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram50_left.bind (run row22008Orientation.signs 32 0xa432a2b1b251432121303210219621b561a4a194a164b2a392a39183a24343a2432161b094a0a69021303210a9b8a3b8a1b843962196a094a9b398b3a2b391b381b3a0b392a39183b0836372b2516190916021303210))).map Grid.toRows)
private def box22008_12_gram51_run0 : Option (Grid 12) := box22008_12_gram51_run0Rows.map Grid.ofRows
private theorem box22008_12_gram51_run0_eq : (box22008_12_gram50_left.bind (run row22008Orientation.signs 32 0xa432a2b1b251432121303210219621b561a4a194a164b2a392a39183a24343a2432161b094a0a69021303210a9b8a3b8a1b843962196a094a9b398b3a2b391b381b3a0b392a39183b0836372b2516190916021303210)) = box22008_12_gram51_run0 := by decide +kernel

private def box22008_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram51_run0.bind (run row22008Orientation.signs 11 0xa432a2b1b251432121303210219621b561a4a194a164))).map Grid.toRows)
private def box22008_12_gram51_run32 : Option (Grid 12) := box22008_12_gram51_run32Rows.map Grid.ofRows
private theorem box22008_12_gram51_run32_eq : (box22008_12_gram51_run0.bind (run row22008Orientation.signs 11 0xa432a2b1b251432121303210219621b561a4a194a164)) = box22008_12_gram51_run32 := by decide +kernel

private theorem box22008_12_gram51_run : box22008_12_gram50_left.bind (run row22008Orientation.signs 43 0xa432a2b1b251432121303210219621b561a4a194a164b2a392a39183a24343a2432161b094a0a69021303210a9b8a3b8a1b843962196a094a9b398b3a2b391b381b3a0b392a39183b0836372b2516190916021303210) = box22008_12_gram51_run32 :=
  run_from_eq row22008Orientation.signs 32 11 0xa432a2b1b251432121303210219621b561a4a194a164b2a392a39183a24343a2432161b094a0a69021303210a9b8a3b8a1b843962196a094a9b398b3a2b391b381b3a0b392a39183b0836372b2516190916021303210 box22008_12_gram51_run0_eq (box22008_12_gram51_run32_eq)

def box22008_12_gram51 : Tree 12 := .close 43 0xa432a2b1b251432121303210219621b561a4a194a164b2a392a39183a24343a2432161b094a0a69021303210a9b8a3b8a1b843962196a094a9b398b3a2b391b381b3a0b392a39183b0836372b2516190916021303210
private theorem box22008_12_gram51_checked : box22008_12_gram51.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram51_run (by decide +kernel)

private def box22008_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram50_right.bind (run row22008Orientation.signs 11 0xa64161b0a690a1b8a094a9b381b3a0b340b1b4a1b031))).map Grid.toRows)
private def box22008_12_gram52_run0 : Option (Grid 12) := box22008_12_gram52_run0Rows.map Grid.ofRows
private theorem box22008_12_gram52_run0_eq : (box22008_12_gram50_right.bind (run row22008Orientation.signs 11 0xa64161b0a690a1b8a094a9b381b3a0b340b1b4a1b031)) = box22008_12_gram52_run0 := by decide +kernel

private theorem box22008_12_gram52_run : box22008_12_gram50_right.bind (run row22008Orientation.signs 11 0xa64161b0a690a1b8a094a9b381b3a0b340b1b4a1b031) = box22008_12_gram52_run0 :=
  box22008_12_gram52_run0_eq

def box22008_12_gram52 : Tree 12 := .close 11 0xa64161b0a690a1b8a094a9b381b3a0b340b1b4a1b031
private theorem box22008_12_gram52_checked : box22008_12_gram52.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram52_run (by decide +kernel)

def box22008_12_gram50 : Tree 12 := .split 100 0x219661a4a2b392a3b251a690619021303210a1b82196a094a2b392a381939183a273b25161909460916021303210219661a4a2b392a3b25160312130321063b9a1b8219692a381939183a273a25363726190916021303210219661a492a321303210a1b8219692a38193a273a253a5b1213032102196a16492a36190916021303210219661a492a3916021303210a1b8219661a492a381939183a273a253a5b121303210a1b82196a16492a38193a273a253619091602130321061a4a5b161b0b690a1b8a1b3b051 3 11 (-120646658016992) box22008_12_gram51 box22008_12_gram52
private theorem box22008_12_gram50_checked : box22008_12_gram50.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram50_run box22008_12_gram50_left_eq box22008_12_gram50_right_eq box22008_12_gram51_checked box22008_12_gram52_checked

private def box22008_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram49_right.bind (run row22008Orientation.signs 32 0xa432a2b1b2514321a1203210219621b5a064b2a392a3a2434031432121303210219661a492a3a273a25343a2a69021303210219661a4a09492a3a273a253a5b14091a69094602130321073b9219661a4a094a16492a34091a6906190946021303210219661a4a09492a39183a273a2534091b7814381a69094602130321073b9a7b8a1b8a0948193a5b14091b78171b5a1b391b381b3))).map Grid.toRows)
private def box22008_12_gram53_run0 : Option (Grid 12) := box22008_12_gram53_run0Rows.map Grid.ofRows
private theorem box22008_12_gram53_run0_eq : (box22008_12_gram49_right.bind (run row22008Orientation.signs 32 0xa432a2b1b2514321a1203210219621b5a064b2a392a3a2434031432121303210219661a492a3a273a25343a2a69021303210219661a4a09492a3a273a253a5b14091a69094602130321073b9219661a4a094a16492a34091a6906190946021303210219661a4a09492a39183a273a2534091b7814381a69094602130321073b9a7b8a1b8a0948193a5b14091b78171b5a1b391b381b3)) = box22008_12_gram53_run0 := by decide +kernel

private def box22008_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram53_run0.bind (run row22008Orientation.signs 32 0xa432a2b1b2514321a1203210219621b5a064b2a392a3a2434031432121303210219661a492a3a273a25343a2a69021303210219661a4a09492a3a273a253a5b14091a69094602130321073b9219661a4a094a16492a3))).map Grid.toRows)
private def box22008_12_gram53_run32 : Option (Grid 12) := box22008_12_gram53_run32Rows.map Grid.ofRows
private theorem box22008_12_gram53_run32_eq : (box22008_12_gram53_run0.bind (run row22008Orientation.signs 32 0xa432a2b1b2514321a1203210219621b5a064b2a392a3a2434031432121303210219661a492a3a273a25343a2a69021303210219661a4a09492a3a273a253a5b14091a69094602130321073b9219661a4a094a16492a3)) = box22008_12_gram53_run32 := by decide +kernel

private def box22008_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram53_run32.bind (run row22008Orientation.signs 11 0xa432a2b1b2514321a1203210219621b5a064b2a392a3))).map Grid.toRows)
private def box22008_12_gram53_run64 : Option (Grid 12) := box22008_12_gram53_run64Rows.map Grid.ofRows
private theorem box22008_12_gram53_run64_eq : (box22008_12_gram53_run32.bind (run row22008Orientation.signs 11 0xa432a2b1b2514321a1203210219621b5a064b2a392a3)) = box22008_12_gram53_run64 := by decide +kernel

private theorem box22008_12_gram53_run : box22008_12_gram49_right.bind (run row22008Orientation.signs 75 0xa432a2b1b2514321a1203210219621b5a064b2a392a3a2434031432121303210219661a492a3a273a25343a2a69021303210219661a4a09492a3a273a253a5b14091a69094602130321073b9219661a4a094a16492a34091a6906190946021303210219661a4a09492a39183a273a2534091b7814381a69094602130321073b9a7b8a1b8a0948193a5b14091b78171b5a1b391b381b3) = box22008_12_gram53_run64 :=
  run_from_eq row22008Orientation.signs 32 43 0xa432a2b1b2514321a1203210219621b5a064b2a392a3a2434031432121303210219661a492a3a273a25343a2a69021303210219661a4a09492a3a273a253a5b14091a69094602130321073b9219661a4a094a16492a34091a6906190946021303210219661a4a09492a39183a273a2534091b7814381a69094602130321073b9a7b8a1b8a0948193a5b14091b78171b5a1b391b381b3 box22008_12_gram53_run0_eq (run_from_eq row22008Orientation.signs 32 11 0xa432a2b1b2514321a1203210219621b5a064b2a392a3a2434031432121303210219661a492a3a273a25343a2a69021303210219661a4a09492a3a273a253a5b14091a69094602130321073b9219661a4a094a16492a3 box22008_12_gram53_run32_eq (box22008_12_gram53_run64_eq))

def box22008_12_gram53 : Tree 12 := .close 75 0xa432a2b1b2514321a1203210219621b5a064b2a392a3a2434031432121303210219661a492a3a273a25343a2a69021303210219661a4a09492a3a273a253a5b14091a69094602130321073b9219661a4a094a16492a34091a6906190946021303210219661a4a09492a39183a273a2534091b7814381a69094602130321073b9a7b8a1b8a0948193a5b14091b78171b5a1b391b381b3
private theorem box22008_12_gram53_checked : box22008_12_gram53.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram53_run (by decide +kernel)

def box22008_12_gram49 : Tree 12 := .split 16 0xa690a0949460a0b39183a0839083a27373b9a9b8a3b873b8a79898b380b3b083 1 11 (75996932011000) box22008_12_gram50 box22008_12_gram53
private theorem box22008_12_gram49_checked : box22008_12_gram49.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram49_run box22008_12_gram49_left_eq box22008_12_gram49_right_eq box22008_12_gram50_checked box22008_12_gram53_checked

def box22008_12_gram47 : Tree 12 := .split 3 0xa08380b3b051 3 11 (-124831786699747) box22008_12_gram48 box22008_12_gram49
private theorem box22008_12_gram47_checked : box22008_12_gram47.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram47_run box22008_12_gram47_left_eq box22008_12_gram47_right_eq box22008_12_gram48_checked box22008_12_gram49_checked

private def box22008_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram46_right.bind (run row22008Orientation.signs 21 0x213032109183215321303210819390832153a7b1a09153713210a09871b5a1b391b371b380b353b1b031))).map Grid.toRows)
private def box22008_12_gram54_run0 : Option (Grid 12) := box22008_12_gram54_run0Rows.map Grid.ofRows
private theorem box22008_12_gram54_run0_eq : (box22008_12_gram46_right.bind (run row22008Orientation.signs 21 0x213032109183215321303210819390832153a7b1a09153713210a09871b5a1b391b371b380b353b1b031)) = box22008_12_gram54_run0 := by decide +kernel

private theorem box22008_12_gram54_run : box22008_12_gram46_right.bind (run row22008Orientation.signs 21 0x213032109183215321303210819390832153a7b1a09153713210a09871b5a1b391b371b380b353b1b031) = box22008_12_gram54_run0 :=
  box22008_12_gram54_run0_eq

private def box22008_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram54_run0 0 0 3 11 (-124831786699747) false).map Grid.toRows)
private def box22008_12_gram54_left : Option (Grid 12) := box22008_12_gram54_leftRows.map Grid.ofRows
private theorem box22008_12_gram54_left_eq : splitChild? row22008Orientation.signs box22008_12_gram54_run0 0 0 3 11 (-124831786699747) false = box22008_12_gram54_left := by decide +kernel

private def box22008_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram54_run0 0 0 3 11 (-124831786699747) true).map Grid.toRows)
private def box22008_12_gram54_right : Option (Grid 12) := box22008_12_gram54_rightRows.map Grid.ofRows
private theorem box22008_12_gram54_right_eq : splitChild? row22008Orientation.signs box22008_12_gram54_run0 0 0 3 11 (-124831786699747) true = box22008_12_gram54_right := by decide +kernel

private def box22008_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram54_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_12_gram55_run0 : Option (Grid 12) := box22008_12_gram55_run0Rows.map Grid.ofRows
private theorem box22008_12_gram55_run0_eq : (box22008_12_gram54_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_12_gram55_run0 := by decide +kernel

private theorem box22008_12_gram55_run : box22008_12_gram54_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_12_gram55_run0 :=
  box22008_12_gram55_run0_eq

def box22008_12_gram55 : Tree 12 := .close 1 0xb031
private theorem box22008_12_gram55_checked : box22008_12_gram55.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram55_run (by decide +kernel)

private def box22008_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram54_right.bind (run row22008Orientation.signs 32 0x926494a392a342a3a943a24343a2a231432194a021303210219661a4a194a09492a3a2734091a690946021303210219661a4a06492a39183a273a25343a26072a5b173b14091b781a6906190946021303210219661a4a1b3a0b370b392a3819391839083a273a25373b14091b781a690946021303210a9b8a3b873b898b3a5b391b381b3a0b3b083a27321534091946021303210))).map Grid.toRows)
private def box22008_12_gram56_run0 : Option (Grid 12) := box22008_12_gram56_run0Rows.map Grid.ofRows
private theorem box22008_12_gram56_run0_eq : (box22008_12_gram54_right.bind (run row22008Orientation.signs 32 0x926494a392a342a3a943a24343a2a231432194a021303210219661a4a194a09492a3a2734091a690946021303210219661a4a06492a39183a273a25343a26072a5b173b14091b781a6906190946021303210219661a4a1b3a0b370b392a3819391839083a273a25373b14091b781a690946021303210a9b8a3b873b898b3a5b391b381b3a0b3b083a27321534091946021303210)) = box22008_12_gram56_run0 := by decide +kernel

private def box22008_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram56_run0.bind (run row22008Orientation.signs 32 0x926494a392a342a3a943a24343a2a231432194a021303210219661a4a194a09492a3a2734091a690946021303210219661a4a06492a39183a273a25343a26072a5b173b14091b781a69061909460213032102196))).map Grid.toRows)
private def box22008_12_gram56_run32 : Option (Grid 12) := box22008_12_gram56_run32Rows.map Grid.ofRows
private theorem box22008_12_gram56_run32_eq : (box22008_12_gram56_run0.bind (run row22008Orientation.signs 32 0x926494a392a342a3a943a24343a2a231432194a021303210219661a4a194a09492a3a2734091a690946021303210219661a4a06492a39183a273a25343a26072a5b173b14091b781a69061909460213032102196)) = box22008_12_gram56_run32 := by decide +kernel

private def box22008_12_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram56_run32.bind (run row22008Orientation.signs 10 0x926494a392a342a3a943a24343a2a231432194a0))).map Grid.toRows)
private def box22008_12_gram56_run64 : Option (Grid 12) := box22008_12_gram56_run64Rows.map Grid.ofRows
private theorem box22008_12_gram56_run64_eq : (box22008_12_gram56_run32.bind (run row22008Orientation.signs 10 0x926494a392a342a3a943a24343a2a231432194a0)) = box22008_12_gram56_run64 := by decide +kernel

private theorem box22008_12_gram56_run : box22008_12_gram54_right.bind (run row22008Orientation.signs 74 0x926494a392a342a3a943a24343a2a231432194a021303210219661a4a194a09492a3a2734091a690946021303210219661a4a06492a39183a273a25343a26072a5b173b14091b781a6906190946021303210219661a4a1b3a0b370b392a3819391839083a273a25373b14091b781a690946021303210a9b8a3b873b898b3a5b391b381b3a0b3b083a27321534091946021303210) = box22008_12_gram56_run64 :=
  run_from_eq row22008Orientation.signs 32 42 0x926494a392a342a3a943a24343a2a231432194a021303210219661a4a194a09492a3a2734091a690946021303210219661a4a06492a39183a273a25343a26072a5b173b14091b781a6906190946021303210219661a4a1b3a0b370b392a3819391839083a273a25373b14091b781a690946021303210a9b8a3b873b898b3a5b391b381b3a0b3b083a27321534091946021303210 box22008_12_gram56_run0_eq (run_from_eq row22008Orientation.signs 32 10 0x926494a392a342a3a943a24343a2a231432194a021303210219661a4a194a09492a3a2734091a690946021303210219661a4a06492a39183a273a25343a26072a5b173b14091b781a69061909460213032102196 box22008_12_gram56_run32_eq (box22008_12_gram56_run64_eq))

def box22008_12_gram56 : Tree 12 := .close 74 0x926494a392a342a3a943a24343a2a231432194a021303210219661a4a194a09492a3a2734091a690946021303210219661a4a06492a39183a273a25343a26072a5b173b14091b781a6906190946021303210219661a4a1b3a0b370b392a3819391839083a273a25373b14091b781a690946021303210a9b8a3b873b898b3a5b391b381b3a0b3b083a27321534091946021303210
private theorem box22008_12_gram56_checked : box22008_12_gram56.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram56_run (by decide +kernel)

def box22008_12_gram54 : Tree 12 := .split 21 0x213032109183215321303210819390832153a7b1a09153713210a09871b5a1b391b371b380b353b1b031 3 11 (-124831786699747) box22008_12_gram55 box22008_12_gram56
private theorem box22008_12_gram54_checked : box22008_12_gram54.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram54_run box22008_12_gram54_left_eq box22008_12_gram54_right_eq box22008_12_gram55_checked box22008_12_gram56_checked

def box22008_12_gram46 : Tree 12 := .split 6 0xb08380919183a3b898b391b3 1 11 (81243439761255) box22008_12_gram47 box22008_12_gram54
private theorem box22008_12_gram46_checked : box22008_12_gram46.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram46_run box22008_12_gram46_left_eq box22008_12_gram46_right_eq box22008_12_gram47_checked box22008_12_gram54_checked

private def box22008_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram45_right.bind (run row22008Orientation.signs 3 0xa3b873b898b3))).map Grid.toRows)
private def box22008_12_gram57_run0 : Option (Grid 12) := box22008_12_gram57_run0Rows.map Grid.ofRows
private theorem box22008_12_gram57_run0_eq : (box22008_12_gram45_right.bind (run row22008Orientation.signs 3 0xa3b873b898b3)) = box22008_12_gram57_run0 := by decide +kernel

private theorem box22008_12_gram57_run : box22008_12_gram45_right.bind (run row22008Orientation.signs 3 0xa3b873b898b3) = box22008_12_gram57_run0 :=
  box22008_12_gram57_run0_eq

private def box22008_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram57_run0 0 0 1 11 (81243439761255) false).map Grid.toRows)
private def box22008_12_gram57_left : Option (Grid 12) := box22008_12_gram57_leftRows.map Grid.ofRows
private theorem box22008_12_gram57_left_eq : splitChild? row22008Orientation.signs box22008_12_gram57_run0 0 0 1 11 (81243439761255) false = box22008_12_gram57_left := by decide +kernel

private def box22008_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram57_run0 0 0 1 11 (81243439761255) true).map Grid.toRows)
private def box22008_12_gram57_right : Option (Grid 12) := box22008_12_gram57_rightRows.map Grid.ofRows
private theorem box22008_12_gram57_right_eq : splitChild? row22008Orientation.signs box22008_12_gram57_run0 0 0 1 11 (81243439761255) true = box22008_12_gram57_right := by decide +kernel

private def box22008_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram57_left.bind (run row22008Orientation.signs 11 0xa08380b380b9908380b180b99083b07373b980b9b051))).map Grid.toRows)
private def box22008_12_gram58_run0 : Option (Grid 12) := box22008_12_gram58_run0Rows.map Grid.ofRows
private theorem box22008_12_gram58_run0_eq : (box22008_12_gram57_left.bind (run row22008Orientation.signs 11 0xa08380b380b9908380b180b99083b07373b980b9b051)) = box22008_12_gram58_run0 := by decide +kernel

private theorem box22008_12_gram58_run : box22008_12_gram57_left.bind (run row22008Orientation.signs 11 0xa08380b380b9908380b180b99083b07373b980b9b051) = box22008_12_gram58_run0 :=
  box22008_12_gram58_run0_eq

private def box22008_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram58_run0 0 0 3 11 (-108091271968726) false).map Grid.toRows)
private def box22008_12_gram58_left : Option (Grid 12) := box22008_12_gram58_leftRows.map Grid.ofRows
private theorem box22008_12_gram58_left_eq : splitChild? row22008Orientation.signs box22008_12_gram58_run0 0 0 3 11 (-108091271968726) false = box22008_12_gram58_left := by decide +kernel

private def box22008_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram58_run0 0 0 3 11 (-108091271968726) true).map Grid.toRows)
private def box22008_12_gram58_right : Option (Grid 12) := box22008_12_gram58_rightRows.map Grid.ofRows
private theorem box22008_12_gram58_right_eq : splitChild? row22008Orientation.signs box22008_12_gram58_run0 0 0 3 11 (-108091271968726) true = box22008_12_gram58_right := by decide +kernel

private def box22008_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram58_left.bind (run row22008Orientation.signs 22 0xa194a16491b391b061b094a0b690a6909460a1b390a3a0b140b1b4a1b031a9b8a3b8a1b898b381b3a0b3b083))).map Grid.toRows)
private def box22008_12_gram59_run0 : Option (Grid 12) := box22008_12_gram59_run0Rows.map Grid.ofRows
private theorem box22008_12_gram59_run0_eq : (box22008_12_gram58_left.bind (run row22008Orientation.signs 22 0xa194a16491b391b061b094a0b690a6909460a1b390a3a0b140b1b4a1b031a9b8a3b8a1b898b381b3a0b3b083)) = box22008_12_gram59_run0 := by decide +kernel

private theorem box22008_12_gram59_run : box22008_12_gram58_left.bind (run row22008Orientation.signs 22 0xa194a16491b391b061b094a0b690a6909460a1b390a3a0b140b1b4a1b031a9b8a3b8a1b898b381b3a0b3b083) = box22008_12_gram59_run0 :=
  box22008_12_gram59_run0_eq

def box22008_12_gram59 : Tree 12 := .close 22 0xa194a16491b391b061b094a0b690a6909460a1b390a3a0b140b1b4a1b031a9b8a3b8a1b898b381b3a0b3b083
private theorem box22008_12_gram59_checked : box22008_12_gram59.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram59_run (by decide +kernel)

private def box22008_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram58_right.bind (run row22008Orientation.signs 2 0x10b3b031))).map Grid.toRows)
private def box22008_12_gram60_run0 : Option (Grid 12) := box22008_12_gram60_run0Rows.map Grid.ofRows
private theorem box22008_12_gram60_run0_eq : (box22008_12_gram58_right.bind (run row22008Orientation.signs 2 0x10b3b031)) = box22008_12_gram60_run0 := by decide +kernel

private theorem box22008_12_gram60_run : box22008_12_gram58_right.bind (run row22008Orientation.signs 2 0x10b3b031) = box22008_12_gram60_run0 :=
  box22008_12_gram60_run0_eq

def box22008_12_gram60 : Tree 12 := .close 2 0x10b3b031
private theorem box22008_12_gram60_checked : box22008_12_gram60.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram60_run (by decide +kernel)

def box22008_12_gram58 : Tree 12 := .split 11 0xa08380b380b9908380b180b99083b07373b980b9b051 3 11 (-108091271968726) box22008_12_gram59 box22008_12_gram60
private theorem box22008_12_gram58_checked : box22008_12_gram58.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram58_run box22008_12_gram58_left_eq box22008_12_gram58_right_eq box22008_12_gram59_checked box22008_12_gram60_checked

private def box22008_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram57_right.bind (run row22008Orientation.signs 14 0xa08380b380b99083b073a5b1537173b980b9a1b871b871b5a7b3b051))).map Grid.toRows)
private def box22008_12_gram61_run0 : Option (Grid 12) := box22008_12_gram61_run0Rows.map Grid.ofRows
private theorem box22008_12_gram61_run0_eq : (box22008_12_gram57_right.bind (run row22008Orientation.signs 14 0xa08380b380b99083b073a5b1537173b980b9a1b871b871b5a7b3b051)) = box22008_12_gram61_run0 := by decide +kernel

private theorem box22008_12_gram61_run : box22008_12_gram57_right.bind (run row22008Orientation.signs 14 0xa08380b380b99083b073a5b1537173b980b9a1b871b871b5a7b3b051) = box22008_12_gram61_run0 :=
  box22008_12_gram61_run0_eq

private def box22008_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram61_run0 0 0 3 11 (-108091271968726) false).map Grid.toRows)
private def box22008_12_gram61_left : Option (Grid 12) := box22008_12_gram61_leftRows.map Grid.ofRows
private theorem box22008_12_gram61_left_eq : splitChild? row22008Orientation.signs box22008_12_gram61_run0 0 0 3 11 (-108091271968726) false = box22008_12_gram61_left := by decide +kernel

private def box22008_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram61_run0 0 0 3 11 (-108091271968726) true).map Grid.toRows)
private def box22008_12_gram61_right : Option (Grid 12) := box22008_12_gram61_rightRows.map Grid.ofRows
private theorem box22008_12_gram61_right_eq : splitChild? row22008Orientation.signs box22008_12_gram61_run0 0 0 3 11 (-108091271968726) true = box22008_12_gram61_right := by decide +kernel

private def box22008_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram61_left.bind (run row22008Orientation.signs 6 0x90833210a9b8a3b898b3a5b3))).map Grid.toRows)
private def box22008_12_gram62_run0 : Option (Grid 12) := box22008_12_gram62_run0Rows.map Grid.ofRows
private theorem box22008_12_gram62_run0_eq : (box22008_12_gram61_left.bind (run row22008Orientation.signs 6 0x90833210a9b8a3b898b3a5b3)) = box22008_12_gram62_run0 := by decide +kernel

private theorem box22008_12_gram62_run : box22008_12_gram61_left.bind (run row22008Orientation.signs 6 0x90833210a9b8a3b898b3a5b3) = box22008_12_gram62_run0 :=
  box22008_12_gram62_run0_eq

private def box22008_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram62_run0 0 0 1 11 (86489947511509) false).map Grid.toRows)
private def box22008_12_gram62_left : Option (Grid 12) := box22008_12_gram62_leftRows.map Grid.ofRows
private theorem box22008_12_gram62_left_eq : splitChild? row22008Orientation.signs box22008_12_gram62_run0 0 0 1 11 (86489947511509) false = box22008_12_gram62_left := by decide +kernel

private def box22008_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram62_run0 0 0 1 11 (86489947511509) true).map Grid.toRows)
private def box22008_12_gram62_right : Option (Grid 12) := box22008_12_gram62_rightRows.map Grid.ofRows
private theorem box22008_12_gram62_right_eq : splitChild? row22008Orientation.signs box22008_12_gram62_run0 0 0 1 11 (86489947511509) true = box22008_12_gram62_right := by decide +kernel

private def box22008_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram62_left.bind (run row22008Orientation.signs 32 0x21a443a24231403121303210a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a22130321021a4a273a2539783a273607273b9a1b870b3b781b051))).map Grid.toRows)
private def box22008_12_gram63_run0 : Option (Grid 12) := box22008_12_gram63_run0Rows.map Grid.ofRows
private theorem box22008_12_gram63_run0_eq : (box22008_12_gram62_left.bind (run row22008Orientation.signs 32 0x21a443a24231403121303210a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a22130321021a4a273a2539783a273607273b9a1b870b3b781b051)) = box22008_12_gram63_run0 := by decide +kernel

private def box22008_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram63_run0.bind (run row22008Orientation.signs 31 0x21a443a24231403121303210a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130))).map Grid.toRows)
private def box22008_12_gram63_run32 : Option (Grid 12) := box22008_12_gram63_run32Rows.map Grid.ofRows
private theorem box22008_12_gram63_run32_eq : (box22008_12_gram63_run0.bind (run row22008Orientation.signs 31 0x21a443a24231403121303210a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130)) = box22008_12_gram63_run32 := by decide +kernel

private theorem box22008_12_gram63_run : box22008_12_gram62_left.bind (run row22008Orientation.signs 63 0x21a443a24231403121303210a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a22130321021a4a273a2539783a273607273b9a1b870b3b781b051) = box22008_12_gram63_run32 :=
  run_from_eq row22008Orientation.signs 32 31 0x21a443a24231403121303210a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a22130321021a4a273a2539783a273607273b9a1b870b3b781b051 box22008_12_gram63_run0_eq (box22008_12_gram63_run32_eq)

private def box22008_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram63_run32 0 0 3 11 (-112276400651481) false).map Grid.toRows)
private def box22008_12_gram63_left : Option (Grid 12) := box22008_12_gram63_leftRows.map Grid.ofRows
private theorem box22008_12_gram63_left_eq : splitChild? row22008Orientation.signs box22008_12_gram63_run32 0 0 3 11 (-112276400651481) false = box22008_12_gram63_left := by decide +kernel

private def box22008_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram63_run32 0 0 3 11 (-112276400651481) true).map Grid.toRows)
private def box22008_12_gram63_right : Option (Grid 12) := box22008_12_gram63_rightRows.map Grid.ofRows
private theorem box22008_12_gram63_right_eq : splitChild? row22008Orientation.signs box22008_12_gram63_run32 0 0 3 11 (-112276400651481) true = box22008_12_gram63_right := by decide +kernel

private def box22008_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram63_left.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1537142314321946021303210a297219661a4a194a9b3a1b392a3978391839083a25394a275b1537142314031a690946021303210a9b8a3b8a1b8a798a29721a4a094a9b398b3a7b3a5b391b381b371b3a0b392a3b083a25343a242314031946021303210))).map Grid.toRows)
private def box22008_12_gram64_run0 : Option (Grid 12) := box22008_12_gram64_run0Rows.map Grid.ofRows
private theorem box22008_12_gram64_run0_eq : (box22008_12_gram63_left.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1537142314321946021303210a297219661a4a194a9b3a1b392a3978391839083a25394a275b1537142314031a690946021303210a9b8a3b8a1b8a798a29721a4a094a9b398b3a7b3a5b391b381b371b3a0b392a3b083a25343a242314031946021303210)) = box22008_12_gram64_run0 := by decide +kernel

private def box22008_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram64_run0.bind (run row22008Orientation.signs 26 0x926494a392a342a3a253a24343a2a5b1537142314321946021303210a297219661a4a194a9b3a1b392a3978391839083a25394a2))).map Grid.toRows)
private def box22008_12_gram64_run32 : Option (Grid 12) := box22008_12_gram64_run32Rows.map Grid.ofRows
private theorem box22008_12_gram64_run32_eq : (box22008_12_gram64_run0.bind (run row22008Orientation.signs 26 0x926494a392a342a3a253a24343a2a5b1537142314321946021303210a297219661a4a194a9b3a1b392a3978391839083a25394a2)) = box22008_12_gram64_run32 := by decide +kernel

private theorem box22008_12_gram64_run : box22008_12_gram63_left.bind (run row22008Orientation.signs 58 0x926494a392a342a3a253a24343a2a5b1537142314321946021303210a297219661a4a194a9b3a1b392a3978391839083a25394a275b1537142314031a690946021303210a9b8a3b8a1b8a798a29721a4a094a9b398b3a7b3a5b391b381b371b3a0b392a3b083a25343a242314031946021303210) = box22008_12_gram64_run32 :=
  run_from_eq row22008Orientation.signs 32 26 0x926494a392a342a3a253a24343a2a5b1537142314321946021303210a297219661a4a194a9b3a1b392a3978391839083a25394a275b1537142314031a690946021303210a9b8a3b8a1b8a798a29721a4a094a9b398b3a7b3a5b391b381b371b3a0b392a3b083a25343a242314031946021303210 box22008_12_gram64_run0_eq (box22008_12_gram64_run32_eq)

def box22008_12_gram64 : Tree 12 := .close 58 0x926494a392a342a3a253a24343a2a5b1537142314321946021303210a297219661a4a194a9b3a1b392a3978391839083a25394a275b1537142314031a690946021303210a9b8a3b8a1b8a798a29721a4a094a9b398b3a7b3a5b391b381b371b3a0b392a3b083a25343a242314031946021303210
private theorem box22008_12_gram64_checked : box22008_12_gram64.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram64_run (by decide +kernel)

private def box22008_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram63_right.bind (run row22008Orientation.signs 8 0x312021a4a1b3a253a3b8a1b8a5b381b3))).map Grid.toRows)
private def box22008_12_gram65_run0 : Option (Grid 12) := box22008_12_gram65_run0Rows.map Grid.ofRows
private theorem box22008_12_gram65_run0_eq : (box22008_12_gram63_right.bind (run row22008Orientation.signs 8 0x312021a4a1b3a253a3b8a1b8a5b381b3)) = box22008_12_gram65_run0 := by decide +kernel

private theorem box22008_12_gram65_run : box22008_12_gram63_right.bind (run row22008Orientation.signs 8 0x312021a4a1b3a253a3b8a1b8a5b381b3) = box22008_12_gram65_run0 :=
  box22008_12_gram65_run0_eq

def box22008_12_gram65 : Tree 12 := .close 8 0x312021a4a1b3a253a3b8a1b8a5b381b3
private theorem box22008_12_gram65_checked : box22008_12_gram65.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram65_run (by decide +kernel)

def box22008_12_gram63 : Tree 12 := .split 63 0x21a443a24231403121303210a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a242312130321021a4a273a25343a22130321021a4a273a2539783a273607273b9a1b870b3b781b051 3 11 (-112276400651481) box22008_12_gram64 box22008_12_gram65
private theorem box22008_12_gram63_checked : box22008_12_gram63.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram63_run box22008_12_gram63_left_eq box22008_12_gram63_right_eq box22008_12_gram64_checked box22008_12_gram65_checked

private def box22008_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram62_right.bind (run row22008Orientation.signs 32 0x906494a390a3a04394a243a242314031432121303210219661b521b561a492a3b273a273a25343a265726532a13221303210219621b561a492a3b273a273a25332102196a1b521b561a492a3b273a2736372a532658132a0a690a5b3a2739173a073a25353716190321073b9a7b8a097a5b370b39783a2739173215375b1b7815371b69073b9a1b871b591b381b371b3a0b3b781b051))).map Grid.toRows)
private def box22008_12_gram66_run0 : Option (Grid 12) := box22008_12_gram66_run0Rows.map Grid.ofRows
private theorem box22008_12_gram66_run0_eq : (box22008_12_gram62_right.bind (run row22008Orientation.signs 32 0x906494a390a3a04394a243a242314031432121303210219661b521b561a492a3b273a273a25343a265726532a13221303210219621b561a492a3b273a273a25332102196a1b521b561a492a3b273a2736372a532658132a0a690a5b3a2739173a073a25353716190321073b9a7b8a097a5b370b39783a2739173215375b1b7815371b69073b9a1b871b591b381b371b3a0b3b781b051)) = box22008_12_gram66_run0 := by decide +kernel

private def box22008_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram66_run0.bind (run row22008Orientation.signs 32 0x906494a390a3a04394a243a242314031432121303210219661b521b561a492a3b273a273a25343a265726532a13221303210219621b561a492a3b273a273a25332102196a1b521b561a492a3b273a2736372a5326581))).map Grid.toRows)
private def box22008_12_gram66_run32 : Option (Grid 12) := box22008_12_gram66_run32Rows.map Grid.ofRows
private theorem box22008_12_gram66_run32_eq : (box22008_12_gram66_run0.bind (run row22008Orientation.signs 32 0x906494a390a3a04394a243a242314031432121303210219661b521b561a492a3b273a273a25343a265726532a13221303210219621b561a492a3b273a273a25332102196a1b521b561a492a3b273a2736372a5326581)) = box22008_12_gram66_run32 := by decide +kernel

private def box22008_12_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram66_run32.bind (run row22008Orientation.signs 11 0x906494a390a3a04394a243a242314031432121303210))).map Grid.toRows)
private def box22008_12_gram66_run64 : Option (Grid 12) := box22008_12_gram66_run64Rows.map Grid.ofRows
private theorem box22008_12_gram66_run64_eq : (box22008_12_gram66_run32.bind (run row22008Orientation.signs 11 0x906494a390a3a04394a243a242314031432121303210)) = box22008_12_gram66_run64 := by decide +kernel

private theorem box22008_12_gram66_run : box22008_12_gram62_right.bind (run row22008Orientation.signs 75 0x906494a390a3a04394a243a242314031432121303210219661b521b561a492a3b273a273a25343a265726532a13221303210219621b561a492a3b273a273a25332102196a1b521b561a492a3b273a2736372a532658132a0a690a5b3a2739173a073a25353716190321073b9a7b8a097a5b370b39783a2739173215375b1b7815371b69073b9a1b871b591b381b371b3a0b3b781b051) = box22008_12_gram66_run64 :=
  run_from_eq row22008Orientation.signs 32 43 0x906494a390a3a04394a243a242314031432121303210219661b521b561a492a3b273a273a25343a265726532a13221303210219621b561a492a3b273a273a25332102196a1b521b561a492a3b273a2736372a532658132a0a690a5b3a2739173a073a25353716190321073b9a7b8a097a5b370b39783a2739173215375b1b7815371b69073b9a1b871b591b381b371b3a0b3b781b051 box22008_12_gram66_run0_eq (run_from_eq row22008Orientation.signs 32 11 0x906494a390a3a04394a243a242314031432121303210219661b521b561a492a3b273a273a25343a265726532a13221303210219621b561a492a3b273a273a25332102196a1b521b561a492a3b273a2736372a5326581 box22008_12_gram66_run32_eq (box22008_12_gram66_run64_eq))

def box22008_12_gram66 : Tree 12 := .close 75 0x906494a390a3a04394a243a242314031432121303210219661b521b561a492a3b273a273a25343a265726532a13221303210219621b561a492a3b273a273a25332102196a1b521b561a492a3b273a2736372a532658132a0a690a5b3a2739173a073a25353716190321073b9a7b8a097a5b370b39783a2739173215375b1b7815371b69073b9a1b871b591b381b371b3a0b3b781b051
private theorem box22008_12_gram66_checked : box22008_12_gram66.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram66_run (by decide +kernel)

def box22008_12_gram62 : Tree 12 := .split 6 0x90833210a9b8a3b898b3a5b3 1 11 (86489947511509) box22008_12_gram63 box22008_12_gram66
private theorem box22008_12_gram62_checked : box22008_12_gram62.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram62_run box22008_12_gram62_left_eq box22008_12_gram62_right_eq box22008_12_gram63_checked box22008_12_gram66_checked

private def box22008_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram61_right.bind (run row22008Orientation.signs 30 0xa14343a2a342a142a13243212130321021b521a4a193b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b375b391b3a2732153))).map Grid.toRows)
private def box22008_12_gram67_run0 : Option (Grid 12) := box22008_12_gram67_run0Rows.map Grid.ofRows
private theorem box22008_12_gram67_run0_eq : (box22008_12_gram61_right.bind (run row22008Orientation.signs 30 0xa14343a2a342a142a13243212130321021b521a4a193b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b375b391b3a2732153)) = box22008_12_gram67_run0 := by decide +kernel

private theorem box22008_12_gram67_run : box22008_12_gram61_right.bind (run row22008Orientation.signs 30 0xa14343a2a342a142a13243212130321021b521a4a193b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b375b391b3a2732153) = box22008_12_gram67_run0 :=
  box22008_12_gram67_run0_eq

def box22008_12_gram67 : Tree 12 := .close 30 0xa14343a2a342a142a13243212130321021b521a4a193b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b375b391b3a2732153
private theorem box22008_12_gram67_checked : box22008_12_gram67.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram67_run (by decide +kernel)

def box22008_12_gram61 : Tree 12 := .split 14 0xa08380b380b99083b073a5b1537173b980b9a1b871b871b5a7b3b051 3 11 (-108091271968726) box22008_12_gram62 box22008_12_gram67
private theorem box22008_12_gram61_checked : box22008_12_gram61.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram61_run box22008_12_gram61_left_eq box22008_12_gram61_right_eq box22008_12_gram62_checked box22008_12_gram67_checked

def box22008_12_gram57 : Tree 12 := .split 3 0xa3b873b898b3 1 11 (81243439761255) box22008_12_gram58 box22008_12_gram61
private theorem box22008_12_gram57_checked : box22008_12_gram57.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram57_run box22008_12_gram57_left_eq box22008_12_gram57_right_eq box22008_12_gram58_checked box22008_12_gram61_checked

def box22008_12_gram45 : Tree 12 := .split 0 0x0 3 11 (-116461529334236) box22008_12_gram46 box22008_12_gram57
theorem box22008_12_gram45_checked : box22008_12_gram45.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram45_run box22008_12_gram45_left_eq box22008_12_gram45_right_eq box22008_12_gram46_checked box22008_12_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
