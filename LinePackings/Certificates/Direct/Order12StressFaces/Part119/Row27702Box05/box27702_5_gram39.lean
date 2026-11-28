module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds

/-! # Gram checks for row 27702 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram31_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_5_gram39_run0 : Option (Grid 12) := box27702_5_gram39_run0Rows.map Grid.ofRows
private theorem box27702_5_gram39_run0_eq : (box27702_5_gram31_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_5_gram39_run0 := by decide +kernel

private theorem box27702_5_gram39_run : box27702_5_gram31_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_5_gram39_run0 :=
  box27702_5_gram39_run0_eq

private def box27702_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram39_run0 0 0 3 11 (-84877869871879) false).map Grid.toRows)
private def box27702_5_gram39_left : Option (Grid 12) := box27702_5_gram39_leftRows.map Grid.ofRows
private theorem box27702_5_gram39_left_eq : splitChild? row27702Orientation.signs box27702_5_gram39_run0 0 0 3 11 (-84877869871879) false = box27702_5_gram39_left := by decide +kernel

private def box27702_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram39_run0 0 0 3 11 (-84877869871879) true).map Grid.toRows)
private def box27702_5_gram39_right : Option (Grid 12) := box27702_5_gram39_rightRows.map Grid.ofRows
private theorem box27702_5_gram39_right_eq : splitChild? row27702Orientation.signs box27702_5_gram39_run0 0 0 3 11 (-84877869871879) true = box27702_5_gram39_right := by decide +kernel

private def box27702_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram39_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53))).map Grid.toRows)
private def box27702_5_gram40_run0 : Option (Grid 12) := box27702_5_gram40_run0Rows.map Grid.ofRows
private theorem box27702_5_gram40_run0_eq : (box27702_5_gram39_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53)) = box27702_5_gram40_run0 := by decide +kernel

private theorem box27702_5_gram40_run : box27702_5_gram39_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53) = box27702_5_gram40_run0 :=
  box27702_5_gram40_run0_eq

private def box27702_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram40_run0 0 0 1 11 (83958068608856) false).map Grid.toRows)
private def box27702_5_gram40_left : Option (Grid 12) := box27702_5_gram40_leftRows.map Grid.ofRows
private theorem box27702_5_gram40_left_eq : splitChild? row27702Orientation.signs box27702_5_gram40_run0 0 0 1 11 (83958068608856) false = box27702_5_gram40_left := by decide +kernel

private def box27702_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram40_run0 0 0 1 11 (83958068608856) true).map Grid.toRows)
private def box27702_5_gram40_right : Option (Grid 12) := box27702_5_gram40_rightRows.map Grid.ofRows
private theorem box27702_5_gram40_right_eq : splitChild? row27702Orientation.signs box27702_5_gram40_run0 0 0 1 11 (83958068608856) true = box27702_5_gram40_right := by decide +kernel

private theorem box27702_5_gram41_run : box27702_5_gram40_left.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram40_left :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram40_left

private def box27702_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram40_left 0 0 3 11 (-105065641323251) false).map Grid.toRows)
private def box27702_5_gram41_left : Option (Grid 12) := box27702_5_gram41_leftRows.map Grid.ofRows
private theorem box27702_5_gram41_left_eq : splitChild? row27702Orientation.signs box27702_5_gram40_left 0 0 3 11 (-105065641323251) false = box27702_5_gram41_left := by decide +kernel

private def box27702_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram40_left 0 0 3 11 (-105065641323251) true).map Grid.toRows)
private def box27702_5_gram41_right : Option (Grid 12) := box27702_5_gram41_rightRows.map Grid.ofRows
private theorem box27702_5_gram41_right_eq : splitChild? row27702Orientation.signs box27702_5_gram40_left 0 0 3 11 (-105065641323251) true = box27702_5_gram41_right := by decide +kernel

private def box27702_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram41_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031))).map Grid.toRows)
private def box27702_5_gram42_run0 : Option (Grid 12) := box27702_5_gram42_run0Rows.map Grid.ofRows
private theorem box27702_5_gram42_run0_eq : (box27702_5_gram41_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031)) = box27702_5_gram42_run0 := by decide +kernel

private theorem box27702_5_gram42_run : box27702_5_gram41_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031) = box27702_5_gram42_run0 :=
  box27702_5_gram42_run0_eq

private def box27702_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram42_run0 0 0 1 11 (73128982880327) false).map Grid.toRows)
private def box27702_5_gram42_left : Option (Grid 12) := box27702_5_gram42_leftRows.map Grid.ofRows
private theorem box27702_5_gram42_left_eq : splitChild? row27702Orientation.signs box27702_5_gram42_run0 0 0 1 11 (73128982880327) false = box27702_5_gram42_left := by decide +kernel

private def box27702_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram42_run0 0 0 1 11 (73128982880327) true).map Grid.toRows)
private def box27702_5_gram42_right : Option (Grid 12) := box27702_5_gram42_rightRows.map Grid.ofRows
private theorem box27702_5_gram42_right_eq : splitChild? row27702Orientation.signs box27702_5_gram42_run0 0 0 1 11 (73128982880327) true = box27702_5_gram42_right := by decide +kernel

private def box27702_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram42_left.bind (run row27702Orientation.signs 32 0xb94242b1b241b42142b021b0b24042a7a253a2b152b121b032b992b6b2635263b2613210a4b861b565b3ba5353b1534152b021b0849384b154b143b150b1b031))).map Grid.toRows)
private def box27702_5_gram43_run0 : Option (Grid 12) := box27702_5_gram43_run0Rows.map Grid.ofRows
private theorem box27702_5_gram43_run0_eq : (box27702_5_gram42_left.bind (run row27702Orientation.signs 32 0xb94242b1b241b42142b021b0b24042a7a253a2b152b121b032b992b6b2635263b2613210a4b861b565b3ba5353b1534152b021b0849384b154b143b150b1b031)) = box27702_5_gram43_run0 := by decide +kernel

private theorem box27702_5_gram43_run : box27702_5_gram42_left.bind (run row27702Orientation.signs 32 0xb94242b1b241b42142b021b0b24042a7a253a2b152b121b032b992b6b2635263b2613210a4b861b565b3ba5353b1534152b021b0849384b154b143b150b1b031) = box27702_5_gram43_run0 :=
  box27702_5_gram43_run0_eq

def box27702_5_gram43 : Tree 12 := .close 32 0xb94242b1b241b42142b021b0b24042a7a253a2b152b121b032b992b6b2635263b2613210a4b861b565b3ba5353b1534152b021b0849384b154b143b150b1b031
private theorem box27702_5_gram43_checked : box27702_5_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram43_run (by decide +kernel)

private def box27702_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram42_right.bind (run row27702Orientation.signs 6 0x5341849384b154b143b1b041))).map Grid.toRows)
private def box27702_5_gram44_run0 : Option (Grid 12) := box27702_5_gram44_run0Rows.map Grid.ofRows
private theorem box27702_5_gram44_run0_eq : (box27702_5_gram42_right.bind (run row27702Orientation.signs 6 0x5341849384b154b143b1b041)) = box27702_5_gram44_run0 := by decide +kernel

private theorem box27702_5_gram44_run : box27702_5_gram42_right.bind (run row27702Orientation.signs 6 0x5341849384b154b143b1b041) = box27702_5_gram44_run0 :=
  box27702_5_gram44_run0_eq

private def box27702_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram44_run0 0 0 3 11 (-115159527048937) false).map Grid.toRows)
private def box27702_5_gram44_left : Option (Grid 12) := box27702_5_gram44_leftRows.map Grid.ofRows
private theorem box27702_5_gram44_left_eq : splitChild? row27702Orientation.signs box27702_5_gram44_run0 0 0 3 11 (-115159527048937) false = box27702_5_gram44_left := by decide +kernel

private def box27702_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram44_run0 0 0 3 11 (-115159527048937) true).map Grid.toRows)
private def box27702_5_gram44_right : Option (Grid 12) := box27702_5_gram44_rightRows.map Grid.ofRows
private theorem box27702_5_gram44_right_eq : splitChild? row27702Orientation.signs box27702_5_gram44_run0 0 0 3 11 (-115159527048937) true = box27702_5_gram44_right := by decide +kernel

private def box27702_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram44_left.bind (run row27702Orientation.signs 32 0x32a552a4a274a253a47254b1a2b142b021b0b490529042a792b69083b263a2b150b1b261219021603210a4b892b6618480b390836083b06284b1b2615261b4902160618461b380b3849381939183b08390836083ba538091645186b963b9a3b852b6a1b598b365b364b391b361b3ba5343b1b031))).map Grid.toRows)
private def box27702_5_gram45_run0 : Option (Grid 12) := box27702_5_gram45_run0Rows.map Grid.ofRows
private theorem box27702_5_gram45_run0_eq : (box27702_5_gram44_left.bind (run row27702Orientation.signs 32 0x32a552a4a274a253a47254b1a2b142b021b0b490529042a792b69083b263a2b150b1b261219021603210a4b892b6618480b390836083b06284b1b2615261b4902160618461b380b3849381939183b08390836083ba538091645186b963b9a3b852b6a1b598b365b364b391b361b3ba5343b1b031)) = box27702_5_gram45_run0 := by decide +kernel

private def box27702_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram45_run0.bind (run row27702Orientation.signs 26 0x32a552a4a274a253a47254b1a2b142b021b0b490529042a792b69083b263a2b150b1b261219021603210a4b892b6618480b39083))).map Grid.toRows)
private def box27702_5_gram45_run32 : Option (Grid 12) := box27702_5_gram45_run32Rows.map Grid.ofRows
private theorem box27702_5_gram45_run32_eq : (box27702_5_gram45_run0.bind (run row27702Orientation.signs 26 0x32a552a4a274a253a47254b1a2b142b021b0b490529042a792b69083b263a2b150b1b261219021603210a4b892b6618480b39083)) = box27702_5_gram45_run32 := by decide +kernel

private theorem box27702_5_gram45_run : box27702_5_gram44_left.bind (run row27702Orientation.signs 58 0x32a552a4a274a253a47254b1a2b142b021b0b490529042a792b69083b263a2b150b1b261219021603210a4b892b6618480b390836083b06284b1b2615261b4902160618461b380b3849381939183b08390836083ba538091645186b963b9a3b852b6a1b598b365b364b391b361b3ba5343b1b031) = box27702_5_gram45_run32 :=
  run_from_eq row27702Orientation.signs 32 26 0x32a552a4a274a253a47254b1a2b142b021b0b490529042a792b69083b263a2b150b1b261219021603210a4b892b6618480b390836083b06284b1b2615261b4902160618461b380b3849381939183b08390836083ba538091645186b963b9a3b852b6a1b598b365b364b391b361b3ba5343b1b031 box27702_5_gram45_run0_eq (box27702_5_gram45_run32_eq)

def box27702_5_gram45 : Tree 12 := .close 58 0x32a552a4a274a253a47254b1a2b142b021b0b490529042a792b69083b263a2b150b1b261219021603210a4b892b6618480b390836083b06284b1b2615261b4902160618461b380b3849381939183b08390836083ba538091645186b963b9a3b852b6a1b598b365b364b391b361b3ba5343b1b031
private theorem box27702_5_gram45_checked : box27702_5_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram45_run (by decide +kernel)

private def box27702_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram44_right.bind (run row27702Orientation.signs 30 0xa274a472a2b1b26142b021b0b490a4b842a761b384939083b263ba53a2b180b1b26121b063b9a4b8a3b8a1b561b598b365b381b361b3ba5353b1b031))).map Grid.toRows)
private def box27702_5_gram46_run0 : Option (Grid 12) := box27702_5_gram46_run0Rows.map Grid.ofRows
private theorem box27702_5_gram46_run0_eq : (box27702_5_gram44_right.bind (run row27702Orientation.signs 30 0xa274a472a2b1b26142b021b0b490a4b842a761b384939083b263ba53a2b180b1b26121b063b9a4b8a3b8a1b561b598b365b381b361b3ba5353b1b031)) = box27702_5_gram46_run0 := by decide +kernel

private theorem box27702_5_gram46_run : box27702_5_gram44_right.bind (run row27702Orientation.signs 30 0xa274a472a2b1b26142b021b0b490a4b842a761b384939083b263ba53a2b180b1b26121b063b9a4b8a3b8a1b561b598b365b381b361b3ba5353b1b031) = box27702_5_gram46_run0 :=
  box27702_5_gram46_run0_eq

def box27702_5_gram46 : Tree 12 := .close 30 0xa274a472a2b1b26142b021b0b490a4b842a761b384939083b263ba53a2b180b1b26121b063b9a4b8a3b8a1b561b598b365b381b361b3ba5353b1b031
private theorem box27702_5_gram46_checked : box27702_5_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram46_run (by decide +kernel)

def box27702_5_gram44 : Tree 12 := .split 6 0x5341849384b154b143b1b041 3 11 (-115159527048937) box27702_5_gram45 box27702_5_gram46
private theorem box27702_5_gram44_checked : box27702_5_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram44_run box27702_5_gram44_left_eq box27702_5_gram44_right_eq box27702_5_gram45_checked box27702_5_gram46_checked

def box27702_5_gram42 : Tree 12 := .split 8 0x61b3549063b9a3b898b3ba5350b1b031 1 11 (73128982880327) box27702_5_gram43 box27702_5_gram44
private theorem box27702_5_gram42_checked : box27702_5_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram42_run box27702_5_gram42_left_eq box27702_5_gram42_right_eq box27702_5_gram43_checked box27702_5_gram44_checked

private def box27702_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram41_right.bind (run row27702Orientation.signs 32 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5ba8585638163a253ba32613286b185b1a2b182b152b15361b261326121303210a4b8a3b8a1b58163ba32613286b1a2b1b2613261213032106132326121303210ba85613285b184b132612130321081636132326121303210326121b082b68563b26352613261321086b365b361b3849321b063b961b598b365b353b143b1b031))).map Grid.toRows)
private def box27702_5_gram47_run0 : Option (Grid 12) := box27702_5_gram47_run0Rows.map Grid.ofRows
private theorem box27702_5_gram47_run0_eq : (box27702_5_gram41_right.bind (run row27702Orientation.signs 32 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5ba8585638163a253ba32613286b185b1a2b182b152b15361b261326121303210a4b8a3b8a1b58163ba32613286b1a2b1b2613261213032106132326121303210ba85613285b184b132612130321081636132326121303210326121b082b68563b26352613261321086b365b361b3849321b063b961b598b365b353b143b1b031)) = box27702_5_gram47_run0 := by decide +kernel

private def box27702_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram47_run0.bind (run row27702Orientation.signs 32 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5ba8585638163a253ba32613286b185b1a2b182b152b15361b261326121303210a4b8a3b8a1b58163ba32613286b1a2b1b2613261213032106132326121303210))).map Grid.toRows)
private def box27702_5_gram47_run32 : Option (Grid 12) := box27702_5_gram47_run32Rows.map Grid.ofRows
private theorem box27702_5_gram47_run32_eq : (box27702_5_gram47_run0.bind (run row27702Orientation.signs 32 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5ba8585638163a253ba32613286b185b1a2b182b152b15361b261326121303210a4b8a3b8a1b58163ba32613286b1a2b1b2613261213032106132326121303210)) = box27702_5_gram47_run32 := by decide +kernel

private def box27702_5_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram47_run32.bind (run row27702Orientation.signs 22 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5))).map Grid.toRows)
private def box27702_5_gram47_run64 : Option (Grid 12) := box27702_5_gram47_run64Rows.map Grid.ofRows
private theorem box27702_5_gram47_run64_eq : (box27702_5_gram47_run32.bind (run row27702Orientation.signs 22 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5)) = box27702_5_gram47_run64 := by decide +kernel

private theorem box27702_5_gram47_run : box27702_5_gram41_right.bind (run row27702Orientation.signs 86 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5ba8585638163a253ba32613286b185b1a2b182b152b15361b261326121303210a4b8a3b8a1b58163ba32613286b1a2b1b2613261213032106132326121303210ba85613285b184b132612130321081636132326121303210326121b082b68563b26352613261321086b365b361b3849321b063b961b598b365b353b143b1b031) = box27702_5_gram47_run64 :=
  run_from_eq row27702Orientation.signs 32 54 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5ba8585638163a253ba32613286b185b1a2b182b152b15361b261326121303210a4b8a3b8a1b58163ba32613286b1a2b1b2613261213032106132326121303210ba85613285b184b132612130321081636132326121303210326121b082b68563b26352613261321086b365b361b3849321b063b961b598b365b353b143b1b031 box27702_5_gram47_run0_eq (run_from_eq row27702Orientation.signs 32 22 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5ba8585638163a253ba32613286b185b1a2b182b152b15361b261326121303210a4b8a3b8a1b58163ba32613286b1a2b1b2613261213032106132326121303210 box27702_5_gram47_run32_eq (box27702_5_gram47_run64_eq))

def box27702_5_gram47 : Tree 12 := .close 86 0xb94242b1b2419241b4212130321042a7a27492b3a47242b1a281b2618261326121303210a4b842a791b6a1b5ba8585638163a253ba32613286b185b1a2b182b152b15361b261326121303210a4b8a3b8a1b58163ba32613286b1a2b1b2613261213032106132326121303210ba85613285b184b132612130321081636132326121303210326121b082b68563b26352613261321086b365b361b3849321b063b961b598b365b353b143b1b031
private theorem box27702_5_gram47_checked : box27702_5_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram47_run (by decide +kernel)

def box27702_5_gram41 : Tree 12 := .split 0 0x0 3 11 (-105065641323251) box27702_5_gram42 box27702_5_gram47
private theorem box27702_5_gram41_checked : box27702_5_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram41_run box27702_5_gram41_left_eq box27702_5_gram41_right_eq box27702_5_gram42_checked box27702_5_gram47_checked

private def box27702_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_5_gram48_run0 : Option (Grid 12) := box27702_5_gram48_run0Rows.map Grid.ofRows
private theorem box27702_5_gram48_run0_eq : (box27702_5_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_5_gram48_run0 := by decide +kernel

private theorem box27702_5_gram48_run : box27702_5_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_5_gram48_run0 :=
  box27702_5_gram48_run0_eq

private def box27702_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram48_run0 0 0 3 11 (-105065641323251) false).map Grid.toRows)
private def box27702_5_gram48_left : Option (Grid 12) := box27702_5_gram48_leftRows.map Grid.ofRows
private theorem box27702_5_gram48_left_eq : splitChild? row27702Orientation.signs box27702_5_gram48_run0 0 0 3 11 (-105065641323251) false = box27702_5_gram48_left := by decide +kernel

private def box27702_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram48_run0 0 0 3 11 (-105065641323251) true).map Grid.toRows)
private def box27702_5_gram48_right : Option (Grid 12) := box27702_5_gram48_rightRows.map Grid.ofRows
private theorem box27702_5_gram48_right_eq : splitChild? row27702Orientation.signs box27702_5_gram48_run0 0 0 3 11 (-105065641323251) true = box27702_5_gram48_right := by decide +kernel

private def box27702_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram48_left.bind (run row27702Orientation.signs 12 0x809152b665b3849386b963b9a9b8a3b898b391b3ba5343b1))).map Grid.toRows)
private def box27702_5_gram49_run0 : Option (Grid 12) := box27702_5_gram49_run0Rows.map Grid.ofRows
private theorem box27702_5_gram49_run0_eq : (box27702_5_gram48_left.bind (run row27702Orientation.signs 12 0x809152b665b3849386b963b9a9b8a3b898b391b3ba5343b1)) = box27702_5_gram49_run0 := by decide +kernel

private theorem box27702_5_gram49_run : box27702_5_gram48_left.bind (run row27702Orientation.signs 12 0x809152b665b3849386b963b9a9b8a3b898b391b3ba5343b1) = box27702_5_gram49_run0 :=
  box27702_5_gram49_run0_eq

private def box27702_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram49_run0 0 0 1 11 (94787154337384) false).map Grid.toRows)
private def box27702_5_gram49_left : Option (Grid 12) := box27702_5_gram49_leftRows.map Grid.ofRows
private theorem box27702_5_gram49_left_eq : splitChild? row27702Orientation.signs box27702_5_gram49_run0 0 0 1 11 (94787154337384) false = box27702_5_gram49_left := by decide +kernel

private def box27702_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram49_run0 0 0 1 11 (94787154337384) true).map Grid.toRows)
private def box27702_5_gram49_right : Option (Grid 12) := box27702_5_gram49_rightRows.map Grid.ofRows
private theorem box27702_5_gram49_right_eq : splitChild? row27702Orientation.signs box27702_5_gram49_run0 0 0 1 11 (94787154337384) true = box27702_5_gram49_right := by decide +kernel

private def box27702_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram49_left.bind (run row27702Orientation.signs 5 0x534152b054b150b1b031))).map Grid.toRows)
private def box27702_5_gram50_run0 : Option (Grid 12) := box27702_5_gram50_run0Rows.map Grid.ofRows
private theorem box27702_5_gram50_run0_eq : (box27702_5_gram49_left.bind (run row27702Orientation.signs 5 0x534152b054b150b1b031)) = box27702_5_gram50_run0 := by decide +kernel

private theorem box27702_5_gram50_run : box27702_5_gram49_left.bind (run row27702Orientation.signs 5 0x534152b054b150b1b031) = box27702_5_gram50_run0 :=
  box27702_5_gram50_run0_eq

private def box27702_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram50_run0 0 0 3 11 (-115159527048937) false).map Grid.toRows)
private def box27702_5_gram50_left : Option (Grid 12) := box27702_5_gram50_leftRows.map Grid.ofRows
private theorem box27702_5_gram50_left_eq : splitChild? row27702Orientation.signs box27702_5_gram50_run0 0 0 3 11 (-115159527048937) false = box27702_5_gram50_left := by decide +kernel

private def box27702_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram50_run0 0 0 3 11 (-115159527048937) true).map Grid.toRows)
private def box27702_5_gram50_right : Option (Grid 12) := box27702_5_gram50_rightRows.map Grid.ofRows
private theorem box27702_5_gram50_right_eq : splitChild? row27702Orientation.signs box27702_5_gram50_run0 0 0 3 11 (-115159527048937) true = box27702_5_gram50_right := by decide +kernel

private def box27702_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram50_left.bind (run row27702Orientation.signs 23 0xb42042a7b263a253526121603250a4b8a3b852b6618465b364b361b3b49384936083ba5360b243b180b150b1b031))).map Grid.toRows)
private def box27702_5_gram51_run0 : Option (Grid 12) := box27702_5_gram51_run0Rows.map Grid.ofRows
private theorem box27702_5_gram51_run0_eq : (box27702_5_gram50_left.bind (run row27702Orientation.signs 23 0xb42042a7b263a253526121603250a4b8a3b852b6618465b364b361b3b49384936083ba5360b243b180b150b1b031)) = box27702_5_gram51_run0 := by decide +kernel

private theorem box27702_5_gram51_run : box27702_5_gram50_left.bind (run row27702Orientation.signs 23 0xb42042a7b263a253526121603250a4b8a3b852b6618465b364b361b3b49384936083ba5360b243b180b150b1b031) = box27702_5_gram51_run0 :=
  box27702_5_gram51_run0_eq

def box27702_5_gram51 : Tree 12 := .close 23 0xb42042a7b263a253526121603250a4b8a3b852b6618465b364b361b3b49384936083ba5360b243b180b150b1b031
private theorem box27702_5_gram51_checked : box27702_5_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram51_run (by decide +kernel)

private def box27702_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram50_right.bind (run row27702Orientation.signs 32 0x42a7a253a2b142b0529021903210a4b892b6b263b062b261b49021902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b391b361b380b3ba53))).map Grid.toRows)
private def box27702_5_gram52_run0 : Option (Grid 12) := box27702_5_gram52_run0Rows.map Grid.ofRows
private theorem box27702_5_gram52_run0_eq : (box27702_5_gram50_right.bind (run row27702Orientation.signs 32 0x42a7a253a2b142b0529021903210a4b892b6b263b062b261b49021902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b391b361b380b3ba53)) = box27702_5_gram52_run0 := by decide +kernel

private def box27702_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram52_run0.bind (run row27702Orientation.signs 4 0x42a7a253a2b142b0))).map Grid.toRows)
private def box27702_5_gram52_run32 : Option (Grid 12) := box27702_5_gram52_run32Rows.map Grid.ofRows
private theorem box27702_5_gram52_run32_eq : (box27702_5_gram52_run0.bind (run row27702Orientation.signs 4 0x42a7a253a2b142b0)) = box27702_5_gram52_run32 := by decide +kernel

private theorem box27702_5_gram52_run : box27702_5_gram50_right.bind (run row27702Orientation.signs 36 0x42a7a253a2b142b0529021903210a4b892b6b263b062b261b49021902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b391b361b380b3ba53) = box27702_5_gram52_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0x42a7a253a2b142b0529021903210a4b892b6b263b062b261b49021902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b391b361b380b3ba53 box27702_5_gram52_run0_eq (box27702_5_gram52_run32_eq)

def box27702_5_gram52 : Tree 12 := .close 36 0x42a7a253a2b142b0529021903210a4b892b6b263b062b261b49021902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b391b361b380b3ba53
private theorem box27702_5_gram52_checked : box27702_5_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram52_run (by decide +kernel)

def box27702_5_gram50 : Tree 12 := .split 5 0x534152b054b150b1b031 3 11 (-115159527048937) box27702_5_gram51 box27702_5_gram52
private theorem box27702_5_gram50_checked : box27702_5_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram50_run box27702_5_gram50_left_eq box27702_5_gram50_right_eq box27702_5_gram51_checked box27702_5_gram52_checked

private def box27702_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram49_right.bind (run row27702Orientation.signs 32 0x32a5a274a253a472a291a98142b032b052902190a4b892b69083b263a953b2615341403195b054b052b0b4902160325091405210a1b580b4618464b391b361b384939083608360b243b180b150b140b1b041b031))).map Grid.toRows)
private def box27702_5_gram53_run0 : Option (Grid 12) := box27702_5_gram53_run0Rows.map Grid.ofRows
private theorem box27702_5_gram53_run0_eq : (box27702_5_gram49_right.bind (run row27702Orientation.signs 32 0x32a5a274a253a472a291a98142b032b052902190a4b892b69083b263a953b2615341403195b054b052b0b4902160325091405210a1b580b4618464b391b361b384939083608360b243b180b150b140b1b041b031)) = box27702_5_gram53_run0 := by decide +kernel

private def box27702_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram53_run0.bind (run row27702Orientation.signs 10 0x32a5a274a253a472a291a98142b032b052902190))).map Grid.toRows)
private def box27702_5_gram53_run32 : Option (Grid 12) := box27702_5_gram53_run32Rows.map Grid.ofRows
private theorem box27702_5_gram53_run32_eq : (box27702_5_gram53_run0.bind (run row27702Orientation.signs 10 0x32a5a274a253a472a291a98142b032b052902190)) = box27702_5_gram53_run32 := by decide +kernel

private theorem box27702_5_gram53_run : box27702_5_gram49_right.bind (run row27702Orientation.signs 42 0x32a5a274a253a472a291a98142b032b052902190a4b892b69083b263a953b2615341403195b054b052b0b4902160325091405210a1b580b4618464b391b361b384939083608360b243b180b150b140b1b041b031) = box27702_5_gram53_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0x32a5a274a253a472a291a98142b032b052902190a4b892b69083b263a953b2615341403195b054b052b0b4902160325091405210a1b580b4618464b391b361b384939083608360b243b180b150b140b1b041b031 box27702_5_gram53_run0_eq (box27702_5_gram53_run32_eq)

def box27702_5_gram53 : Tree 12 := .close 42 0x32a5a274a253a472a291a98142b032b052902190a4b892b69083b263a953b2615341403195b054b052b0b4902160325091405210a1b580b4618464b391b361b384939083608360b243b180b150b140b1b041b031
private theorem box27702_5_gram53_checked : box27702_5_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram53_run (by decide +kernel)

def box27702_5_gram49 : Tree 12 := .split 12 0x809152b665b3849386b963b9a9b8a3b898b391b3ba5343b1 1 11 (94787154337384) box27702_5_gram50 box27702_5_gram53
private theorem box27702_5_gram49_checked : box27702_5_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram49_run box27702_5_gram49_left_eq box27702_5_gram49_right_eq box27702_5_gram50_checked box27702_5_gram53_checked

private def box27702_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram48_right.bind (run row27702Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27702_5_gram54_run0 : Option (Grid 12) := box27702_5_gram54_run0Rows.map Grid.ofRows
private theorem box27702_5_gram54_run0_eq : (box27702_5_gram48_right.bind (run row27702Orientation.signs 2 0x63b998b3)) = box27702_5_gram54_run0 := by decide +kernel

private theorem box27702_5_gram54_run : box27702_5_gram48_right.bind (run row27702Orientation.signs 2 0x63b998b3) = box27702_5_gram54_run0 :=
  box27702_5_gram54_run0_eq

private def box27702_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram54_run0 0 0 1 11 (94787154337384) false).map Grid.toRows)
private def box27702_5_gram54_left : Option (Grid 12) := box27702_5_gram54_leftRows.map Grid.ofRows
private theorem box27702_5_gram54_left_eq : splitChild? row27702Orientation.signs box27702_5_gram54_run0 0 0 1 11 (94787154337384) false = box27702_5_gram54_left := by decide +kernel

private def box27702_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram54_run0 0 0 1 11 (94787154337384) true).map Grid.toRows)
private def box27702_5_gram54_right : Option (Grid 12) := box27702_5_gram54_rightRows.map Grid.ofRows
private theorem box27702_5_gram54_right_eq : splitChild? row27702Orientation.signs box27702_5_gram54_run0 0 0 1 11 (94787154337384) true = box27702_5_gram54_right := by decide +kernel

private def box27702_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram54_left.bind (run row27702Orientation.signs 15 0xb263321021b0b2633210a9b8ba85856321b09140a6b561b565b353b1b031))).map Grid.toRows)
private def box27702_5_gram55_run0 : Option (Grid 12) := box27702_5_gram55_run0Rows.map Grid.ofRows
private theorem box27702_5_gram55_run0_eq : (box27702_5_gram54_left.bind (run row27702Orientation.signs 15 0xb263321021b0b2633210a9b8ba85856321b09140a6b561b565b353b1b031)) = box27702_5_gram55_run0 := by decide +kernel

private theorem box27702_5_gram55_run : box27702_5_gram54_left.bind (run row27702Orientation.signs 15 0xb263321021b0b2633210a9b8ba85856321b09140a6b561b565b353b1b031) = box27702_5_gram55_run0 :=
  box27702_5_gram55_run0_eq

private def box27702_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram55_run0 0 0 3 11 (-94971755597565) false).map Grid.toRows)
private def box27702_5_gram55_left : Option (Grid 12) := box27702_5_gram55_leftRows.map Grid.ofRows
private theorem box27702_5_gram55_left_eq : splitChild? row27702Orientation.signs box27702_5_gram55_run0 0 0 3 11 (-94971755597565) false = box27702_5_gram55_left := by decide +kernel

private def box27702_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram55_run0 0 0 3 11 (-94971755597565) true).map Grid.toRows)
private def box27702_5_gram55_right : Option (Grid 12) := box27702_5_gram55_rightRows.map Grid.ofRows
private theorem box27702_5_gram55_right_eq : splitChild? row27702Orientation.signs box27702_5_gram55_run0 0 0 3 11 (-94971755597565) true = box27702_5_gram55_right := by decide +kernel

private def box27702_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram55_left.bind (run row27702Orientation.signs 30 0xa274a472a2b142b021b0b240a4b842a7ba8584938563a263a653a2b1321086b963b9a4b8a3b8a1b5ba8598b385b365b38493ba5353b143b1b03121b0))).map Grid.toRows)
private def box27702_5_gram56_run0 : Option (Grid 12) := box27702_5_gram56_run0Rows.map Grid.ofRows
private theorem box27702_5_gram56_run0_eq : (box27702_5_gram55_left.bind (run row27702Orientation.signs 30 0xa274a472a2b142b021b0b240a4b842a7ba8584938563a263a653a2b1321086b963b9a4b8a3b8a1b5ba8598b385b365b38493ba5353b143b1b03121b0)) = box27702_5_gram56_run0 := by decide +kernel

private theorem box27702_5_gram56_run : box27702_5_gram55_left.bind (run row27702Orientation.signs 30 0xa274a472a2b142b021b0b240a4b842a7ba8584938563a263a653a2b1321086b963b9a4b8a3b8a1b5ba8598b385b365b38493ba5353b143b1b03121b0) = box27702_5_gram56_run0 :=
  box27702_5_gram56_run0_eq

def box27702_5_gram56 : Tree 12 := .close 30 0xa274a472a2b142b021b0b240a4b842a7ba8584938563a263a653a2b1321086b963b9a4b8a3b8a1b5ba8598b385b365b38493ba5353b143b1b03121b0
private theorem box27702_5_gram56_checked : box27702_5_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram55_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram56_run (by decide +kernel)

private def box27702_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram55_right.bind (run row27702Orientation.signs 32 0x92412130321042a792b3b263a47242b1a2818261326121b0a490321086b963b9a9b8a1b5a0b5a095ba85a98598b395b385b3a2b391b381b361b3b2638263ba53905353b132b150b1b03121b0))).map Grid.toRows)
private def box27702_5_gram57_run0 : Option (Grid 12) := box27702_5_gram57_run0Rows.map Grid.ofRows
private theorem box27702_5_gram57_run0_eq : (box27702_5_gram55_right.bind (run row27702Orientation.signs 32 0x92412130321042a792b3b263a47242b1a2818261326121b0a490321086b963b9a9b8a1b5a0b5a095ba85a98598b395b385b3a2b391b381b361b3b2638263ba53905353b132b150b1b03121b0)) = box27702_5_gram57_run0 := by decide +kernel

private def box27702_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram57_run0.bind (run row27702Orientation.signs 6 0x92412130321042a792b3b263))).map Grid.toRows)
private def box27702_5_gram57_run32 : Option (Grid 12) := box27702_5_gram57_run32Rows.map Grid.ofRows
private theorem box27702_5_gram57_run32_eq : (box27702_5_gram57_run0.bind (run row27702Orientation.signs 6 0x92412130321042a792b3b263)) = box27702_5_gram57_run32 := by decide +kernel

private theorem box27702_5_gram57_run : box27702_5_gram55_right.bind (run row27702Orientation.signs 38 0x92412130321042a792b3b263a47242b1a2818261326121b0a490321086b963b9a9b8a1b5a0b5a095ba85a98598b395b385b3a2b391b381b361b3b2638263ba53905353b132b150b1b03121b0) = box27702_5_gram57_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0x92412130321042a792b3b263a47242b1a2818261326121b0a490321086b963b9a9b8a1b5a0b5a095ba85a98598b395b385b3a2b391b381b361b3b2638263ba53905353b132b150b1b03121b0 box27702_5_gram57_run0_eq (box27702_5_gram57_run32_eq)

def box27702_5_gram57 : Tree 12 := .close 38 0x92412130321042a792b3b263a47242b1a2818261326121b0a490321086b963b9a9b8a1b5a0b5a095ba85a98598b395b385b3a2b391b381b361b3b2638263ba53905353b132b150b1b03121b0
private theorem box27702_5_gram57_checked : box27702_5_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram57_run (by decide +kernel)

def box27702_5_gram55 : Tree 12 := .split 15 0xb263321021b0b2633210a9b8ba85856321b09140a6b561b565b353b1b031 3 11 (-94971755597565) box27702_5_gram56 box27702_5_gram57
private theorem box27702_5_gram55_checked : box27702_5_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram54_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram55_run box27702_5_gram55_left_eq box27702_5_gram55_right_eq box27702_5_gram56_checked box27702_5_gram57_checked

private def box27702_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram54_right.bind (run row27702Orientation.signs 9 0x80915341a1b591b384b154b143b1ba81b041))).map Grid.toRows)
private def box27702_5_gram58_run0 : Option (Grid 12) := box27702_5_gram58_run0Rows.map Grid.ofRows
private theorem box27702_5_gram58_run0_eq : (box27702_5_gram54_right.bind (run row27702Orientation.signs 9 0x80915341a1b591b384b154b143b1ba81b041)) = box27702_5_gram58_run0 := by decide +kernel

private theorem box27702_5_gram58_run : box27702_5_gram54_right.bind (run row27702Orientation.signs 9 0x80915341a1b591b384b154b143b1ba81b041) = box27702_5_gram58_run0 :=
  box27702_5_gram58_run0_eq

private def box27702_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram58_run0 0 0 3 11 (-94971755597565) false).map Grid.toRows)
private def box27702_5_gram58_left : Option (Grid 12) := box27702_5_gram58_leftRows.map Grid.ofRows
private theorem box27702_5_gram58_left_eq : splitChild? row27702Orientation.signs box27702_5_gram58_run0 0 0 3 11 (-94971755597565) false = box27702_5_gram58_left := by decide +kernel

private def box27702_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram58_run0 0 0 3 11 (-94971755597565) true).map Grid.toRows)
private def box27702_5_gram58_right : Option (Grid 12) := box27702_5_gram58_rightRows.map Grid.ofRows
private theorem box27702_5_gram58_right_eq : splitChild? row27702Orientation.signs box27702_5_gram58_run0 0 0 3 11 (-94971755597565) true = box27702_5_gram58_right := by decide +kernel

private def box27702_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram58_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b121903210a4b892b6ba858563b263b261b490216091403210618486b365b361b384939083608321b063b998b364b391b380b343b180b1b031))).map Grid.toRows)
private def box27702_5_gram59_run0 : Option (Grid 12) := box27702_5_gram59_run0Rows.map Grid.ofRows
private theorem box27702_5_gram59_run0_eq : (box27702_5_gram58_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b121903210a4b892b6ba858563b263b261b490216091403210618486b365b361b384939083608321b063b998b364b391b380b343b180b1b031)) = box27702_5_gram59_run0 := by decide +kernel

private theorem box27702_5_gram59_run : box27702_5_gram58_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b121903210a4b892b6ba858563b263b261b490216091403210618486b365b361b384939083608321b063b998b364b391b380b343b180b1b031) = box27702_5_gram59_run0 :=
  box27702_5_gram59_run0_eq

def box27702_5_gram59 : Tree 12 := .close 32 0xb42042a7b263a2b121903210a4b892b6ba858563b263b261b490216091403210618486b365b361b384939083608321b063b998b364b391b380b343b180b1b031
private theorem box27702_5_gram59_checked : box27702_5_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram58_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram59_run (by decide +kernel)

private def box27702_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram58_right.bind (run row27702Orientation.signs 32 0x905440b295a2a9729742904254b1a2b152b1924142b021b0b240b420a9b842a7ba8591b38563a2b1b261526121b0a4b891b6ba8586b365b361b384938563b263b26121b086b963b961b598b386b395b365b353b150b1b031))).map Grid.toRows)
private def box27702_5_gram60_run0 : Option (Grid 12) := box27702_5_gram60_run0Rows.map Grid.ofRows
private theorem box27702_5_gram60_run0_eq : (box27702_5_gram58_right.bind (run row27702Orientation.signs 32 0x905440b295a2a9729742904254b1a2b152b1924142b021b0b240b420a9b842a7ba8591b38563a2b1b261526121b0a4b891b6ba8586b365b361b384938563b263b26121b086b963b961b598b386b395b365b353b150b1b031)) = box27702_5_gram60_run0 := by decide +kernel

private def box27702_5_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram60_run0.bind (run row27702Orientation.signs 12 0x905440b295a2a9729742904254b1a2b152b1924142b021b0))).map Grid.toRows)
private def box27702_5_gram60_run32 : Option (Grid 12) := box27702_5_gram60_run32Rows.map Grid.ofRows
private theorem box27702_5_gram60_run32_eq : (box27702_5_gram60_run0.bind (run row27702Orientation.signs 12 0x905440b295a2a9729742904254b1a2b152b1924142b021b0)) = box27702_5_gram60_run32 := by decide +kernel

private theorem box27702_5_gram60_run : box27702_5_gram58_right.bind (run row27702Orientation.signs 44 0x905440b295a2a9729742904254b1a2b152b1924142b021b0b240b420a9b842a7ba8591b38563a2b1b261526121b0a4b891b6ba8586b365b361b384938563b263b26121b086b963b961b598b386b395b365b353b150b1b031) = box27702_5_gram60_run32 :=
  run_from_eq row27702Orientation.signs 32 12 0x905440b295a2a9729742904254b1a2b152b1924142b021b0b240b420a9b842a7ba8591b38563a2b1b261526121b0a4b891b6ba8586b365b361b384938563b263b26121b086b963b961b598b386b395b365b353b150b1b031 box27702_5_gram60_run0_eq (box27702_5_gram60_run32_eq)

def box27702_5_gram60 : Tree 12 := .close 44 0x905440b295a2a9729742904254b1a2b152b1924142b021b0b240b420a9b842a7ba8591b38563a2b1b261526121b0a4b891b6ba8586b365b361b384938563b263b26121b086b963b961b598b386b395b365b353b150b1b031
private theorem box27702_5_gram60_checked : box27702_5_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram58_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram60_run (by decide +kernel)

def box27702_5_gram58 : Tree 12 := .split 9 0x80915341a1b591b384b154b143b1ba81b041 3 11 (-94971755597565) box27702_5_gram59 box27702_5_gram60
private theorem box27702_5_gram58_checked : box27702_5_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram54_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram58_run box27702_5_gram58_left_eq box27702_5_gram58_right_eq box27702_5_gram59_checked box27702_5_gram60_checked

def box27702_5_gram54 : Tree 12 := .split 2 0x63b998b3 1 11 (94787154337384) box27702_5_gram55 box27702_5_gram58
private theorem box27702_5_gram54_checked : box27702_5_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram54_run box27702_5_gram54_left_eq box27702_5_gram54_right_eq box27702_5_gram55_checked box27702_5_gram58_checked

def box27702_5_gram48 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-105065641323251) box27702_5_gram49 box27702_5_gram54
private theorem box27702_5_gram48_checked : box27702_5_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram48_run box27702_5_gram48_left_eq box27702_5_gram48_right_eq box27702_5_gram49_checked box27702_5_gram54_checked

def box27702_5_gram40 : Tree 12 := .split 3 0xa3b8a1b5ba53 1 11 (83958068608856) box27702_5_gram41 box27702_5_gram48
private theorem box27702_5_gram40_checked : box27702_5_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram40_run box27702_5_gram40_left_eq box27702_5_gram40_right_eq box27702_5_gram41_checked box27702_5_gram48_checked

private def box27702_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram39_right.bind (run row27702Orientation.signs 7 0x63b9b38686b963b9b38698b363b9))).map Grid.toRows)
private def box27702_5_gram61_run0 : Option (Grid 12) := box27702_5_gram61_run0Rows.map Grid.ofRows
private theorem box27702_5_gram61_run0_eq : (box27702_5_gram39_right.bind (run row27702Orientation.signs 7 0x63b9b38686b963b9b38698b363b9)) = box27702_5_gram61_run0 := by decide +kernel

private theorem box27702_5_gram61_run : box27702_5_gram39_right.bind (run row27702Orientation.signs 7 0x63b9b38686b963b9b38698b363b9) = box27702_5_gram61_run0 :=
  box27702_5_gram61_run0_eq

private def box27702_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram61_run0 0 0 1 11 (83958068608856) false).map Grid.toRows)
private def box27702_5_gram61_left : Option (Grid 12) := box27702_5_gram61_leftRows.map Grid.ofRows
private theorem box27702_5_gram61_left_eq : splitChild? row27702Orientation.signs box27702_5_gram61_run0 0 0 1 11 (83958068608856) false = box27702_5_gram61_left := by decide +kernel

private def box27702_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram61_run0 0 0 1 11 (83958068608856) true).map Grid.toRows)
private def box27702_5_gram61_right : Option (Grid 12) := box27702_5_gram61_rightRows.map Grid.ofRows
private theorem box27702_5_gram61_right_eq : splitChild? row27702Orientation.signs box27702_5_gram61_run0 0 0 1 11 (83958068608856) true = box27702_5_gram61_right := by decide +kernel

private def box27702_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram61_left.bind (run row27702Orientation.signs 32 0x913232b1b26192312130321092b691b291326132b26132612130321092b6613232b1b26121303210613232612130321061b832b6b26381632130321032b661b321b0b21061b565b3b031))).map Grid.toRows)
private def box27702_5_gram62_run0 : Option (Grid 12) := box27702_5_gram62_run0Rows.map Grid.ofRows
private theorem box27702_5_gram62_run0_eq : (box27702_5_gram61_left.bind (run row27702Orientation.signs 32 0x913232b1b26192312130321092b691b291326132b26132612130321092b6613232b1b26121303210613232612130321061b832b6b26381632130321032b661b321b0b21061b565b3b031)) = box27702_5_gram62_run0 := by decide +kernel

private def box27702_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram62_run0.bind (run row27702Orientation.signs 5 0x913232b1b26192312130))).map Grid.toRows)
private def box27702_5_gram62_run32 : Option (Grid 12) := box27702_5_gram62_run32Rows.map Grid.ofRows
private theorem box27702_5_gram62_run32_eq : (box27702_5_gram62_run0.bind (run row27702Orientation.signs 5 0x913232b1b26192312130)) = box27702_5_gram62_run32 := by decide +kernel

private theorem box27702_5_gram62_run : box27702_5_gram61_left.bind (run row27702Orientation.signs 37 0x913232b1b26192312130321092b691b291326132b26132612130321092b6613232b1b26121303210613232612130321061b832b6b26381632130321032b661b321b0b21061b565b3b031) = box27702_5_gram62_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0x913232b1b26192312130321092b691b291326132b26132612130321092b6613232b1b26121303210613232612130321061b832b6b26381632130321032b661b321b0b21061b565b3b031 box27702_5_gram62_run0_eq (box27702_5_gram62_run32_eq)

def box27702_5_gram62 : Tree 12 := .close 37 0x913232b1b26192312130321092b691b291326132b26132612130321092b6613232b1b26121303210613232612130321061b832b6b26381632130321032b661b321b0b21061b565b3b031
private theorem box27702_5_gram62_checked : box27702_5_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram62_run (by decide +kernel)

private def box27702_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram61_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041))).map Grid.toRows)
private def box27702_5_gram63_run0 : Option (Grid 12) := box27702_5_gram63_run0Rows.map Grid.ofRows
private theorem box27702_5_gram63_run0_eq : (box27702_5_gram61_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041)) = box27702_5_gram63_run0 := by decide +kernel

private theorem box27702_5_gram63_run : box27702_5_gram61_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041) = box27702_5_gram63_run0 :=
  box27702_5_gram63_run0_eq

private def box27702_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram63_run0 0 0 3 11 (-66257919138436) false).map Grid.toRows)
private def box27702_5_gram63_left : Option (Grid 12) := box27702_5_gram63_leftRows.map Grid.ofRows
private theorem box27702_5_gram63_left_eq : splitChild? row27702Orientation.signs box27702_5_gram63_run0 0 0 3 11 (-66257919138436) false = box27702_5_gram63_left := by decide +kernel

private def box27702_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram63_run0 0 0 3 11 (-66257919138436) true).map Grid.toRows)
private def box27702_5_gram63_right : Option (Grid 12) := box27702_5_gram63_rightRows.map Grid.ofRows
private theorem box27702_5_gram63_right_eq : splitChild? row27702Orientation.signs box27702_5_gram63_run0 0 0 3 11 (-66257919138436) true = box27702_5_gram63_right := by decide +kernel

private def box27702_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram63_left.bind (run row27702Orientation.signs 32 0x42a765b3b26352638163a4726132a2815361826132612130321042a765b381636132a2815361826132612130321065b361325361326121303210613232612130321061323261213032106132326121303210613242b13261213032106132a2b1ba81326121303210b2638163326121303210326121b086b361b38563b263526163b9a3b861b882b661b598b365b353b1b031))).map Grid.toRows)
private def box27702_5_gram64_run0 : Option (Grid 12) := box27702_5_gram64_run0Rows.map Grid.ofRows
private theorem box27702_5_gram64_run0_eq : (box27702_5_gram63_left.bind (run row27702Orientation.signs 32 0x42a765b3b26352638163a4726132a2815361826132612130321042a765b381636132a2815361826132612130321065b361325361326121303210613232612130321061323261213032106132326121303210613242b13261213032106132a2b1ba81326121303210b2638163326121303210326121b086b361b38563b263526163b9a3b861b882b661b598b365b353b1b031)) = box27702_5_gram64_run0 := by decide +kernel

private def box27702_5_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram64_run0.bind (run row27702Orientation.signs 32 0x42a765b3b26352638163a4726132a2815361826132612130321042a765b381636132a2815361826132612130321065b361325361326121303210613232612130321061323261213032106132326121303210))).map Grid.toRows)
private def box27702_5_gram64_run32 : Option (Grid 12) := box27702_5_gram64_run32Rows.map Grid.ofRows
private theorem box27702_5_gram64_run32_eq : (box27702_5_gram64_run0.bind (run row27702Orientation.signs 32 0x42a765b3b26352638163a4726132a2815361826132612130321042a765b381636132a2815361826132612130321065b361325361326121303210613232612130321061323261213032106132326121303210)) = box27702_5_gram64_run32 := by decide +kernel

private def box27702_5_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram64_run32.bind (run row27702Orientation.signs 9 0x42a765b3b26352638163a4726132a2815361))).map Grid.toRows)
private def box27702_5_gram64_run64 : Option (Grid 12) := box27702_5_gram64_run64Rows.map Grid.ofRows
private theorem box27702_5_gram64_run64_eq : (box27702_5_gram64_run32.bind (run row27702Orientation.signs 9 0x42a765b3b26352638163a4726132a2815361)) = box27702_5_gram64_run64 := by decide +kernel

private theorem box27702_5_gram64_run : box27702_5_gram63_left.bind (run row27702Orientation.signs 73 0x42a765b3b26352638163a4726132a2815361826132612130321042a765b381636132a2815361826132612130321065b361325361326121303210613232612130321061323261213032106132326121303210613242b13261213032106132a2b1ba81326121303210b2638163326121303210326121b086b361b38563b263526163b9a3b861b882b661b598b365b353b1b031) = box27702_5_gram64_run64 :=
  run_from_eq row27702Orientation.signs 32 41 0x42a765b3b26352638163a4726132a2815361826132612130321042a765b381636132a2815361826132612130321065b361325361326121303210613232612130321061323261213032106132326121303210613242b13261213032106132a2b1ba81326121303210b2638163326121303210326121b086b361b38563b263526163b9a3b861b882b661b598b365b353b1b031 box27702_5_gram64_run0_eq (run_from_eq row27702Orientation.signs 32 9 0x42a765b3b26352638163a4726132a2815361826132612130321042a765b381636132a2815361826132612130321065b361325361326121303210613232612130321061323261213032106132326121303210 box27702_5_gram64_run32_eq (box27702_5_gram64_run64_eq))

private def box27702_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram64_run64 0 0 1 11 (94787154337384) false).map Grid.toRows)
private def box27702_5_gram64_left : Option (Grid 12) := box27702_5_gram64_leftRows.map Grid.ofRows
private theorem box27702_5_gram64_left_eq : splitChild? row27702Orientation.signs box27702_5_gram64_run64 0 0 1 11 (94787154337384) false = box27702_5_gram64_left := by decide +kernel

private def box27702_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram64_run64 0 0 1 11 (94787154337384) true).map Grid.toRows)
private def box27702_5_gram64_right : Option (Grid 12) := box27702_5_gram64_rightRows.map Grid.ofRows
private theorem box27702_5_gram64_right_eq : splitChild? row27702Orientation.signs box27702_5_gram64_run64 0 0 1 11 (94787154337384) true = box27702_5_gram64_right := by decide +kernel

private def box27702_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram64_left.bind (run row27702Orientation.signs 32 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a0b5ba8561b385638163905343b2a082a472ba326132803285b153b143b142b132b180b150b1a2818261b031502121303210))).map Grid.toRows)
private def box27702_5_gram65_run0 : Option (Grid 12) := box27702_5_gram65_run0Rows.map Grid.ofRows
private theorem box27702_5_gram65_run0_eq : (box27702_5_gram64_left.bind (run row27702Orientation.signs 32 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a0b5ba8561b385638163905343b2a082a472ba326132803285b153b143b142b132b180b150b1a2818261b031502121303210)) = box27702_5_gram65_run0 := by decide +kernel

private def box27702_5_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram65_run0.bind (run row27702Orientation.signs 5 0xa274a472a28182614231))).map Grid.toRows)
private def box27702_5_gram65_run32 : Option (Grid 12) := box27702_5_gram65_run32Rows.map Grid.ofRows
private theorem box27702_5_gram65_run32_eq : (box27702_5_gram65_run0.bind (run row27702Orientation.signs 5 0xa274a472a28182614231)) = box27702_5_gram65_run32 := by decide +kernel

private theorem box27702_5_gram65_run : box27702_5_gram64_left.bind (run row27702Orientation.signs 37 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a0b5ba8561b385638163905343b2a082a472ba326132803285b153b143b142b132b180b150b1a2818261b031502121303210) = box27702_5_gram65_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a0b5ba8561b385638163905343b2a082a472ba326132803285b153b143b142b132b180b150b1a2818261b031502121303210 box27702_5_gram65_run0_eq (box27702_5_gram65_run32_eq)

def box27702_5_gram65 : Tree 12 := .close 37 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a0b5ba8561b385638163905343b2a082a472ba326132803285b153b143b142b132b180b150b1a2818261b031502121303210
private theorem box27702_5_gram65_checked : box27702_5_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram65_run (by decide +kernel)

private def box27702_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram64_right.bind (run row27702Orientation.signs 12 0xb21021a8a1b5a281ba2121303210a1b582b1ba813261b031))).map Grid.toRows)
private def box27702_5_gram66_run0 : Option (Grid 12) := box27702_5_gram66_run0Rows.map Grid.ofRows
private theorem box27702_5_gram66_run0_eq : (box27702_5_gram64_right.bind (run row27702Orientation.signs 12 0xb21021a8a1b5a281ba2121303210a1b582b1ba813261b031)) = box27702_5_gram66_run0 := by decide +kernel

private theorem box27702_5_gram66_run : box27702_5_gram64_right.bind (run row27702Orientation.signs 12 0xb21021a8a1b5a281ba2121303210a1b582b1ba813261b031) = box27702_5_gram66_run0 :=
  box27702_5_gram66_run0_eq

def box27702_5_gram66 : Tree 12 := .close 12 0xb21021a8a1b5a281ba2121303210a1b582b1ba813261b031
private theorem box27702_5_gram66_checked : box27702_5_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram66_run (by decide +kernel)

def box27702_5_gram64 : Tree 12 := .split 73 0x42a765b3b26352638163a4726132a2815361826132612130321042a765b381636132a2815361826132612130321065b361325361326121303210613232612130321061323261213032106132326121303210613242b13261213032106132a2b1ba81326121303210b2638163326121303210326121b086b361b38563b263526163b9a3b861b882b661b598b365b353b1b031 1 11 (94787154337384) box27702_5_gram65 box27702_5_gram66
private theorem box27702_5_gram64_checked : box27702_5_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram63_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram64_run box27702_5_gram64_left_eq box27702_5_gram64_right_eq box27702_5_gram65_checked box27702_5_gram66_checked

private def box27702_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram63_right.bind (run row27702Orientation.signs 32 0x32a5a2959265a27495b365b3a4b35263ba53a382a472ba81a281428153618261326142312130321086b952a9a9b8a3b861b892b632b6b386a1b5a295ba85926598b361b321b384938563b26352638163326152b021b0b210521086b943b9a9b863b861b8b38661b598b386b365b353b143b150b1b031))).map Grid.toRows)
private def box27702_5_gram67_run0 : Option (Grid 12) := box27702_5_gram67_run0Rows.map Grid.ofRows
private theorem box27702_5_gram67_run0_eq : (box27702_5_gram63_right.bind (run row27702Orientation.signs 32 0x32a5a2959265a27495b365b3a4b35263ba53a382a472ba81a281428153618261326142312130321086b952a9a9b8a3b861b892b632b6b386a1b5a295ba85926598b361b321b384938563b26352638163326152b021b0b210521086b943b9a9b863b861b8b38661b598b386b365b353b143b150b1b031)) = box27702_5_gram67_run0 := by decide +kernel

private def box27702_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram67_run0.bind (run row27702Orientation.signs 27 0x32a5a2959265a27495b365b3a4b35263ba53a382a472ba81a281428153618261326142312130321086b952a9a9b8a3b861b892b632b6))).map Grid.toRows)
private def box27702_5_gram67_run32 : Option (Grid 12) := box27702_5_gram67_run32Rows.map Grid.ofRows
private theorem box27702_5_gram67_run32_eq : (box27702_5_gram67_run0.bind (run row27702Orientation.signs 27 0x32a5a2959265a27495b365b3a4b35263ba53a382a472ba81a281428153618261326142312130321086b952a9a9b8a3b861b892b632b6)) = box27702_5_gram67_run32 := by decide +kernel

private theorem box27702_5_gram67_run : box27702_5_gram63_right.bind (run row27702Orientation.signs 59 0x32a5a2959265a27495b365b3a4b35263ba53a382a472ba81a281428153618261326142312130321086b952a9a9b8a3b861b892b632b6b386a1b5a295ba85926598b361b321b384938563b26352638163326152b021b0b210521086b943b9a9b863b861b8b38661b598b386b365b353b143b150b1b031) = box27702_5_gram67_run32 :=
  run_from_eq row27702Orientation.signs 32 27 0x32a5a2959265a27495b365b3a4b35263ba53a382a472ba81a281428153618261326142312130321086b952a9a9b8a3b861b892b632b6b386a1b5a295ba85926598b361b321b384938563b26352638163326152b021b0b210521086b943b9a9b863b861b8b38661b598b386b365b353b143b150b1b031 box27702_5_gram67_run0_eq (box27702_5_gram67_run32_eq)

def box27702_5_gram67 : Tree 12 := .close 59 0x32a5a2959265a27495b365b3a4b35263ba53a382a472ba81a281428153618261326142312130321086b952a9a9b8a3b861b892b632b6b386a1b5a295ba85926598b361b321b384938563b26352638163326152b021b0b210521086b943b9a9b863b861b8b38661b598b386b365b353b143b150b1b031
private theorem box27702_5_gram67_checked : box27702_5_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram67_run (by decide +kernel)

def box27702_5_gram63 : Tree 12 := .split 6 0x321021b0b031a1b5ba81b041 3 11 (-66257919138436) box27702_5_gram64 box27702_5_gram67
private theorem box27702_5_gram63_checked : box27702_5_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram61_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram63_run box27702_5_gram63_left_eq box27702_5_gram63_right_eq box27702_5_gram64_checked box27702_5_gram67_checked

def box27702_5_gram61 : Tree 12 := .split 7 0x63b9b38686b963b9b38698b363b9 1 11 (83958068608856) box27702_5_gram62 box27702_5_gram63
private theorem box27702_5_gram61_checked : box27702_5_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram61_run box27702_5_gram61_left_eq box27702_5_gram61_right_eq box27702_5_gram62_checked box27702_5_gram63_checked

def box27702_5_gram39 : Tree 12 := .split 1 0xb041 3 11 (-84877869871879) box27702_5_gram40 box27702_5_gram61
theorem box27702_5_gram39_checked : box27702_5_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram39_run box27702_5_gram39_left_eq box27702_5_gram39_right_eq box27702_5_gram40_checked box27702_5_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
