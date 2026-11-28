module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

/-! # Gram checks for row 27702 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_11_gram34_run : box27702_11_gram33_left.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram33_left :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram33_left

private def box27702_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram33_left 0 0 3 11 (-88858824052807) false).map Grid.toRows)
private def box27702_11_gram34_left : Option (Grid 12) := box27702_11_gram34_leftRows.map Grid.ofRows
private theorem box27702_11_gram34_left_eq : splitChild? row27702Orientation.signs box27702_11_gram33_left 0 0 3 11 (-88858824052807) false = box27702_11_gram34_left := by decide +kernel

private def box27702_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram33_left 0 0 3 11 (-88858824052807) true).map Grid.toRows)
private def box27702_11_gram34_right : Option (Grid 12) := box27702_11_gram34_rightRows.map Grid.ofRows
private theorem box27702_11_gram34_right_eq : splitChild? row27702Orientation.signs box27702_11_gram33_left 0 0 3 11 (-88858824052807) true = box27702_11_gram34_right := by decide +kernel

private def box27702_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram34_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_11_gram35_run0 : Option (Grid 12) := box27702_11_gram35_run0Rows.map Grid.ofRows
private theorem box27702_11_gram35_run0_eq : (box27702_11_gram34_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_11_gram35_run0 := by decide +kernel

private theorem box27702_11_gram35_run : box27702_11_gram34_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_11_gram35_run0 :=
  box27702_11_gram35_run0_eq

private def box27702_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram35_run0 0 0 1 11 (45773955197495) false).map Grid.toRows)
private def box27702_11_gram35_left : Option (Grid 12) := box27702_11_gram35_leftRows.map Grid.ofRows
private theorem box27702_11_gram35_left_eq : splitChild? row27702Orientation.signs box27702_11_gram35_run0 0 0 1 11 (45773955197495) false = box27702_11_gram35_left := by decide +kernel

private def box27702_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram35_run0 0 0 1 11 (45773955197495) true).map Grid.toRows)
private def box27702_11_gram35_right : Option (Grid 12) := box27702_11_gram35_rightRows.map Grid.ofRows
private theorem box27702_11_gram35_right_eq : splitChild? row27702Orientation.signs box27702_11_gram35_run0 0 0 1 11 (45773955197495) true = box27702_11_gram35_right := by decide +kernel

private theorem box27702_11_gram36_run : box27702_11_gram35_left.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram35_left :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram35_left

private def box27702_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram35_left 0 0 3 11 (-108752539047624) false).map Grid.toRows)
private def box27702_11_gram36_left : Option (Grid 12) := box27702_11_gram36_leftRows.map Grid.ofRows
private theorem box27702_11_gram36_left_eq : splitChild? row27702Orientation.signs box27702_11_gram35_left 0 0 3 11 (-108752539047624) false = box27702_11_gram36_left := by decide +kernel

private def box27702_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram35_left 0 0 3 11 (-108752539047624) true).map Grid.toRows)
private def box27702_11_gram36_right : Option (Grid 12) := box27702_11_gram36_rightRows.map Grid.ofRows
private theorem box27702_11_gram36_right_eq : splitChild? row27702Orientation.signs box27702_11_gram35_left 0 0 3 11 (-108752539047624) true = box27702_11_gram36_right := by decide +kernel

private def box27702_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram36_left.bind (run row27702Orientation.signs 32 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a28352638163ba53a653b132613286b165b184b182b152b132b1b261b32121303210b7627642613242b132b1b2616431213032103261213061323261213032106132326121b061b38193b2638263b26132106194a4b391b361b321b063b9a3b891b898b364b3ba5343b1b031))).map Grid.toRows)
private def box27702_11_gram37_run0 : Option (Grid 12) := box27702_11_gram37_run0Rows.map Grid.ofRows
private theorem box27702_11_gram37_run0_eq : (box27702_11_gram36_left.bind (run row27702Orientation.signs 32 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a28352638163ba53a653b132613286b165b184b182b152b132b1b261b32121303210b7627642613242b132b1b2616431213032103261213061323261213032106132326121b061b38193b2638263b26132106194a4b391b361b321b063b9a3b891b898b364b3ba5343b1b031)) = box27702_11_gram37_run0 := by decide +kernel

private def box27702_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram37_run0.bind (run row27702Orientation.signs 32 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a28352638163ba53a653b132613286b165b184b182b152b132b1b261b32121303210b7627642613242b132b1))).map Grid.toRows)
private def box27702_11_gram37_run32 : Option (Grid 12) := box27702_11_gram37_run32Rows.map Grid.ofRows
private theorem box27702_11_gram37_run32_eq : (box27702_11_gram37_run0.bind (run row27702Orientation.signs 32 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a28352638163ba53a653b132613286b165b184b182b152b132b1b261b32121303210b7627642613242b132b1)) = box27702_11_gram37_run32 := by decide +kernel

private def box27702_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram37_run32.bind (run row27702Orientation.signs 15 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b1))).map Grid.toRows)
private def box27702_11_gram37_run64 : Option (Grid 12) := box27702_11_gram37_run64Rows.map Grid.ofRows
private theorem box27702_11_gram37_run64_eq : (box27702_11_gram37_run32.bind (run row27702Orientation.signs 15 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b1)) = box27702_11_gram37_run64 := by decide +kernel

private theorem box27702_11_gram37_run : box27702_11_gram36_left.bind (run row27702Orientation.signs 79 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a28352638163ba53a653b132613286b165b184b182b152b132b1b261b32121303210b7627642613242b132b1b2616431213032103261213061323261213032106132326121b061b38193b2638263b26132106194a4b391b361b321b063b9a3b891b898b364b3ba5343b1b031) = box27702_11_gram37_run64 :=
  run_from_eq row27702Orientation.signs 32 47 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a28352638163ba53a653b132613286b165b184b182b152b132b1b261b32121303210b7627642613242b132b1b2616431213032103261213061323261213032106132326121b061b38193b2638263b26132106194a4b391b361b321b063b9a3b891b898b364b3ba5343b1b031 box27702_11_gram37_run0_eq (run_from_eq row27702Orientation.signs 32 15 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a28352638163ba53a653b132613286b165b184b182b152b132b1b261b32121303210b7627642613242b132b1 box27702_11_gram37_run32_eq (box27702_11_gram37_run64_eq))

def box27702_11_gram37 : Tree 12 := .close 79 0x42a7a486a283a673a65373b27382b7427642a63286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a28352638163ba53a653b132613286b165b184b182b152b132b1b261b32121303210b7627642613242b132b1b2616431213032103261213061323261213032106132326121b061b38193b2638263b26132106194a4b391b361b321b063b9a3b891b898b364b3ba5343b1b031
private theorem box27702_11_gram37_checked : box27702_11_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram37_run (by decide +kernel)

private def box27702_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram36_right.bind (run row27702Orientation.signs 17 0x321032b992b6b26321632130321032b661b321b0b21063b9619464b3914343b1b031))).map Grid.toRows)
private def box27702_11_gram38_run0 : Option (Grid 12) := box27702_11_gram38_run0Rows.map Grid.ofRows
private theorem box27702_11_gram38_run0_eq : (box27702_11_gram36_right.bind (run row27702Orientation.signs 17 0x321032b992b6b26321632130321032b661b321b0b21063b9619464b3914343b1b031)) = box27702_11_gram38_run0 := by decide +kernel

private theorem box27702_11_gram38_run : box27702_11_gram36_right.bind (run row27702Orientation.signs 17 0x321032b992b6b26321632130321032b661b321b0b21063b9619464b3914343b1b031) = box27702_11_gram38_run0 :=
  box27702_11_gram38_run0_eq

def box27702_11_gram38 : Tree 12 := .close 17 0x321032b992b6b26321632130321032b661b321b0b21063b9619464b3914343b1b031
private theorem box27702_11_gram38_checked : box27702_11_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram38_run (by decide +kernel)

def box27702_11_gram36 : Tree 12 := .split 0 0x0 3 11 (-108752539047624) box27702_11_gram37 box27702_11_gram38
private theorem box27702_11_gram36_checked : box27702_11_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram36_run box27702_11_gram36_left_eq box27702_11_gram36_right_eq box27702_11_gram37_checked box27702_11_gram38_checked

private def box27702_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram35_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_11_gram39_run0 : Option (Grid 12) := box27702_11_gram39_run0Rows.map Grid.ofRows
private theorem box27702_11_gram39_run0_eq : (box27702_11_gram35_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_11_gram39_run0 := by decide +kernel

private theorem box27702_11_gram39_run : box27702_11_gram35_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_11_gram39_run0 :=
  box27702_11_gram39_run0_eq

private def box27702_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram39_run0 0 0 3 11 (-108752539047624) false).map Grid.toRows)
private def box27702_11_gram39_left : Option (Grid 12) := box27702_11_gram39_leftRows.map Grid.ofRows
private theorem box27702_11_gram39_left_eq : splitChild? row27702Orientation.signs box27702_11_gram39_run0 0 0 3 11 (-108752539047624) false = box27702_11_gram39_left := by decide +kernel

private def box27702_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram39_run0 0 0 3 11 (-108752539047624) true).map Grid.toRows)
private def box27702_11_gram39_right : Option (Grid 12) := box27702_11_gram39_rightRows.map Grid.ofRows
private theorem box27702_11_gram39_right_eq : splitChild? row27702Orientation.signs box27702_11_gram39_run0 0 0 3 11 (-108752539047624) true = box27702_11_gram39_right := by decide +kernel

private def box27702_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram39_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53))).map Grid.toRows)
private def box27702_11_gram40_run0 : Option (Grid 12) := box27702_11_gram40_run0Rows.map Grid.ofRows
private theorem box27702_11_gram40_run0_eq : (box27702_11_gram39_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53)) = box27702_11_gram40_run0 := by decide +kernel

private theorem box27702_11_gram40_run : box27702_11_gram39_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53) = box27702_11_gram40_run0 :=
  box27702_11_gram40_run0_eq

private def box27702_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram40_run0 0 0 1 11 (55912947593693) false).map Grid.toRows)
private def box27702_11_gram40_left : Option (Grid 12) := box27702_11_gram40_leftRows.map Grid.ofRows
private theorem box27702_11_gram40_left_eq : splitChild? row27702Orientation.signs box27702_11_gram40_run0 0 0 1 11 (55912947593693) false = box27702_11_gram40_left := by decide +kernel

private def box27702_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram40_run0 0 0 1 11 (55912947593693) true).map Grid.toRows)
private def box27702_11_gram40_right : Option (Grid 12) := box27702_11_gram40_rightRows.map Grid.ofRows
private theorem box27702_11_gram40_right_eq : splitChild? row27702Orientation.signs box27702_11_gram40_run0 0 0 1 11 (55912947593693) true = box27702_11_gram40_right := by decide +kernel

private def box27702_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram40_left.bind (run row27702Orientation.signs 32 0xa274a253a47253b152b142b1b2613261532121b03210a4b842a7ba85a253613285b152b1b261326121b03210a4b88563526365b184b1b26152b021b061b38193b263b261321061b991b321b091b881b350b1b031))).map Grid.toRows)
private def box27702_11_gram41_run0 : Option (Grid 12) := box27702_11_gram41_run0Rows.map Grid.ofRows
private theorem box27702_11_gram41_run0_eq : (box27702_11_gram40_left.bind (run row27702Orientation.signs 32 0xa274a253a47253b152b142b1b2613261532121b03210a4b842a7ba85a253613285b152b1b261326121b03210a4b88563526365b184b1b26152b021b061b38193b263b261321061b991b321b091b881b350b1b031)) = box27702_11_gram41_run0 := by decide +kernel

private def box27702_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram41_run0.bind (run row27702Orientation.signs 10 0xa274a253a47253b152b142b1b2613261532121b0))).map Grid.toRows)
private def box27702_11_gram41_run32 : Option (Grid 12) := box27702_11_gram41_run32Rows.map Grid.ofRows
private theorem box27702_11_gram41_run32_eq : (box27702_11_gram41_run0.bind (run row27702Orientation.signs 10 0xa274a253a47253b152b142b1b2613261532121b0)) = box27702_11_gram41_run32 := by decide +kernel

private theorem box27702_11_gram41_run : box27702_11_gram40_left.bind (run row27702Orientation.signs 42 0xa274a253a47253b152b142b1b2613261532121b03210a4b842a7ba85a253613285b152b1b261326121b03210a4b88563526365b184b1b26152b021b061b38193b263b261321061b991b321b091b881b350b1b031) = box27702_11_gram41_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0xa274a253a47253b152b142b1b2613261532121b03210a4b842a7ba85a253613285b152b1b261326121b03210a4b88563526365b184b1b26152b021b061b38193b263b261321061b991b321b091b881b350b1b031 box27702_11_gram41_run0_eq (box27702_11_gram41_run32_eq)

def box27702_11_gram41 : Tree 12 := .close 42 0xa274a253a47253b152b142b1b2613261532121b03210a4b842a7ba85a253613285b152b1b261326121b03210a4b88563526365b184b1b26152b021b061b38193b263b261321061b991b321b091b881b350b1b031
private theorem box27702_11_gram41_checked : box27702_11_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram41_run (by decide +kernel)

private def box27702_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram40_right.bind (run row27702Orientation.signs 8 0x321021b09140908380b1b03181b3b041))).map Grid.toRows)
private def box27702_11_gram42_run0 : Option (Grid 12) := box27702_11_gram42_run0Rows.map Grid.ofRows
private theorem box27702_11_gram42_run0_eq : (box27702_11_gram40_right.bind (run row27702Orientation.signs 8 0x321021b09140908380b1b03181b3b041)) = box27702_11_gram42_run0 := by decide +kernel

private theorem box27702_11_gram42_run : box27702_11_gram40_right.bind (run row27702Orientation.signs 8 0x321021b09140908380b1b03181b3b041) = box27702_11_gram42_run0 :=
  box27702_11_gram42_run0_eq

private def box27702_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram42_run0 0 0 3 11 (-118699396545032) false).map Grid.toRows)
private def box27702_11_gram42_left : Option (Grid 12) := box27702_11_gram42_leftRows.map Grid.ofRows
private theorem box27702_11_gram42_left_eq : splitChild? row27702Orientation.signs box27702_11_gram42_run0 0 0 3 11 (-118699396545032) false = box27702_11_gram42_left := by decide +kernel

private def box27702_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram42_run0 0 0 3 11 (-118699396545032) true).map Grid.toRows)
private def box27702_11_gram42_right : Option (Grid 12) := box27702_11_gram42_rightRows.map Grid.ofRows
private theorem box27702_11_gram42_right_eq : splitChild? row27702Orientation.signs box27702_11_gram42_run0 0 0 3 11 (-118699396545032) true = box27702_11_gram42_right := by decide +kernel

private def box27702_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram42_left.bind (run row27702Orientation.signs 32 0x42a7a25352b142b1b26152b021b0a4b861b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549091b898b381b3908380b150b1b031))).map Grid.toRows)
private def box27702_11_gram43_run0 : Option (Grid 12) := box27702_11_gram43_run0Rows.map Grid.ofRows
private theorem box27702_11_gram43_run0_eq : (box27702_11_gram42_left.bind (run row27702Orientation.signs 32 0x42a7a25352b142b1b26152b021b0a4b861b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549091b898b381b3908380b150b1b031)) = box27702_11_gram43_run0 := by decide +kernel

private def box27702_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram43_run0.bind (run row27702Orientation.signs 2 0x42a7a253))).map Grid.toRows)
private def box27702_11_gram43_run32 : Option (Grid 12) := box27702_11_gram43_run32Rows.map Grid.ofRows
private theorem box27702_11_gram43_run32_eq : (box27702_11_gram43_run0.bind (run row27702Orientation.signs 2 0x42a7a253)) = box27702_11_gram43_run32 := by decide +kernel

private theorem box27702_11_gram43_run : box27702_11_gram42_left.bind (run row27702Orientation.signs 34 0x42a7a25352b142b1b26152b021b0a4b861b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549091b898b381b3908380b150b1b031) = box27702_11_gram43_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x42a7a25352b142b1b26152b021b0a4b861b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549091b898b381b3908380b150b1b031 box27702_11_gram43_run0_eq (box27702_11_gram43_run32_eq)

def box27702_11_gram43 : Tree 12 := .close 34 0x42a7a25352b142b1b26152b021b0a4b861b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549091b898b381b3908380b150b1b031
private theorem box27702_11_gram43_checked : box27702_11_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram43_run (by decide +kernel)

private def box27702_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram42_right.bind (run row27702Orientation.signs 28 0xa274a253a472a2b152b142b1b261326152b021b0321042a7a1b5a4b3a2b361b3ba5353b14391b26121b0531061b991b361b343b150b1b031))).map Grid.toRows)
private def box27702_11_gram44_run0 : Option (Grid 12) := box27702_11_gram44_run0Rows.map Grid.ofRows
private theorem box27702_11_gram44_run0_eq : (box27702_11_gram42_right.bind (run row27702Orientation.signs 28 0xa274a253a472a2b152b142b1b261326152b021b0321042a7a1b5a4b3a2b361b3ba5353b14391b26121b0531061b991b361b343b150b1b031)) = box27702_11_gram44_run0 := by decide +kernel

private theorem box27702_11_gram44_run : box27702_11_gram42_right.bind (run row27702Orientation.signs 28 0xa274a253a472a2b152b142b1b261326152b021b0321042a7a1b5a4b3a2b361b3ba5353b14391b26121b0531061b991b361b343b150b1b031) = box27702_11_gram44_run0 :=
  box27702_11_gram44_run0_eq

def box27702_11_gram44 : Tree 12 := .close 28 0xa274a253a472a2b152b142b1b261326152b021b0321042a7a1b5a4b3a2b361b3ba5353b14391b26121b0531061b991b361b343b150b1b031
private theorem box27702_11_gram44_checked : box27702_11_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram44_run (by decide +kernel)

def box27702_11_gram42 : Tree 12 := .split 8 0x321021b09140908380b1b03181b3b041 3 11 (-118699396545032) box27702_11_gram43 box27702_11_gram44
private theorem box27702_11_gram42_checked : box27702_11_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram42_run box27702_11_gram42_left_eq box27702_11_gram42_right_eq box27702_11_gram43_checked box27702_11_gram44_checked

def box27702_11_gram40 : Tree 12 := .split 5 0x61b363b9a3b898b3ba53 1 11 (55912947593693) box27702_11_gram41 box27702_11_gram42
private theorem box27702_11_gram40_checked : box27702_11_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram40_run box27702_11_gram40_left_eq box27702_11_gram40_right_eq box27702_11_gram41_checked box27702_11_gram42_checked

private def box27702_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram39_right.bind (run row27702Orientation.signs 32 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b321532150212130321063b9a4b8a3b8ba8561b385638163ba53a253613286b185b165b184b152b1b2613261b321532121303210a29592838163613286b182b152b1b261326121303210a9b86132326121303210526381636132326152b021b082b661b38563b2633210619486b365b364b391b321b063b991b898b381b343b150b1b031))).map Grid.toRows)
private def box27702_11_gram45_run0 : Option (Grid 12) := box27702_11_gram45_run0Rows.map Grid.ofRows
private theorem box27702_11_gram45_run0_eq : (box27702_11_gram39_right.bind (run row27702Orientation.signs 32 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b321532150212130321063b9a4b8a3b8ba8561b385638163ba53a253613286b185b165b184b152b1b2613261b321532121303210a29592838163613286b182b152b1b261326121303210a9b86132326121303210526381636132326152b021b082b661b38563b2633210619486b365b364b391b321b063b991b898b381b343b150b1b031)) = box27702_11_gram45_run0 := by decide +kernel

private def box27702_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram45_run0.bind (run row27702Orientation.signs 32 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b321532150212130321063b9a4b8a3b8ba8561b385638163ba53a253613286b185b165b184b152b1b2613261b321532121303210a29592838163613286b182b152b1b261))).map Grid.toRows)
private def box27702_11_gram45_run32 : Option (Grid 12) := box27702_11_gram45_run32Rows.map Grid.ofRows
private theorem box27702_11_gram45_run32_eq : (box27702_11_gram45_run0.bind (run row27702Orientation.signs 32 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b321532150212130321063b9a4b8a3b8ba8561b385638163ba53a253613286b185b165b184b152b1b2613261b321532121303210a29592838163613286b182b152b1b261)) = box27702_11_gram45_run32 := by decide +kernel

private def box27702_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram45_run32.bind (run row27702Orientation.signs 32 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b3215321))).map Grid.toRows)
private def box27702_11_gram45_run64 : Option (Grid 12) := box27702_11_gram45_run64Rows.map Grid.ofRows
private theorem box27702_11_gram45_run64_eq : (box27702_11_gram45_run32.bind (run row27702Orientation.signs 32 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b3215321)) = box27702_11_gram45_run64 := by decide +kernel

private def box27702_11_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram45_run64.bind (run row27702Orientation.signs 26 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b321432160215021))).map Grid.toRows)
private def box27702_11_gram45_run96 : Option (Grid 12) := box27702_11_gram45_run96Rows.map Grid.ofRows
private theorem box27702_11_gram45_run96_eq : (box27702_11_gram45_run64.bind (run row27702Orientation.signs 26 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b321432160215021)) = box27702_11_gram45_run96 := by decide +kernel

private theorem box27702_11_gram45_run : box27702_11_gram39_right.bind (run row27702Orientation.signs 122 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b321532150212130321063b9a4b8a3b8ba8561b385638163ba53a253613286b185b165b184b152b1b2613261b321532121303210a29592838163613286b182b152b1b261326121303210a9b86132326121303210526381636132326152b021b082b661b38563b2633210619486b365b364b391b321b063b991b898b381b343b150b1b031) = box27702_11_gram45_run96 :=
  run_from_eq row27702Orientation.signs 32 90 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b321532150212130321063b9a4b8a3b8ba8561b385638163ba53a253613286b185b165b184b152b1b2613261b321532121303210a29592838163613286b182b152b1b261326121303210a9b86132326121303210526381636132326152b021b082b661b38563b2633210619486b365b364b391b321b063b991b898b381b343b150b1b031 box27702_11_gram45_run0_eq (run_from_eq row27702Orientation.signs 32 58 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b321532150212130321063b9a4b8a3b8ba8561b385638163ba53a253613286b185b165b184b152b1b2613261b321532121303210a29592838163613286b182b152b1b261 box27702_11_gram45_run32_eq (run_from_eq row27702Orientation.signs 32 26 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b3215321 box27702_11_gram45_run64_eq (box27702_11_gram45_run96_eq)))

def box27702_11_gram45 : Tree 12 := .close 122 0xa074a054a4b3ba93b493ba53a972a472706297427642603254b153b132619241b43164319231423140315421b32143216021502154902130321063b9a9b8a3b842a791b6a0b5ba8598b395b391b361b390838563a253ba32b1326132b032803286b185b152b142b132b180b1b2618261b321532150212130321063b9a4b8a3b8ba8561b385638163ba53a253613286b185b165b184b152b1b2613261b321532121303210a29592838163613286b182b152b1b261326121303210a9b86132326121303210526381636132326152b021b082b661b38563b2633210619486b365b364b391b321b063b991b898b381b343b150b1b031
private theorem box27702_11_gram45_checked : box27702_11_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram45_run (by decide +kernel)

def box27702_11_gram39 : Tree 12 := .split 1 0xb041 3 11 (-108752539047624) box27702_11_gram40 box27702_11_gram45
private theorem box27702_11_gram39_checked : box27702_11_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram39_run box27702_11_gram39_left_eq box27702_11_gram39_right_eq box27702_11_gram40_checked box27702_11_gram45_checked

def box27702_11_gram35 : Tree 12 := .split 2 0xa3b8ba53 1 11 (45773955197495) box27702_11_gram36 box27702_11_gram39
private theorem box27702_11_gram35_checked : box27702_11_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram35_run box27702_11_gram35_left_eq box27702_11_gram35_right_eq box27702_11_gram36_checked box27702_11_gram39_checked

private def box27702_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram34_right.bind (run row27702Orientation.signs 32 0x321032b992b621b6b263613232b1b231b3212130321063b9b26332b1b321213061203210b26332b1b23121303210b26332b12130321063b9b296b38632b12130321063b992b6b296b38632b121b086b963b992b6b296b386609498b363b992b6b386b21086b9b09498b364b3b031403143b963b8b04343b1))).map Grid.toRows)
private def box27702_11_gram46_run0 : Option (Grid 12) := box27702_11_gram46_run0Rows.map Grid.ofRows
private theorem box27702_11_gram46_run0_eq : (box27702_11_gram34_right.bind (run row27702Orientation.signs 32 0x321032b992b621b6b263613232b1b231b3212130321063b9b26332b1b321213061203210b26332b1b23121303210b26332b12130321063b9b296b38632b12130321063b992b6b296b38632b121b086b963b992b6b296b386609498b363b992b6b386b21086b9b09498b364b3b031403143b963b8b04343b1)) = box27702_11_gram46_run0 := by decide +kernel

private def box27702_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram46_run0.bind (run row27702Orientation.signs 28 0x321032b992b621b6b263613232b1b231b3212130321063b9b26332b1b321213061203210b26332b1b23121303210b26332b12130321063b9))).map Grid.toRows)
private def box27702_11_gram46_run32 : Option (Grid 12) := box27702_11_gram46_run32Rows.map Grid.ofRows
private theorem box27702_11_gram46_run32_eq : (box27702_11_gram46_run0.bind (run row27702Orientation.signs 28 0x321032b992b621b6b263613232b1b231b3212130321063b9b26332b1b321213061203210b26332b1b23121303210b26332b12130321063b9)) = box27702_11_gram46_run32 := by decide +kernel

private theorem box27702_11_gram46_run : box27702_11_gram34_right.bind (run row27702Orientation.signs 60 0x321032b992b621b6b263613232b1b231b3212130321063b9b26332b1b321213061203210b26332b1b23121303210b26332b12130321063b9b296b38632b12130321063b992b6b296b38632b121b086b963b992b6b296b386609498b363b992b6b386b21086b9b09498b364b3b031403143b963b8b04343b1) = box27702_11_gram46_run32 :=
  run_from_eq row27702Orientation.signs 32 28 0x321032b992b621b6b263613232b1b231b3212130321063b9b26332b1b321213061203210b26332b1b23121303210b26332b12130321063b9b296b38632b12130321063b992b6b296b38632b121b086b963b992b6b296b386609498b363b992b6b386b21086b9b09498b364b3b031403143b963b8b04343b1 box27702_11_gram46_run0_eq (box27702_11_gram46_run32_eq)

def box27702_11_gram46 : Tree 12 := .close 60 0x321032b992b621b6b263613232b1b231b3212130321063b9b26332b1b321213061203210b26332b1b23121303210b26332b12130321063b9b296b38632b12130321063b992b6b296b38632b121b086b963b992b6b296b386609498b363b992b6b386b21086b9b09498b364b3b031403143b963b8b04343b1
private theorem box27702_11_gram46_checked : box27702_11_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram46_run (by decide +kernel)

def box27702_11_gram34 : Tree 12 := .split 0 0x0 3 11 (-88858824052807) box27702_11_gram35 box27702_11_gram46
theorem box27702_11_gram34_checked : box27702_11_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram34_run box27702_11_gram34_left_eq box27702_11_gram34_right_eq box27702_11_gram35_checked box27702_11_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
