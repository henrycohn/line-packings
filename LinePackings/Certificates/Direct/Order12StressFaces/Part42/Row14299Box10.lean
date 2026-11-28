module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box14299_10_start : Option (Grid 12) := box14299_10_startRows.map Grid.ofRows
private theorem box14299_10_start_eq : (some (angleStart row14299Pattern row14299Cuts (207851678114774, 208221114021707))) = box14299_10_start := by decide +kernel

private def box14299_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_start.bind (run row14299Orientation.signs 14 0x2130321021303210213032102130321021303210a041403121303210))).map Grid.toRows)
private def box14299_10_gram0_run0 : Option (Grid 12) := box14299_10_gram0_run0Rows.map Grid.ofRows
private theorem box14299_10_gram0_run0_eq : (box14299_10_start.bind (run row14299Orientation.signs 14 0x2130321021303210213032102130321021303210a041403121303210)) = box14299_10_gram0_run0 := by decide +kernel

private theorem box14299_10_gram0_run : box14299_10_start.bind (run row14299Orientation.signs 14 0x2130321021303210213032102130321021303210a041403121303210) = box14299_10_gram0_run0 :=
  box14299_10_gram0_run0_eq

private def box14299_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram0_run0 0 0 3 11 (-97789671360324) false).map Grid.toRows)
private def box14299_10_gram0_left : Option (Grid 12) := box14299_10_gram0_leftRows.map Grid.ofRows
private theorem box14299_10_gram0_left_eq : splitChild? row14299Orientation.signs box14299_10_gram0_run0 0 0 3 11 (-97789671360324) false = box14299_10_gram0_left := by decide +kernel

private def box14299_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram0_run0 0 0 3 11 (-97789671360324) true).map Grid.toRows)
private def box14299_10_gram0_right : Option (Grid 12) := box14299_10_gram0_rightRows.map Grid.ofRows
private theorem box14299_10_gram0_right_eq : splitChild? row14299Orientation.signs box14299_10_gram0_run0 0 0 3 11 (-97789671360324) true = box14299_10_gram0_right := by decide +kernel

private def box14299_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram0_left.bind (run row14299Orientation.signs 32 0x5398a19487b39173b073807343a14031b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b073403198b0b390b07343a1b3904310a19487b397839173b073403198b0b390b073b39043109783b073b390b073403198b0b390b07343a1b390b073b390b097b093b073))).map Grid.toRows)
private def box14299_10_gram1_run0 : Option (Grid 12) := box14299_10_gram1_run0Rows.map Grid.ofRows
private theorem box14299_10_gram1_run0_eq : (box14299_10_gram0_left.bind (run row14299Orientation.signs 32 0x5398a19487b39173b073807343a14031b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b073403198b0b390b07343a1b3904310a19487b397839173b073403198b0b390b073b39043109783b073b390b073403198b0b390b07343a1b390b073b390b097b093b073)) = box14299_10_gram1_run0 := by decide +kernel

private def box14299_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram1_run0.bind (run row14299Orientation.signs 32 0x5398a19487b39173b073807343a14031b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b0734031))).map Grid.toRows)
private def box14299_10_gram1_run32 : Option (Grid 12) := box14299_10_gram1_run32Rows.map Grid.ofRows
private theorem box14299_10_gram1_run32_eq : (box14299_10_gram1_run0.bind (run row14299Orientation.signs 32 0x5398a19487b39173b073807343a14031b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b0734031)) = box14299_10_gram1_run32 := by decide +kernel

private def box14299_10_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram1_run32.bind (run row14299Orientation.signs 4 0x5398a19487b39173))).map Grid.toRows)
private def box14299_10_gram1_run64 : Option (Grid 12) := box14299_10_gram1_run64Rows.map Grid.ofRows
private theorem box14299_10_gram1_run64_eq : (box14299_10_gram1_run32.bind (run row14299Orientation.signs 4 0x5398a19487b39173)) = box14299_10_gram1_run64 := by decide +kernel

private theorem box14299_10_gram1_run : box14299_10_gram0_left.bind (run row14299Orientation.signs 68 0x5398a19487b39173b073807343a14031b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b073403198b0b390b07343a1b3904310a19487b397839173b073403198b0b390b073b39043109783b073b390b073403198b0b390b07343a1b390b073b390b097b093b073) = box14299_10_gram1_run64 :=
  run_from_eq row14299Orientation.signs 32 36 0x5398a19487b39173b073807343a14031b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b073403198b0b390b07343a1b3904310a19487b397839173b073403198b0b390b073b39043109783b073b390b073403198b0b390b07343a1b390b073b390b097b093b073 box14299_10_gram1_run0_eq (run_from_eq row14299Orientation.signs 32 4 0x5398a19487b39173b073807343a14031b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b0734031 box14299_10_gram1_run32_eq (box14299_10_gram1_run64_eq))

private def box14299_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram1_run64 0 0 3 4 (95853454203514) false).map Grid.toRows)
private def box14299_10_gram1_left : Option (Grid 12) := box14299_10_gram1_leftRows.map Grid.ofRows
private theorem box14299_10_gram1_left_eq : splitChild? row14299Orientation.signs box14299_10_gram1_run64 0 0 3 4 (95853454203514) false = box14299_10_gram1_left := by decide +kernel

private def box14299_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram1_run64 0 0 3 4 (95853454203514) true).map Grid.toRows)
private def box14299_10_gram1_right : Option (Grid 12) := box14299_10_gram1_rightRows.map Grid.ofRows
private theorem box14299_10_gram1_right_eq : splitChild? row14299Orientation.signs box14299_10_gram1_run64 0 0 3 4 (95853454203514) true = box14299_10_gram1_right := by decide +kernel

private def box14299_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram1_left.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b0738073a843a543914343a1a7818731a231403184b0b3909840a895a3945394a194538487b381a3b0738073a843a543914343a1403184b0b3909840a895a3945394a194538487b3b0738073a543914343a1a871a731403184b0b3909840a8955394a194538487b3b0738073a543914343a1403184b0b390))).map Grid.toRows)
private def box14299_10_gram2_run0 : Option (Grid 12) := box14299_10_gram2_run0Rows.map Grid.ofRows
private theorem box14299_10_gram2_run0_eq : (box14299_10_gram1_left.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b0738073a843a543914343a1a7818731a231403184b0b3909840a895a3945394a194538487b381a3b0738073a843a543914343a1403184b0b3909840a895a3945394a194538487b3b0738073a543914343a1a871a731403184b0b3909840a8955394a194538487b3b0738073a543914343a1403184b0b390)) = box14299_10_gram2_run0 := by decide +kernel

private def box14299_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram2_run0.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b0738073a843a543914343a1a7818731a231403184b0b3909840a895a3945394a194538487b381a3b0738073a843a543914343a1403184b0))).map Grid.toRows)
private def box14299_10_gram2_run32 : Option (Grid 12) := box14299_10_gram2_run32Rows.map Grid.ofRows
private theorem box14299_10_gram2_run32_eq : (box14299_10_gram2_run0.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b0738073a843a543914343a1a7818731a231403184b0b3909840a895a3945394a194538487b381a3b0738073a843a543914343a1403184b0)) = box14299_10_gram2_run32 := by decide +kernel

private def box14299_10_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram2_run32.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394))).map Grid.toRows)
private def box14299_10_gram2_run64 : Option (Grid 12) := box14299_10_gram2_run64Rows.map Grid.ofRows
private theorem box14299_10_gram2_run64_eq : (box14299_10_gram2_run32.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394)) = box14299_10_gram2_run64 := by decide +kernel

private def box14299_10_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram2_run64.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b3))).map Grid.toRows)
private def box14299_10_gram2_run96 : Option (Grid 12) := box14299_10_gram2_run96Rows.map Grid.ofRows
private theorem box14299_10_gram2_run96_eq : (box14299_10_gram2_run64.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b3)) = box14299_10_gram2_run96 := by decide +kernel

private def box14299_10_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram2_run96.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b9))).map Grid.toRows)
private def box14299_10_gram2_run128 : Option (Grid 12) := box14299_10_gram2_run128Rows.map Grid.ofRows
private theorem box14299_10_gram2_run128_eq : (box14299_10_gram2_run96.bind (run row14299Orientation.signs 32 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b9)) = box14299_10_gram2_run128 := by decide +kernel

private def box14299_10_gram2_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram2_run128.bind (run row14299Orientation.signs 16 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b3))).map Grid.toRows)
private def box14299_10_gram2_run160 : Option (Grid 12) := box14299_10_gram2_run160Rows.map Grid.ofRows
private theorem box14299_10_gram2_run160_eq : (box14299_10_gram2_run128.bind (run row14299Orientation.signs 16 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b3)) = box14299_10_gram2_run160 := by decide +kernel

private theorem box14299_10_gram2_run : box14299_10_gram1_left.bind (run row14299Orientation.signs 176 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b0738073a843a543914343a1a7818731a231403184b0b3909840a895a3945394a194538487b381a3b0738073a843a543914343a1403184b0b3909840a895a3945394a194538487b3b0738073a543914343a1a871a731403184b0b3909840a8955394a194538487b3b0738073a543914343a1403184b0b390) = box14299_10_gram2_run160 :=
  run_from_eq row14299Orientation.signs 32 144 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b0738073a843a543914343a1a7818731a231403184b0b3909840a895a3945394a194538487b381a3b0738073a843a543914343a1403184b0b3909840a895a3945394a194538487b3b0738073a543914343a1a871a731403184b0b3909840a8955394a194538487b3b0738073a543914343a1403184b0b390 box14299_10_gram2_run0_eq (run_from_eq row14299Orientation.signs 32 112 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b0738073a843a543914343a1a7818731a231403184b0b3909840a895a3945394a194538487b381a3b0738073a843a543914343a1403184b0 box14299_10_gram2_run32_eq (run_from_eq row14299Orientation.signs 32 80 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394 box14299_10_gram2_run64_eq (run_from_eq row14299Orientation.signs 32 48 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b3 box14299_10_gram2_run96_eq (run_from_eq row14299Orientation.signs 32 16 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b9 box14299_10_gram2_run128_eq (box14299_10_gram2_run160_eq)))))

def box14299_10_gram2 : Tree 12 := .close 176 0x94a0a076a7836072a78187314031a180a81070b972a6a076a89590a4a39487b381a39783b073607243a1a781a581a271a7318731b390a180b9409840a81070b972a6a076a895518481a351939783b0738073a843a5436072a781a271873170b972a6a895538487b381a3a781a271873184b0b390b940984072a6a89587b381a39783b0738073a843a543a781a271873184b0b390984072a6a895a094538487b381a3b0738073a843a543a781a271873184b0b390984072a6a895538487b381a3b0738073a843a543a781a271a7318731403184b0b390984072a6a895a3945394a194538487b381a3b0738073a843a543914343a1a7818731a231403184b0b3909840a895a3945394a194538487b381a3b0738073a843a543914343a1403184b0b3909840a895a3945394a194538487b3b0738073a543914343a1a871a731403184b0b3909840a8955394a194538487b3b0738073a543914343a1403184b0b390
private theorem box14299_10_gram2_checked : box14299_10_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_10_gram2_run (by decide +kernel)

private def box14299_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram1_right.bind (run row14299Orientation.signs 8 0x30b7b3a4a39470b3b0434031b3404310))).map Grid.toRows)
private def box14299_10_gram3_run0 : Option (Grid 12) := box14299_10_gram3_run0Rows.map Grid.ofRows
private theorem box14299_10_gram3_run0_eq : (box14299_10_gram1_right.bind (run row14299Orientation.signs 8 0x30b7b3a4a39470b3b0434031b3404310)) = box14299_10_gram3_run0 := by decide +kernel

private theorem box14299_10_gram3_run : box14299_10_gram1_right.bind (run row14299Orientation.signs 8 0x30b7b3a4a39470b3b0434031b3404310) = box14299_10_gram3_run0 :=
  box14299_10_gram3_run0_eq

def box14299_10_gram3 : Tree 12 := .close 8 0x30b7b3a4a39470b3b0434031b3404310
private theorem box14299_10_gram3_checked : box14299_10_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_10_gram3_run (by decide +kernel)

def box14299_10_gram1 : Tree 12 := .split 68 0x5398a19487b39173b073807343a14031b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b07343a1403198b0b3904310a19487b397839173b073403198b0b390b07343a1b3904310a19487b397839173b073403198b0b390b073b39043109783b073b390b073403198b0b390b07343a1b390b073b390b097b093b073 3 4 (95853454203514) box14299_10_gram2 box14299_10_gram3
private theorem box14299_10_gram1_checked : box14299_10_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_10_gram1_run box14299_10_gram1_left_eq box14299_10_gram1_right_eq box14299_10_gram2_checked box14299_10_gram3_checked

private def box14299_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram0_right.bind (run row14299Orientation.signs 22 0x40314310978343a1403198404310a194917340314310978340319840431043a140314310a1944031431043a1))).map Grid.toRows)
private def box14299_10_gram4_run0 : Option (Grid 12) := box14299_10_gram4_run0Rows.map Grid.ofRows
private theorem box14299_10_gram4_run0_eq : (box14299_10_gram0_right.bind (run row14299Orientation.signs 22 0x40314310978343a1403198404310a194917340314310978340319840431043a140314310a1944031431043a1)) = box14299_10_gram4_run0 := by decide +kernel

private theorem box14299_10_gram4_run : box14299_10_gram0_right.bind (run row14299Orientation.signs 22 0x40314310978343a1403198404310a194917340314310978340319840431043a140314310a1944031431043a1) = box14299_10_gram4_run0 :=
  box14299_10_gram4_run0_eq

private def box14299_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram4_run0 0 0 3 4 (95855059177877) false).map Grid.toRows)
private def box14299_10_gram4_left : Option (Grid 12) := box14299_10_gram4_leftRows.map Grid.ofRows
private theorem box14299_10_gram4_left_eq : splitChild? row14299Orientation.signs box14299_10_gram4_run0 0 0 3 4 (95855059177877) false = box14299_10_gram4_left := by decide +kernel

private def box14299_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram4_run0 0 0 3 4 (95855059177877) true).map Grid.toRows)
private def box14299_10_gram4_right : Option (Grid 12) := box14299_10_gram4_rightRows.map Grid.ofRows
private theorem box14299_10_gram4_right_eq : splitChild? row14299Orientation.signs box14299_10_gram4_run0 0 0 3 4 (95855059177877) true = box14299_10_gram4_right := by decide +kernel

private def box14299_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram4_left.bind (run row14299Orientation.signs 7 0xa895a54353989840a73140315394))).map Grid.toRows)
private def box14299_10_gram5_run0 : Option (Grid 12) := box14299_10_gram5_run0Rows.map Grid.ofRows
private theorem box14299_10_gram5_run0_eq : (box14299_10_gram4_left.bind (run row14299Orientation.signs 7 0xa895a54353989840a73140315394)) = box14299_10_gram5_run0 := by decide +kernel

private theorem box14299_10_gram5_run : box14299_10_gram4_left.bind (run row14299Orientation.signs 7 0xa895a54353989840a73140315394) = box14299_10_gram5_run0 :=
  box14299_10_gram5_run0_eq

private def box14299_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram5_run0 0 0 3 11 (-61642820882711) false).map Grid.toRows)
private def box14299_10_gram5_left : Option (Grid 12) := box14299_10_gram5_leftRows.map Grid.ofRows
private theorem box14299_10_gram5_left_eq : splitChild? row14299Orientation.signs box14299_10_gram5_run0 0 0 3 11 (-61642820882711) false = box14299_10_gram5_left := by decide +kernel

private def box14299_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram5_run0 0 0 3 11 (-61642820882711) true).map Grid.toRows)
private def box14299_10_gram5_right : Option (Grid 12) := box14299_10_gram5_rightRows.map Grid.ofRows
private theorem box14299_10_gram5_right_eq : splitChild? row14299Orientation.signs box14299_10_gram5_run0 0 0 3 11 (-61642820882711) true = box14299_10_gram5_right := by decide +kernel

private def box14299_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram5_left.bind (run row14299Orientation.signs 3 0x84b0b093b073))).map Grid.toRows)
private def box14299_10_gram6_run0 : Option (Grid 12) := box14299_10_gram6_run0Rows.map Grid.ofRows
private theorem box14299_10_gram6_run0_eq : (box14299_10_gram5_left.bind (run row14299Orientation.signs 3 0x84b0b093b073)) = box14299_10_gram6_run0 := by decide +kernel

private theorem box14299_10_gram6_run : box14299_10_gram5_left.bind (run row14299Orientation.signs 3 0x84b0b093b073) = box14299_10_gram6_run0 :=
  box14299_10_gram6_run0_eq

private def box14299_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram6_run0 0 0 3 4 (76835075481642) false).map Grid.toRows)
private def box14299_10_gram6_left : Option (Grid 12) := box14299_10_gram6_leftRows.map Grid.ofRows
private theorem box14299_10_gram6_left_eq : splitChild? row14299Orientation.signs box14299_10_gram6_run0 0 0 3 4 (76835075481642) false = box14299_10_gram6_left := by decide +kernel

private def box14299_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_10_gram6_run0 0 0 3 4 (76835075481642) true).map Grid.toRows)
private def box14299_10_gram6_right : Option (Grid 12) := box14299_10_gram6_rightRows.map Grid.ofRows
private theorem box14299_10_gram6_right_eq : splitChild? row14299Orientation.signs box14299_10_gram6_run0 0 0 3 4 (76835075481642) true = box14299_10_gram6_right := by decide +kernel

private def box14299_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram6_left.bind (run row14299Orientation.signs 26 0xa0767093a7839783a843984384b0439060ba60b996b7b6a7b697a895a0944093a7839783ba43a8439843a543b043a0439043a341))).map Grid.toRows)
private def box14299_10_gram7_run0 : Option (Grid 12) := box14299_10_gram7_run0Rows.map Grid.ofRows
private theorem box14299_10_gram7_run0_eq : (box14299_10_gram6_left.bind (run row14299Orientation.signs 26 0xa0767093a7839783a843984384b0439060ba60b996b7b6a7b697a895a0944093a7839783ba43a8439843a543b043a0439043a341)) = box14299_10_gram7_run0 := by decide +kernel

private theorem box14299_10_gram7_run : box14299_10_gram6_left.bind (run row14299Orientation.signs 26 0xa0767093a7839783a843984384b0439060ba60b996b7b6a7b697a895a0944093a7839783ba43a8439843a543b043a0439043a341) = box14299_10_gram7_run0 :=
  box14299_10_gram7_run0_eq

def box14299_10_gram7 : Tree 12 := .close 26 0xa0767093a7839783a843984384b0439060ba60b996b7b6a7b697a895a0944093a7839783ba43a8439843a543b043a0439043a341
private theorem box14299_10_gram7_checked : box14299_10_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box14299_10_gram7_run (by decide +kernel)

private def box14299_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram6_right.bind (run row14299Orientation.signs 17 0xa076607272a6a783a731a231a830a895a394a194a09470839843a543914380434031))).map Grid.toRows)
private def box14299_10_gram8_run0 : Option (Grid 12) := box14299_10_gram8_run0Rows.map Grid.ofRows
private theorem box14299_10_gram8_run0_eq : (box14299_10_gram6_right.bind (run row14299Orientation.signs 17 0xa076607272a6a783a731a231a830a895a394a194a09470839843a543914380434031)) = box14299_10_gram8_run0 := by decide +kernel

private theorem box14299_10_gram8_run : box14299_10_gram6_right.bind (run row14299Orientation.signs 17 0xa076607272a6a783a731a231a830a895a394a194a09470839843a543914380434031) = box14299_10_gram8_run0 :=
  box14299_10_gram8_run0_eq

def box14299_10_gram8 : Tree 12 := .close 17 0xa076607272a6a783a731a231a830a895a394a194a09470839843a543914380434031
private theorem box14299_10_gram8_checked : box14299_10_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box14299_10_gram8_run (by decide +kernel)

def box14299_10_gram6 : Tree 12 := .split 3 0x84b0b093b073 3 4 (76835075481642) box14299_10_gram7 box14299_10_gram8
private theorem box14299_10_gram6_checked : box14299_10_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box14299_10_gram6_run box14299_10_gram6_left_eq box14299_10_gram6_right_eq box14299_10_gram7_checked box14299_10_gram8_checked

private def box14299_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram5_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_10_gram9_run0 : Option (Grid 12) := box14299_10_gram9_run0Rows.map Grid.ofRows
private theorem box14299_10_gram9_run0_eq : (box14299_10_gram5_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_10_gram9_run0 := by decide +kernel

private theorem box14299_10_gram9_run : box14299_10_gram5_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_10_gram9_run0 :=
  box14299_10_gram9_run0_eq

def box14299_10_gram9 : Tree 12 := .close 1 0x87b3
private theorem box14299_10_gram9_checked : box14299_10_gram9.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box14299_10_gram9_run (by decide +kernel)

def box14299_10_gram5 : Tree 12 := .split 7 0xa895a54353989840a73140315394 3 11 (-61642820882711) box14299_10_gram6 box14299_10_gram9
private theorem box14299_10_gram5_checked : box14299_10_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box14299_10_gram5_run box14299_10_gram5_left_eq box14299_10_gram5_right_eq box14299_10_gram6_checked box14299_10_gram9_checked

private def box14299_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram4_right.bind (run row14299Orientation.signs 32 0xa0949043a052a581a871a841a731a231403121803270825072307130431072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310))).map Grid.toRows)
private def box14299_10_gram10_run0 : Option (Grid 12) := box14299_10_gram10_run0Rows.map Grid.ofRows
private theorem box14299_10_gram10_run0_eq : (box14299_10_gram4_right.bind (run row14299Orientation.signs 32 0xa0949043a052a581a871a841a731a231403121803270825072307130431072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310)) = box14299_10_gram10_run0 := by decide +kernel

private def box14299_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_10_gram10_run0.bind (run row14299Orientation.signs 8 0xa0949043a052a581a871a841a731a231))).map Grid.toRows)
private def box14299_10_gram10_run32 : Option (Grid 12) := box14299_10_gram10_run32Rows.map Grid.ofRows
private theorem box14299_10_gram10_run32_eq : (box14299_10_gram10_run0.bind (run row14299Orientation.signs 8 0xa0949043a052a581a871a841a731a231)) = box14299_10_gram10_run32 := by decide +kernel

private theorem box14299_10_gram10_run : box14299_10_gram4_right.bind (run row14299Orientation.signs 40 0xa0949043a052a581a871a841a731a231403121803270825072307130431072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310) = box14299_10_gram10_run32 :=
  run_from_eq row14299Orientation.signs 32 8 0xa0949043a052a581a871a841a731a231403121803270825072307130431072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310 box14299_10_gram10_run0_eq (box14299_10_gram10_run32_eq)

def box14299_10_gram10 : Tree 12 := .close 40 0xa0949043a052a581a871a841a731a231403121803270825072307130431072a6a394a194518450848193a7837083a843984391438043a2314031a83084304310a394a194a09491739143804340314310
private theorem box14299_10_gram10_checked : box14299_10_gram10.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_10_gram10_run (by decide +kernel)

def box14299_10_gram4 : Tree 12 := .split 22 0x40314310978343a1403198404310a194917340314310978340319840431043a140314310a1944031431043a1 3 4 (95855059177877) box14299_10_gram5 box14299_10_gram10
private theorem box14299_10_gram4_checked : box14299_10_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_10_gram4_run box14299_10_gram4_left_eq box14299_10_gram4_right_eq box14299_10_gram5_checked box14299_10_gram10_checked

def box14299_10_gram0 : Tree 12 := .split 14 0x2130321021303210213032102130321021303210a041403121303210 3 11 (-97789671360324) box14299_10_gram1 box14299_10_gram4
private theorem box14299_10_gram0_checked : box14299_10_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_10_start = true :=
  Tree.checkToFrom_split_eq box14299_10_gram0_run box14299_10_gram0_left_eq box14299_10_gram0_right_eq box14299_10_gram1_checked box14299_10_gram4_checked

def box14299_10 : CoherenceTree 12 := .box box14299_10_gram0

theorem box14299_10_checked : box14299_10.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box14299_10_gram0)
    box14299_10_start_eq box14299_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
