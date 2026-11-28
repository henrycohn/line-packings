module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.Bounds

/-! # Gram checks for row 23068 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram17_right.bind (run row23068Orientation.signs 2 0x42109530))).map Grid.toRows)
private def box23068_8_gram29_run0 : Option (Grid 12) := box23068_8_gram29_run0Rows.map Grid.ofRows
private theorem box23068_8_gram29_run0_eq : (box23068_8_gram17_right.bind (run row23068Orientation.signs 2 0x42109530)) = box23068_8_gram29_run0 := by decide +kernel

private theorem box23068_8_gram29_run : box23068_8_gram17_right.bind (run row23068Orientation.signs 2 0x42109530) = box23068_8_gram29_run0 :=
  box23068_8_gram29_run0_eq

private def box23068_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram29_run0 0 0 1 11 (67082672802424) false).map Grid.toRows)
private def box23068_8_gram29_left : Option (Grid 12) := box23068_8_gram29_leftRows.map Grid.ofRows
private theorem box23068_8_gram29_left_eq : splitChild? row23068Orientation.signs box23068_8_gram29_run0 0 0 1 11 (67082672802424) false = box23068_8_gram29_left := by decide +kernel

private def box23068_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram29_run0 0 0 1 11 (67082672802424) true).map Grid.toRows)
private def box23068_8_gram29_right : Option (Grid 12) := box23068_8_gram29_rightRows.map Grid.ofRows
private theorem box23068_8_gram29_right_eq : splitChild? row23068Orientation.signs box23068_8_gram29_run0 0 0 1 11 (67082672802424) true = box23068_8_gram29_right := by decide +kernel

private def box23068_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram29_left.bind (run row23068Orientation.signs 11 0x7460b796719454b191b07690b960b4607460b310b051))).map Grid.toRows)
private def box23068_8_gram30_run0 : Option (Grid 12) := box23068_8_gram30_run0Rows.map Grid.ofRows
private theorem box23068_8_gram30_run0_eq : (box23068_8_gram29_left.bind (run row23068Orientation.signs 11 0x7460b796719454b191b07690b960b4607460b310b051)) = box23068_8_gram30_run0 := by decide +kernel

private theorem box23068_8_gram30_run : box23068_8_gram29_left.bind (run row23068Orientation.signs 11 0x7460b796719454b191b07690b960b4607460b310b051) = box23068_8_gram30_run0 :=
  box23068_8_gram30_run0_eq

private def box23068_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram30_run0 0 0 0 5 (196362625284676) false).map Grid.toRows)
private def box23068_8_gram30_left : Option (Grid 12) := box23068_8_gram30_leftRows.map Grid.ofRows
private theorem box23068_8_gram30_left_eq : splitChild? row23068Orientation.signs box23068_8_gram30_run0 0 0 0 5 (196362625284676) false = box23068_8_gram30_left := by decide +kernel

private def box23068_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram30_run0 0 0 0 5 (196362625284676) true).map Grid.toRows)
private def box23068_8_gram30_right : Option (Grid 12) := box23068_8_gram30_rightRows.map Grid.ofRows
private theorem box23068_8_gram30_right_eq : splitChild? row23068Orientation.signs box23068_8_gram30_run0 0 0 0 5 (196362625284676) true = box23068_8_gram30_right := by decide +kernel

private def box23068_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram30_left.bind (run row23068Orientation.signs 32 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132ba714390b4608430a3b87194a184a2734273743284b154b1b781ba7140515431423143214390b4608430a3b8b795719442737432ba71b7514051543143217194a18442737432435195414321843042978753b7327532713284b154b174319231423143b091b04390b4603210713280b1b351b251b05140519531325021505310))).map Grid.toRows)
private def box23068_8_gram31_run0 : Option (Grid 12) := box23068_8_gram31_run0Rows.map Grid.ofRows
private theorem box23068_8_gram31_run0_eq : (box23068_8_gram30_left.bind (run row23068Orientation.signs 32 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132ba714390b4608430a3b87194a184a2734273743284b154b1b781ba7140515431423143214390b4608430a3b8b795719442737432ba71b7514051543143217194a18442737432435195414321843042978753b7327532713284b154b174319231423143b091b04390b4603210713280b1b351b251b05140519531325021505310)) = box23068_8_gram31_run0 := by decide +kernel

private def box23068_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram31_run0.bind (run row23068Orientation.signs 32 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132ba714390b4608430a3b87194a184a2734273743284b154b1b781ba7140515431423143214390b4608430a3b8b795719442737432ba71b7514051543143217194))).map Grid.toRows)
private def box23068_8_gram31_run32 : Option (Grid 12) := box23068_8_gram31_run32Rows.map Grid.ofRows
private theorem box23068_8_gram31_run32_eq : (box23068_8_gram31_run0.bind (run row23068Orientation.signs 32 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132ba714390b4608430a3b87194a184a2734273743284b154b1b781ba7140515431423143214390b4608430a3b8b795719442737432ba71b7514051543143217194)) = box23068_8_gram31_run32 := by decide +kernel

private def box23068_8_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram31_run32.bind (run row23068Orientation.signs 32 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132))).map Grid.toRows)
private def box23068_8_gram31_run64 : Option (Grid 12) := box23068_8_gram31_run64Rows.map Grid.ofRows
private theorem box23068_8_gram31_run64_eq : (box23068_8_gram31_run32.bind (run row23068Orientation.signs 32 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132)) = box23068_8_gram31_run64 := by decide +kernel

private def box23068_8_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram31_run64.bind (run row23068Orientation.signs 8 0x21a4a18442a3a273a24343a2a1324231))).map Grid.toRows)
private def box23068_8_gram31_run96 : Option (Grid 12) := box23068_8_gram31_run96Rows.map Grid.ofRows
private theorem box23068_8_gram31_run96_eq : (box23068_8_gram31_run64.bind (run row23068Orientation.signs 8 0x21a4a18442a3a273a24343a2a1324231)) = box23068_8_gram31_run96 := by decide +kernel

private theorem box23068_8_gram31_run : box23068_8_gram30_left.bind (run row23068Orientation.signs 104 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132ba714390b4608430a3b87194a184a2734273743284b154b1b781ba7140515431423143214390b4608430a3b8b795719442737432ba71b7514051543143217194a18442737432435195414321843042978753b7327532713284b154b174319231423143b091b04390b4603210713280b1b351b251b05140519531325021505310) = box23068_8_gram31_run96 :=
  run_from_eq row23068Orientation.signs 32 72 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132ba714390b4608430a3b87194a184a2734273743284b154b1b781ba7140515431423143214390b4608430a3b8b795719442737432ba71b7514051543143217194a18442737432435195414321843042978753b7327532713284b154b174319231423143b091b04390b4603210713280b1b351b251b05140519531325021505310 box23068_8_gram31_run0_eq (run_from_eq row23068Orientation.signs 32 40 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132ba714390b4608430a3b87194a184a2734273743284b154b1b781ba7140515431423143214390b4608430a3b8b795719442737432ba71b7514051543143217194 box23068_8_gram31_run32_eq (run_from_eq row23068Orientation.signs 32 8 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132 box23068_8_gram31_run64_eq (box23068_8_gram31_run96_eq)))

def box23068_8_gram31 : Tree 12 := .close 104 0x21a4a18442a3a273a24343a2a1324231732143218430a3b871a4a184a27342737432a13284b1ba41732143214390b4608430a3b871a4a184a273a13284b1ba7140518430a3b87194a184a2737432a132ba714390b4608430a3b87194a184a2734273743284b154b1b781ba7140515431423143214390b4608430a3b8b795719442737432ba71b7514051543143217194a18442737432435195414321843042978753b7327532713284b154b174319231423143b091b04390b4603210713280b1b351b251b05140519531325021505310
private theorem box23068_8_gram31_checked : box23068_8_gram31.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box23068_8_gram31_run (by decide +kernel)

private def box23068_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram30_right.bind (run row23068Orientation.signs 32 0xa342a2713271a231423143214390a3b8a1b87194a174a27342732173745375327132ba71405154317321432143903210a3b8b7957194a184427374532153b732753284b1ba71b751b4514351b251405195415431732132107194a184215375327432713254b1435143b091b0b960b460843032104297215380b1b351b051953192314231325021505310))).map Grid.toRows)
private def box23068_8_gram32_run0 : Option (Grid 12) := box23068_8_gram32_run0Rows.map Grid.ofRows
private theorem box23068_8_gram32_run0_eq : (box23068_8_gram30_right.bind (run row23068Orientation.signs 32 0xa342a2713271a231423143214390a3b8a1b87194a174a27342732173745375327132ba71405154317321432143903210a3b8b7957194a184427374532153b732753284b1ba71b751b4514351b251405195415431732132107194a184215375327432713254b1435143b091b0b960b460843032104297215380b1b351b051953192314231325021505310)) = box23068_8_gram32_run0 := by decide +kernel

private def box23068_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram32_run0.bind (run row23068Orientation.signs 32 0xa342a2713271a231423143214390a3b8a1b87194a174a27342732173745375327132ba71405154317321432143903210a3b8b7957194a184427374532153b732753284b1ba71b751b451))).map Grid.toRows)
private def box23068_8_gram32_run32 : Option (Grid 12) := box23068_8_gram32_run32Rows.map Grid.ofRows
private theorem box23068_8_gram32_run32_eq : (box23068_8_gram32_run0.bind (run row23068Orientation.signs 32 0xa342a2713271a231423143214390a3b8a1b87194a174a27342732173745375327132ba71405154317321432143903210a3b8b7957194a184427374532153b732753284b1ba71b751b451)) = box23068_8_gram32_run32 := by decide +kernel

private def box23068_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram32_run32.bind (run row23068Orientation.signs 5 0xa342a2713271a2314231))).map Grid.toRows)
private def box23068_8_gram32_run64 : Option (Grid 12) := box23068_8_gram32_run64Rows.map Grid.ofRows
private theorem box23068_8_gram32_run64_eq : (box23068_8_gram32_run32.bind (run row23068Orientation.signs 5 0xa342a2713271a2314231)) = box23068_8_gram32_run64 := by decide +kernel

private theorem box23068_8_gram32_run : box23068_8_gram30_right.bind (run row23068Orientation.signs 69 0xa342a2713271a231423143214390a3b8a1b87194a174a27342732173745375327132ba71405154317321432143903210a3b8b7957194a184427374532153b732753284b1ba71b751b4514351b251405195415431732132107194a184215375327432713254b1435143b091b0b960b460843032104297215380b1b351b051953192314231325021505310) = box23068_8_gram32_run64 :=
  run_from_eq row23068Orientation.signs 32 37 0xa342a2713271a231423143214390a3b8a1b87194a174a27342732173745375327132ba71405154317321432143903210a3b8b7957194a184427374532153b732753284b1ba71b751b4514351b251405195415431732132107194a184215375327432713254b1435143b091b0b960b460843032104297215380b1b351b051953192314231325021505310 box23068_8_gram32_run0_eq (run_from_eq row23068Orientation.signs 32 5 0xa342a2713271a231423143214390a3b8a1b87194a174a27342732173745375327132ba71405154317321432143903210a3b8b7957194a184427374532153b732753284b1ba71b751b451 box23068_8_gram32_run32_eq (box23068_8_gram32_run64_eq))

def box23068_8_gram32 : Tree 12 := .close 69 0xa342a2713271a231423143214390a3b8a1b87194a174a27342732173745375327132ba71405154317321432143903210a3b8b7957194a184427374532153b732753284b1ba71b751b4514351b251405195415431732132107194a184215375327432713254b1435143b091b0b960b460843032104297215380b1b351b051953192314231325021505310
private theorem box23068_8_gram32_checked : box23068_8_gram32.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box23068_8_gram32_run (by decide +kernel)

def box23068_8_gram30 : Tree 12 := .split 11 0x7460b796719454b191b07690b960b4607460b310b051 0 5 (196362625284676) box23068_8_gram31 box23068_8_gram32
private theorem box23068_8_gram30_checked : box23068_8_gram30.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box23068_8_gram30_run box23068_8_gram30_left_eq box23068_8_gram30_right_eq box23068_8_gram31_checked box23068_8_gram32_checked

private def box23068_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram29_right.bind (run row23068Orientation.signs 5 0xb79654b1b960b460b051))).map Grid.toRows)
private def box23068_8_gram33_run0 : Option (Grid 12) := box23068_8_gram33_run0Rows.map Grid.ofRows
private theorem box23068_8_gram33_run0_eq : (box23068_8_gram29_right.bind (run row23068Orientation.signs 5 0xb79654b1b960b460b051)) = box23068_8_gram33_run0 := by decide +kernel

private theorem box23068_8_gram33_run : box23068_8_gram29_right.bind (run row23068Orientation.signs 5 0xb79654b1b960b460b051) = box23068_8_gram33_run0 :=
  box23068_8_gram33_run0_eq

private def box23068_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram33_run0 0 0 0 5 (196362625284676) false).map Grid.toRows)
private def box23068_8_gram33_left : Option (Grid 12) := box23068_8_gram33_leftRows.map Grid.ofRows
private theorem box23068_8_gram33_left_eq : splitChild? row23068Orientation.signs box23068_8_gram33_run0 0 0 0 5 (196362625284676) false = box23068_8_gram33_left := by decide +kernel

private def box23068_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram33_run0 0 0 0 5 (196362625284676) true).map Grid.toRows)
private def box23068_8_gram33_right : Option (Grid 12) := box23068_8_gram33_rightRows.map Grid.ofRows
private theorem box23068_8_gram33_right_eq : splitChild? row23068Orientation.signs box23068_8_gram33_run0 0 0 0 5 (196362625284676) true = box23068_8_gram33_right := by decide +kernel

private def box23068_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram33_left.bind (run row23068Orientation.signs 32 0xa3b87194a184ba71b7514051743184307194a18484b154b174314390b4608430719440517431719454b174314390b4607194405154b1b490b960b46087536052b7327532713265b091b0746032107632703280b1b351b251b0514051325021505310))).map Grid.toRows)
private def box23068_8_gram34_run0 : Option (Grid 12) := box23068_8_gram34_run0Rows.map Grid.ofRows
private theorem box23068_8_gram34_run0_eq : (box23068_8_gram33_left.bind (run row23068Orientation.signs 32 0xa3b87194a184ba71b7514051743184307194a18484b154b174314390b4608430719440517431719454b174314390b4607194405154b1b490b960b46087536052b7327532713265b091b0746032107632703280b1b351b251b0514051325021505310)) = box23068_8_gram34_run0 := by decide +kernel

private def box23068_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram34_run0.bind (run row23068Orientation.signs 17 0xa3b87194a184ba71b7514051743184307194a18484b154b174314390b46084307194))).map Grid.toRows)
private def box23068_8_gram34_run32 : Option (Grid 12) := box23068_8_gram34_run32Rows.map Grid.ofRows
private theorem box23068_8_gram34_run32_eq : (box23068_8_gram34_run0.bind (run row23068Orientation.signs 17 0xa3b87194a184ba71b7514051743184307194a18484b154b174314390b46084307194)) = box23068_8_gram34_run32 := by decide +kernel

private theorem box23068_8_gram34_run : box23068_8_gram33_left.bind (run row23068Orientation.signs 49 0xa3b87194a184ba71b7514051743184307194a18484b154b174314390b4608430719440517431719454b174314390b4607194405154b1b490b960b46087536052b7327532713265b091b0746032107632703280b1b351b251b0514051325021505310) = box23068_8_gram34_run32 :=
  run_from_eq row23068Orientation.signs 32 17 0xa3b87194a184ba71b7514051743184307194a18484b154b174314390b4608430719440517431719454b174314390b4607194405154b1b490b960b46087536052b7327532713265b091b0746032107632703280b1b351b251b0514051325021505310 box23068_8_gram34_run0_eq (box23068_8_gram34_run32_eq)

private def box23068_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram34_run32 0 0 1 11 (74557945869813) false).map Grid.toRows)
private def box23068_8_gram34_left : Option (Grid 12) := box23068_8_gram34_leftRows.map Grid.ofRows
private theorem box23068_8_gram34_left_eq : splitChild? row23068Orientation.signs box23068_8_gram34_run32 0 0 1 11 (74557945869813) false = box23068_8_gram34_left := by decide +kernel

private def box23068_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram34_run32 0 0 1 11 (74557945869813) true).map Grid.toRows)
private def box23068_8_gram34_right : Option (Grid 12) := box23068_8_gram34_rightRows.map Grid.ofRows
private theorem box23068_8_gram34_right_eq : splitChild? row23068Orientation.signs box23068_8_gram34_run32 0 0 1 11 (74557945869813) true = box23068_8_gram34_right := by decide +kernel

private def box23068_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram34_left.bind (run row23068Orientation.signs 32 0x732171a4a194a132a941a9b8a3b8a18498b3a273a132ba71b75191b0b9608430a3b87194a184a27374536052b732a13254b1ba71b7514351405165b043b0b490b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1b781ba71b751b351b251b051b460))).map Grid.toRows)
private def box23068_8_gram35_run0 : Option (Grid 12) := box23068_8_gram35_run0Rows.map Grid.ofRows
private theorem box23068_8_gram35_run0_eq : (box23068_8_gram34_left.bind (run row23068Orientation.signs 32 0x732171a4a194a132a941a9b8a3b8a18498b3a273a132ba71b75191b0b9608430a3b87194a184a27374536052b732a13254b1ba71b7514351405165b043b0b490b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1b781ba71b751b351b251b051b460)) = box23068_8_gram35_run0 := by decide +kernel

private def box23068_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram35_run0.bind (run row23068Orientation.signs 21 0x732171a4a194a132a941a9b8a3b8a18498b3a273a132ba71b75191b0b9608430a3b87194a184a2737453))).map Grid.toRows)
private def box23068_8_gram35_run32 : Option (Grid 12) := box23068_8_gram35_run32Rows.map Grid.ofRows
private theorem box23068_8_gram35_run32_eq : (box23068_8_gram35_run0.bind (run row23068Orientation.signs 21 0x732171a4a194a132a941a9b8a3b8a18498b3a273a132ba71b75191b0b9608430a3b87194a184a2737453)) = box23068_8_gram35_run32 := by decide +kernel

private theorem box23068_8_gram35_run : box23068_8_gram34_left.bind (run row23068Orientation.signs 53 0x732171a4a194a132a941a9b8a3b8a18498b3a273a132ba71b75191b0b9608430a3b87194a184a27374536052b732a13254b1ba71b7514351405165b043b0b490b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1b781ba71b751b351b251b051b460) = box23068_8_gram35_run32 :=
  run_from_eq row23068Orientation.signs 32 21 0x732171a4a194a132a941a9b8a3b8a18498b3a273a132ba71b75191b0b9608430a3b87194a184a27374536052b732a13254b1ba71b7514351405165b043b0b490b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1b781ba71b751b351b251b051b460 box23068_8_gram35_run0_eq (box23068_8_gram35_run32_eq)

def box23068_8_gram35 : Tree 12 := .close 53 0x732171a4a194a132a941a9b8a3b8a18498b3a273a132ba71b75191b0b9608430a3b87194a184a27374536052b732a13254b1ba71b7514351405165b043b0b490b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1b781ba71b751b351b251b051b460
private theorem box23068_8_gram35_checked : box23068_8_gram35.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box23068_8_gram35_run (by decide +kernel)

private def box23068_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram34_right.bind (run row23068Orientation.signs 32 0x325442a35473a27342737453753254b143713271423173214390b460a3b871a4a194a953a532a132ba71b75140519531a9b8a3b87194a18498b3a27374536052b732a13284b154b1ba71b751435165b043b091b0b4904390b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1ba71b751b351b251b051b4608430))).map Grid.toRows)
private def box23068_8_gram36_run0 : Option (Grid 12) := box23068_8_gram36_run0Rows.map Grid.ofRows
private theorem box23068_8_gram36_run0_eq : (box23068_8_gram34_right.bind (run row23068Orientation.signs 32 0x325442a35473a27342737453753254b143713271423173214390b460a3b871a4a194a953a532a132ba71b75140519531a9b8a3b87194a18498b3a27374536052b732a13284b154b1ba71b751435165b043b091b0b4904390b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1ba71b751b351b251b051b4608430)) = box23068_8_gram36_run0 := by decide +kernel

private def box23068_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram36_run0.bind (run row23068Orientation.signs 32 0x325442a35473a27342737453753254b143713271423173214390b460a3b871a4a194a953a532a132ba71b75140519531a9b8a3b87194a18498b3a27374536052b732))).map Grid.toRows)
private def box23068_8_gram36_run32 : Option (Grid 12) := box23068_8_gram36_run32Rows.map Grid.ofRows
private theorem box23068_8_gram36_run32_eq : (box23068_8_gram36_run0.bind (run row23068Orientation.signs 32 0x325442a35473a27342737453753254b143713271423173214390b460a3b871a4a194a953a532a132ba71b75140519531a9b8a3b87194a18498b3a27374536052b732)) = box23068_8_gram36_run32 := by decide +kernel

private def box23068_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram36_run32.bind (run row23068Orientation.signs 1 0x3254))).map Grid.toRows)
private def box23068_8_gram36_run64 : Option (Grid 12) := box23068_8_gram36_run64Rows.map Grid.ofRows
private theorem box23068_8_gram36_run64_eq : (box23068_8_gram36_run32.bind (run row23068Orientation.signs 1 0x3254)) = box23068_8_gram36_run64 := by decide +kernel

private theorem box23068_8_gram36_run : box23068_8_gram34_right.bind (run row23068Orientation.signs 65 0x325442a35473a27342737453753254b143713271423173214390b460a3b871a4a194a953a532a132ba71b75140519531a9b8a3b87194a18498b3a27374536052b732a13284b154b1ba71b751435165b043b091b0b4904390b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1ba71b751b351b251b051b4608430) = box23068_8_gram36_run64 :=
  run_from_eq row23068Orientation.signs 32 33 0x325442a35473a27342737453753254b143713271423173214390b460a3b871a4a194a953a532a132ba71b75140519531a9b8a3b87194a18498b3a27374536052b732a13284b154b1ba71b751435165b043b091b0b4904390b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1ba71b751b351b251b051b4608430 box23068_8_gram36_run0_eq (run_from_eq row23068Orientation.signs 32 1 0x325442a35473a27342737453753254b143713271423173214390b460a3b871a4a194a953a532a132ba71b75140519531a9b8a3b87194a18498b3a27374536052b732 box23068_8_gram36_run32_eq (box23068_8_gram36_run64_eq))

def box23068_8_gram36 : Tree 12 := .close 65 0x325442a35473a27342737453753254b143713271423173214390b460a3b871a4a194a953a532a132ba71b75140519531a9b8a3b87194a18498b3a27374536052b732a13284b154b1ba71b751435165b043b091b0b4904390b960b4608430b310a3b87194a184a2738053b73285b184b174b154b1ba71b751b351b251b051b4608430
private theorem box23068_8_gram36_checked : box23068_8_gram36.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box23068_8_gram36_run (by decide +kernel)

def box23068_8_gram34 : Tree 12 := .split 49 0xa3b87194a184ba71b7514051743184307194a18484b154b174314390b4608430719440517431719454b174314390b4607194405154b1b490b960b46087536052b7327532713265b091b0746032107632703280b1b351b251b0514051325021505310 1 11 (74557945869813) box23068_8_gram35 box23068_8_gram36
private theorem box23068_8_gram34_checked : box23068_8_gram34.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box23068_8_gram34_run box23068_8_gram34_left_eq box23068_8_gram34_right_eq box23068_8_gram35_checked box23068_8_gram36_checked

private def box23068_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram33_right.bind (run row23068Orientation.signs 32 0x735474a3547373214321a3b87194427374537532ba71b75154317321432143907194427374537532713243514051543132104297a184215384b154b14351923143b091b0b460746084303210b753215380b1b351b051325021505310))).map Grid.toRows)
private def box23068_8_gram37_run0 : Option (Grid 12) := box23068_8_gram37_run0Rows.map Grid.ofRows
private theorem box23068_8_gram37_run0_eq : (box23068_8_gram33_right.bind (run row23068Orientation.signs 32 0x735474a3547373214321a3b87194427374537532ba71b75154317321432143907194427374537532713243514051543132104297a184215384b154b14351923143b091b0b460746084303210b753215380b1b351b051325021505310)) = box23068_8_gram37_run0 := by decide +kernel

private def box23068_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram37_run0.bind (run row23068Orientation.signs 14 0x735474a3547373214321a3b87194427374537532ba71b75154317321))).map Grid.toRows)
private def box23068_8_gram37_run32 : Option (Grid 12) := box23068_8_gram37_run32Rows.map Grid.ofRows
private theorem box23068_8_gram37_run32_eq : (box23068_8_gram37_run0.bind (run row23068Orientation.signs 14 0x735474a3547373214321a3b87194427374537532ba71b75154317321)) = box23068_8_gram37_run32 := by decide +kernel

private theorem box23068_8_gram37_run : box23068_8_gram33_right.bind (run row23068Orientation.signs 46 0x735474a3547373214321a3b87194427374537532ba71b75154317321432143907194427374537532713243514051543132104297a184215384b154b14351923143b091b0b460746084303210b753215380b1b351b051325021505310) = box23068_8_gram37_run32 :=
  run_from_eq row23068Orientation.signs 32 14 0x735474a3547373214321a3b87194427374537532ba71b75154317321432143907194427374537532713243514051543132104297a184215384b154b14351923143b091b0b460746084303210b753215380b1b351b051325021505310 box23068_8_gram37_run0_eq (box23068_8_gram37_run32_eq)

def box23068_8_gram37 : Tree 12 := .close 46 0x735474a3547373214321a3b87194427374537532ba71b75154317321432143907194427374537532713243514051543132104297a184215384b154b14351923143b091b0b460746084303210b753215380b1b351b051325021505310
private theorem box23068_8_gram37_checked : box23068_8_gram37.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box23068_8_gram37_run (by decide +kernel)

def box23068_8_gram33 : Tree 12 := .split 5 0xb79654b1b960b460b051 0 5 (196362625284676) box23068_8_gram34 box23068_8_gram37
private theorem box23068_8_gram33_checked : box23068_8_gram33.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box23068_8_gram33_run box23068_8_gram33_left_eq box23068_8_gram33_right_eq box23068_8_gram34_checked box23068_8_gram37_checked

def box23068_8_gram29 : Tree 12 := .split 2 0x42109530 1 11 (67082672802424) box23068_8_gram30 box23068_8_gram33
theorem box23068_8_gram29_checked : box23068_8_gram29.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box23068_8_gram29_run box23068_8_gram29_left_eq box23068_8_gram29_right_eq box23068_8_gram30_checked box23068_8_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
