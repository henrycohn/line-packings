module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1764_right.bind (run row17503Orientation.signs 6 0x54a1519891a451a484a1a371))).map Grid.toRows)
private def box17503_14_gram1800_run0 : Option (Grid 11) := box17503_14_gram1800_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1800_run0_eq : (box17503_14_gram1764_right.bind (run row17503Orientation.signs 6 0x54a1519891a451a484a1a371)) = box17503_14_gram1800_run0 := by decide +kernel

private theorem box17503_14_gram1800_run : box17503_14_gram1764_right.bind (run row17503Orientation.signs 6 0x54a1519891a451a484a1a371) = box17503_14_gram1800_run0 :=
  box17503_14_gram1800_run0_eq

private def box17503_14_gram1800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1800_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1800_left : Option (Grid 11) := box17503_14_gram1800_leftRows.map Grid.ofRows
private theorem box17503_14_gram1800_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1800_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram1800_left := by decide +kernel

private def box17503_14_gram1800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1800_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1800_right : Option (Grid 11) := box17503_14_gram1800_rightRows.map Grid.ofRows
private theorem box17503_14_gram1800_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1800_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram1800_right := by decide +kernel

private def box17503_14_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1800_left.bind (run row17503Orientation.signs 5 0x954191a851a850a1a081))).map Grid.toRows)
private def box17503_14_gram1801_run0 : Option (Grid 11) := box17503_14_gram1801_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1801_run0_eq : (box17503_14_gram1800_left.bind (run row17503Orientation.signs 5 0x954191a851a850a1a081)) = box17503_14_gram1801_run0 := by decide +kernel

private theorem box17503_14_gram1801_run : box17503_14_gram1800_left.bind (run row17503Orientation.signs 5 0x954191a851a850a1a081) = box17503_14_gram1801_run0 :=
  box17503_14_gram1801_run0_eq

private def box17503_14_gram1801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1801_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1801_left : Option (Grid 11) := box17503_14_gram1801_leftRows.map Grid.ofRows
private theorem box17503_14_gram1801_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1801_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1801_left := by decide +kernel

private def box17503_14_gram1801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1801_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1801_right : Option (Grid 11) := box17503_14_gram1801_rightRows.map Grid.ofRows
private theorem box17503_14_gram1801_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1801_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1801_right := by decide +kernel

private def box17503_14_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1801_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram1802_run0 : Option (Grid 11) := box17503_14_gram1802_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1802_run0_eq : (box17503_14_gram1801_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram1802_run0 := by decide +kernel

private theorem box17503_14_gram1802_run : box17503_14_gram1801_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram1802_run0 :=
  box17503_14_gram1802_run0_eq

private def box17503_14_gram1802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1802_run0 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1802_left : Option (Grid 11) := box17503_14_gram1802_leftRows.map Grid.ofRows
private theorem box17503_14_gram1802_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1802_run0 0 0 1 10 (145188335813993) false = box17503_14_gram1802_left := by decide +kernel

private def box17503_14_gram1802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1802_run0 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1802_right : Option (Grid 11) := box17503_14_gram1802_rightRows.map Grid.ofRows
private theorem box17503_14_gram1802_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1802_run0 0 0 1 10 (145188335813993) true = box17503_14_gram1802_right := by decide +kernel

private def box17503_14_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1802_left.bind (run row17503Orientation.signs 8 0x54a1438193a851a884a1a381a941a031))).map Grid.toRows)
private def box17503_14_gram1803_run0 : Option (Grid 11) := box17503_14_gram1803_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1803_run0_eq : (box17503_14_gram1802_left.bind (run row17503Orientation.signs 8 0x54a1438193a851a884a1a381a941a031)) = box17503_14_gram1803_run0 := by decide +kernel

private theorem box17503_14_gram1803_run : box17503_14_gram1802_left.bind (run row17503Orientation.signs 8 0x54a1438193a851a884a1a381a941a031) = box17503_14_gram1803_run0 :=
  box17503_14_gram1803_run0_eq

private def box17503_14_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1803_run0 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1803_left : Option (Grid 11) := box17503_14_gram1803_leftRows.map Grid.ofRows
private theorem box17503_14_gram1803_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1803_run0 0 0 8 10 (-71218503672276) false = box17503_14_gram1803_left := by decide +kernel

private def box17503_14_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1803_run0 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1803_right : Option (Grid 11) := box17503_14_gram1803_rightRows.map Grid.ofRows
private theorem box17503_14_gram1803_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1803_run0 0 0 8 10 (-71218503672276) true = box17503_14_gram1803_right := by decide +kernel

private def box17503_14_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1803_left.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943924354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_14_gram1804_run0 : Option (Grid 11) := box17503_14_gram1804_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1804_run0_eq : (box17503_14_gram1803_left.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943924354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081)) = box17503_14_gram1804_run0 := by decide +kernel

private def box17503_14_gram1804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1804_run0.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943924354a192a14351a2514251215095a8))).map Grid.toRows)
private def box17503_14_gram1804_run8 : Option (Grid 11) := box17503_14_gram1804_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1804_run8_eq : (box17503_14_gram1804_run0.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943924354a192a14351a2514251215095a8)) = box17503_14_gram1804_run8 := by decide +kernel

private def box17503_14_gram1804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1804_run8.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943))).map Grid.toRows)
private def box17503_14_gram1804_run16 : Option (Grid 11) := box17503_14_gram1804_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1804_run16_eq : (box17503_14_gram1804_run8.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943)) = box17503_14_gram1804_run16 := by decide +kernel

private def box17503_14_gram1804_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1804_run16.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351))).map Grid.toRows)
private def box17503_14_gram1804_run24 : Option (Grid 11) := box17503_14_gram1804_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1804_run24_eq : (box17503_14_gram1804_run16.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351)) = box17503_14_gram1804_run24 := by decide +kernel

private def box17503_14_gram1804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1804_run24.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a8))).map Grid.toRows)
private def box17503_14_gram1804_run32 : Option (Grid 11) := box17503_14_gram1804_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1804_run32_eq : (box17503_14_gram1804_run24.bind (run row17503Orientation.signs 8 0x312032942194429392a142a1a2512130321093a8)) = box17503_14_gram1804_run32 := by decide +kernel

private def box17503_14_gram1804_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1804_run32.bind (run row17503Orientation.signs 2 0x31203294))).map Grid.toRows)
private def box17503_14_gram1804_run40 : Option (Grid 11) := box17503_14_gram1804_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1804_run40_eq : (box17503_14_gram1804_run32.bind (run row17503Orientation.signs 2 0x31203294)) = box17503_14_gram1804_run40 := by decide +kernel

private theorem box17503_14_gram1804_run : box17503_14_gram1803_left.bind (run row17503Orientation.signs 42 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943924354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081) = box17503_14_gram1804_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943924354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081 box17503_14_gram1804_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943924354a192a14351a2514251215095a8 box17503_14_gram1804_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943 box17503_14_gram1804_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351 box17503_14_gram1804_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x312032942194429392a142a1a2512130321093a8 box17503_14_gram1804_run32_eq (box17503_14_gram1804_run40_eq)))))

def box17503_14_gram1804 : Tree 11 := .close 42 0x312032942194429392a142a1a2512130321093a832a8429682a58295a285a94392a14351a2512130321064a995a882953295a943924354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081
private theorem box17503_14_gram1804_checked : box17503_14_gram1804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1803_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1804_run (by decide +kernel)

private def box17503_14_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1803_right.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a94395a893a882a58295a94392a14351a251215095a893a853a851a850a8a381a081))).map Grid.toRows)
private def box17503_14_gram1805_run0 : Option (Grid 11) := box17503_14_gram1805_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1805_run0_eq : (box17503_14_gram1803_right.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a94395a893a882a58295a94392a14351a251215095a893a853a851a850a8a381a081)) = box17503_14_gram1805_run0 := by decide +kernel

private def box17503_14_gram1805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1805_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a94395a893a882a58295a94392a14351a251))).map Grid.toRows)
private def box17503_14_gram1805_run8 : Option (Grid 11) := box17503_14_gram1805_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1805_run8_eq : (box17503_14_gram1805_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a94395a893a882a58295a94392a14351a251)) = box17503_14_gram1805_run8 := by decide +kernel

private def box17503_14_gram1805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1805_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a943))).map Grid.toRows)
private def box17503_14_gram1805_run16 : Option (Grid 11) := box17503_14_gram1805_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1805_run16_eq : (box17503_14_gram1805_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a943)) = box17503_14_gram1805_run16 := by decide +kernel

private def box17503_14_gram1805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1805_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130))).map Grid.toRows)
private def box17503_14_gram1805_run24 : Option (Grid 11) := box17503_14_gram1805_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1805_run24_eq : (box17503_14_gram1805_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130)) = box17503_14_gram1805_run24 := by decide +kernel

private def box17503_14_gram1805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1805_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a25121303210))).map Grid.toRows)
private def box17503_14_gram1805_run32 : Option (Grid 11) := box17503_14_gram1805_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1805_run32_eq : (box17503_14_gram1805_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a25121303210)) = box17503_14_gram1805_run32 := by decide +kernel

private def box17503_14_gram1805_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1805_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_14_gram1805_run40 : Option (Grid 11) := box17503_14_gram1805_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1805_run40_eq : (box17503_14_gram1805_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_14_gram1805_run40 := by decide +kernel

private theorem box17503_14_gram1805_run : box17503_14_gram1803_right.bind (run row17503Orientation.signs 41 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a94395a893a882a58295a94392a14351a251215095a893a853a851a850a8a381a081) = box17503_14_gram1805_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a94395a893a882a58295a94392a14351a251215095a893a853a851a850a8a381a081 box17503_14_gram1805_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a94395a893a882a58295a94392a14351a251 box17503_14_gram1805_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a943 box17503_14_gram1805_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130 box17503_14_gram1805_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43294429392a142a1a25121303210 box17503_14_gram1805_run32_eq (box17503_14_gram1805_run40_eq)))))

def box17503_14_gram1805 : Tree 11 := .close 41 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a25142512130321064a995a832a88295a2859285a94395a893a882a58295a94392a14351a251215095a893a853a851a850a8a381a081
private theorem box17503_14_gram1805_checked : box17503_14_gram1805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1803_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1805_run (by decide +kernel)

def box17503_14_gram1803 : Tree 11 := .split 8 0x54a1438193a851a884a1a381a941a031 8 10 (-71218503672276) box17503_14_gram1804 box17503_14_gram1805
private theorem box17503_14_gram1803_checked : box17503_14_gram1803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1802_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1803_run box17503_14_gram1803_left_eq box17503_14_gram1803_right_eq box17503_14_gram1804_checked box17503_14_gram1805_checked

private def box17503_14_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1802_right.bind (run row17503Orientation.signs 8 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a364a995a893a8a251a941215053a891a851a850a891a451a4a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram1806_run0 : Option (Grid 11) := box17503_14_gram1806_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1806_run0_eq : (box17503_14_gram1802_right.bind (run row17503Orientation.signs 8 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a364a995a893a8a251a941215053a891a851a850a891a451a4a381a081a941a031)) = box17503_14_gram1806_run0 := by decide +kernel

private def box17503_14_gram1806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1806_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a364a995a893a8a251a941215053a891a8))).map Grid.toRows)
private def box17503_14_gram1806_run8 : Option (Grid 11) := box17503_14_gram1806_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1806_run8_eq : (box17503_14_gram1806_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a364a995a893a8a251a941215053a891a8)) = box17503_14_gram1806_run8 := by decide +kernel

private def box17503_14_gram1806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1806_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a3))).map Grid.toRows)
private def box17503_14_gram1806_run16 : Option (Grid 11) := box17503_14_gram1806_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1806_run16_eq : (box17503_14_gram1806_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a3)) = box17503_14_gram1806_run16 := by decide +kernel

private def box17503_14_gram1806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1806_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a14351a25142512130321032a8429682a554a1))).map Grid.toRows)
private def box17503_14_gram1806_run24 : Option (Grid 11) := box17503_14_gram1806_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1806_run24_eq : (box17503_14_gram1806_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a14351a25142512130321032a8429682a554a1)) = box17503_14_gram1806_run24 := by decide +kernel

private def box17503_14_gram1806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1806_run24.bind (run row17503Orientation.signs 6 0x321032942194429392a14351))).map Grid.toRows)
private def box17503_14_gram1806_run32 : Option (Grid 11) := box17503_14_gram1806_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1806_run32_eq : (box17503_14_gram1806_run24.bind (run row17503Orientation.signs 6 0x321032942194429392a14351)) = box17503_14_gram1806_run32 := by decide +kernel

private theorem box17503_14_gram1806_run : box17503_14_gram1802_right.bind (run row17503Orientation.signs 38 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a364a995a893a8a251a941215053a891a851a850a891a451a4a381a081a941a031) = box17503_14_gram1806_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a364a995a893a8a251a941215053a891a851a850a891a451a4a381a081a941a031 box17503_14_gram1806_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a364a995a893a8a251a941215053a891a8 box17503_14_gram1806_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a3 box17503_14_gram1806_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032942194429392a14351a25142512130321032a8429682a554a1 box17503_14_gram1806_run24_eq (box17503_14_gram1806_run32_eq))))

def box17503_14_gram1806 : Tree 11 := .close 38 0x321032942194429392a14351a25142512130321032a8429682a554a1a2512130321092a832a882a5829592a364a995a893a8a251a941215053a891a851a850a891a451a4a381a081a941a031
private theorem box17503_14_gram1806_checked : box17503_14_gram1806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1802_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1806_run (by decide +kernel)

def box17503_14_gram1802 : Tree 11 := .split 1 0x8031 1 10 (145188335813993) box17503_14_gram1803 box17503_14_gram1806
private theorem box17503_14_gram1802_checked : box17503_14_gram1802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1801_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1802_run box17503_14_gram1802_left_eq box17503_14_gram1802_right_eq box17503_14_gram1803_checked box17503_14_gram1806_checked

private def box17503_14_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1801_right.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a997a895a893a8519854a192a1a251a941503153a891a861a851a887a1a3818031))).map Grid.toRows)
private def box17503_14_gram1807_run0 : Option (Grid 11) := box17503_14_gram1807_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run0_eq : (box17503_14_gram1801_right.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a997a895a893a8519854a192a1a251a941503153a891a861a851a887a1a3818031)) = box17503_14_gram1807_run0 := by decide +kernel

private def box17503_14_gram1807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1807_run0.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a997a895a893a8519854a192a1a251a941))).map Grid.toRows)
private def box17503_14_gram1807_run8 : Option (Grid 11) := box17503_14_gram1807_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run8_eq : (box17503_14_gram1807_run0.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a997a895a893a8519854a192a1a251a941)) = box17503_14_gram1807_run8 := by decide +kernel

private def box17503_14_gram1807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1807_run8.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a9))).map Grid.toRows)
private def box17503_14_gram1807_run16 : Option (Grid 11) := box17503_14_gram1807_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run16_eq : (box17503_14_gram1807_run8.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a9)) = box17503_14_gram1807_run16 := by decide +kernel

private def box17503_14_gram1807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1807_run16.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295))).map Grid.toRows)
private def box17503_14_gram1807_run24 : Option (Grid 11) := box17503_14_gram1807_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run24_eq : (box17503_14_gram1807_run16.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295)) = box17503_14_gram1807_run24 := by decide +kernel

private def box17503_14_gram1807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1807_run24.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a2515031403165215021))).map Grid.toRows)
private def box17503_14_gram1807_run32 : Option (Grid 11) := box17503_14_gram1807_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run32_eq : (box17503_14_gram1807_run24.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a2515031403165215021)) = box17503_14_gram1807_run32 := by decide +kernel

private def box17503_14_gram1807_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1807_run32.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1))).map Grid.toRows)
private def box17503_14_gram1807_run40 : Option (Grid 11) := box17503_14_gram1807_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run40_eq : (box17503_14_gram1807_run32.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1)) = box17503_14_gram1807_run40 := by decide +kernel

private def box17503_14_gram1807_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1807_run40.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a6856194))).map Grid.toRows)
private def box17503_14_gram1807_run48 : Option (Grid 11) := box17503_14_gram1807_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run48_eq : (box17503_14_gram1807_run40.bind (run row17503Orientation.signs 8 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a6856194)) = box17503_14_gram1807_run48 := by decide +kernel

private def box17503_14_gram1807_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1807_run48.bind (run row17503Orientation.signs 8 0xa2919261a251a941a24191806180213086203210))).map Grid.toRows)
private def box17503_14_gram1807_run56 : Option (Grid 11) := box17503_14_gram1807_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run56_eq : (box17503_14_gram1807_run48.bind (run row17503Orientation.signs 8 0xa2919261a251a941a24191806180213086203210)) = box17503_14_gram1807_run56 := by decide +kernel

private def box17503_14_gram1807_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1807_run56.bind (run row17503Orientation.signs 2 0xa2919261))).map Grid.toRows)
private def box17503_14_gram1807_run64 : Option (Grid 11) := box17503_14_gram1807_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1807_run64_eq : (box17503_14_gram1807_run56.bind (run row17503Orientation.signs 2 0xa2919261)) = box17503_14_gram1807_run64 := by decide +kernel

private theorem box17503_14_gram1807_run : box17503_14_gram1801_right.bind (run row17503Orientation.signs 66 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a997a895a893a8519854a192a1a251a941503153a891a861a851a887a1a3818031) = box17503_14_gram1807_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a997a895a893a8519854a192a1a251a941503153a891a861a851a887a1a3818031 box17503_14_gram1807_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a997a895a893a8519854a192a1a251a941 box17503_14_gram1807_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a9 box17503_14_gram1807_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295 box17503_14_gram1807_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a2515031403165215021 box17503_14_gram1807_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1 box17503_14_gram1807_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a6856194 box17503_14_gram1807_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa2919261a251a941a24191806180213086203210 box17503_14_gram1807_run56_eq (box17503_14_gram1807_run64_eq))))))))

def box17503_14_gram1807 : Tree 11 := .close 66 0xa2919261a251a941a2419180618021308620321086a982a932a993a861a84296a68561946094605440938673a9439052605292a1645163514351a25150314031652150212130321032a86598519886a7a6978295619492434351a25142519031215064a997a895a893a8519854a192a1a251a941503153a891a861a851a887a1a3818031
private theorem box17503_14_gram1807_checked : box17503_14_gram1807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1801_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1807_run (by decide +kernel)

def box17503_14_gram1801 : Tree 11 := .split 5 0x954191a851a850a1a081 1 8 (188687280159868) box17503_14_gram1802 box17503_14_gram1807
private theorem box17503_14_gram1801_checked : box17503_14_gram1801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1800_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1801_run box17503_14_gram1801_left_eq box17503_14_gram1801_right_eq box17503_14_gram1802_checked box17503_14_gram1807_checked

private def box17503_14_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1800_right.bind (run row17503Orientation.signs 6 0x903193a854a1a94153a851a8))).map Grid.toRows)
private def box17503_14_gram1808_run0 : Option (Grid 11) := box17503_14_gram1808_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1808_run0_eq : (box17503_14_gram1800_right.bind (run row17503Orientation.signs 6 0x903193a854a1a94153a851a8)) = box17503_14_gram1808_run0 := by decide +kernel

private theorem box17503_14_gram1808_run : box17503_14_gram1800_right.bind (run row17503Orientation.signs 6 0x903193a854a1a94153a851a8) = box17503_14_gram1808_run0 :=
  box17503_14_gram1808_run0_eq

private def box17503_14_gram1808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1808_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1808_left : Option (Grid 11) := box17503_14_gram1808_leftRows.map Grid.ofRows
private theorem box17503_14_gram1808_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1808_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1808_left := by decide +kernel

private def box17503_14_gram1808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1808_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1808_right : Option (Grid 11) := box17503_14_gram1808_rightRows.map Grid.ofRows
private theorem box17503_14_gram1808_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1808_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1808_right := by decide +kernel

private def box17503_14_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1808_left.bind (run row17503Orientation.signs 5 0x954350a14381a0818031))).map Grid.toRows)
private def box17503_14_gram1809_run0 : Option (Grid 11) := box17503_14_gram1809_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1809_run0_eq : (box17503_14_gram1808_left.bind (run row17503Orientation.signs 5 0x954350a14381a0818031)) = box17503_14_gram1809_run0 := by decide +kernel

private theorem box17503_14_gram1809_run : box17503_14_gram1808_left.bind (run row17503Orientation.signs 5 0x954350a14381a0818031) = box17503_14_gram1809_run0 :=
  box17503_14_gram1809_run0_eq

private def box17503_14_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1809_run0 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1809_left : Option (Grid 11) := box17503_14_gram1809_leftRows.map Grid.ofRows
private theorem box17503_14_gram1809_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1809_run0 0 0 1 10 (145188335813993) false = box17503_14_gram1809_left := by decide +kernel

private def box17503_14_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1809_run0 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1809_right : Option (Grid 11) := box17503_14_gram1809_rightRows.map Grid.ofRows
private theorem box17503_14_gram1809_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1809_run0 0 0 1 10 (145188335813993) true = box17503_14_gram1809_right := by decide +kernel

private def box17503_14_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1809_left.bind (run row17503Orientation.signs 8 0x8295928595a893a8a94393a882a5a9434381a251215051a850a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1810_run0 : Option (Grid 11) := box17503_14_gram1810_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1810_run0_eq : (box17503_14_gram1809_left.bind (run row17503Orientation.signs 8 0x8295928595a893a8a94393a882a5a9434381a251215051a850a884a1a381a081)) = box17503_14_gram1810_run0 := by decide +kernel

private def box17503_14_gram1810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1810_run0.bind (run row17503Orientation.signs 8 0x8295928595a893a8a94393a882a5a943))).map Grid.toRows)
private def box17503_14_gram1810_run8 : Option (Grid 11) := box17503_14_gram1810_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1810_run8_eq : (box17503_14_gram1810_run0.bind (run row17503Orientation.signs 8 0x8295928595a893a8a94393a882a5a943)) = box17503_14_gram1810_run8 := by decide +kernel

private theorem box17503_14_gram1810_run : box17503_14_gram1809_left.bind (run row17503Orientation.signs 16 0x8295928595a893a8a94393a882a5a9434381a251215051a850a884a1a381a081) = box17503_14_gram1810_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8295928595a893a8a94393a882a5a9434381a251215051a850a884a1a381a081 box17503_14_gram1810_run0_eq (box17503_14_gram1810_run8_eq)

private def box17503_14_gram1810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1810_run8 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1810_left : Option (Grid 11) := box17503_14_gram1810_leftRows.map Grid.ofRows
private theorem box17503_14_gram1810_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1810_run8 0 0 8 10 (-58890198315323) false = box17503_14_gram1810_left := by decide +kernel

private def box17503_14_gram1810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1810_run8 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1810_right : Option (Grid 11) := box17503_14_gram1810_rightRows.map Grid.ofRows
private theorem box17503_14_gram1810_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1810_run8 0 0 8 10 (-58890198315323) true = box17503_14_gram1810_right := by decide +kernel

private def box17503_14_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1810_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a943504354a14381a25121a095a893a853a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1811_run0 : Option (Grid 11) := box17503_14_gram1811_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1811_run0_eq : (box17503_14_gram1810_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a943504354a14381a25121a095a893a853a891a851a850a8a285a94384a140a1a381a081)) = box17503_14_gram1811_run0 := by decide +kernel

private def box17503_14_gram1811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1811_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a943504354a14381a25121a095a893a853a891a8))).map Grid.toRows)
private def box17503_14_gram1811_run8 : Option (Grid 11) := box17503_14_gram1811_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1811_run8_eq : (box17503_14_gram1811_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a943504354a14381a25121a095a893a853a891a8)) = box17503_14_gram1811_run8 := by decide +kernel

private def box17503_14_gram1811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1811_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a9435043))).map Grid.toRows)
private def box17503_14_gram1811_run16 : Option (Grid 11) := box17503_14_gram1811_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1811_run16_eq : (box17503_14_gram1811_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a9435043)) = box17503_14_gram1811_run16 := by decide +kernel

private def box17503_14_gram1811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1811_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1))).map Grid.toRows)
private def box17503_14_gram1811_run24 : Option (Grid 11) := box17503_14_gram1811_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1811_run24_eq : (box17503_14_gram1811_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1)) = box17503_14_gram1811_run24 := by decide +kernel

private def box17503_14_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1811_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8))).map Grid.toRows)
private def box17503_14_gram1811_run32 : Option (Grid 11) := box17503_14_gram1811_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1811_run32_eq : (box17503_14_gram1811_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8)) = box17503_14_gram1811_run32 := by decide +kernel

private def box17503_14_gram1811_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1811_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859052))).map Grid.toRows)
private def box17503_14_gram1811_run40 : Option (Grid 11) := box17503_14_gram1811_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1811_run40_eq : (box17503_14_gram1811_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859052)) = box17503_14_gram1811_run40 := by decide +kernel

private def box17503_14_gram1811_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1811_run40.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130))).map Grid.toRows)
private def box17503_14_gram1811_run48 : Option (Grid 11) := box17503_14_gram1811_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1811_run48_eq : (box17503_14_gram1811_run40.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130)) = box17503_14_gram1811_run48 := by decide +kernel

private def box17503_14_gram1811_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1811_run48.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_14_gram1811_run56 : Option (Grid 11) := box17503_14_gram1811_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1811_run56_eq : (box17503_14_gram1811_run48.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_14_gram1811_run56 := by decide +kernel

private theorem box17503_14_gram1811_run : box17503_14_gram1810_left.bind (run row17503Orientation.signs 59 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a943504354a14381a25121a095a893a853a891a851a850a8a285a94384a140a1a381a081) = box17503_14_gram1811_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a943504354a14381a25121a095a893a853a891a851a850a8a285a94384a140a1a381a081 box17503_14_gram1811_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a943504354a14381a25121a095a893a853a891a8 box17503_14_gram1811_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a9435043 box17503_14_gram1811_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1 box17503_14_gram1811_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8 box17503_14_gram1811_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859052 box17503_14_gram1811_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905292a14381a251a9415021849091802130 box17503_14_gram1811_run48_eq (box17503_14_gram1811_run56_eq)))))))

def box17503_14_gram1811 : Tree 11 := .close 59 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a285905292a1a251502191802130321095a832a8509882a58295a285a9439043905292a1a25121a095a893a882959285a943504354a14381a25121a095a893a853a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_14_gram1811_checked : box17503_14_gram1811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1810_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1811_run (by decide +kernel)

private def box17503_14_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1810_right.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1812_run0 : Option (Grid 11) := box17503_14_gram1812_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1812_run0_eq : (box17503_14_gram1810_right.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081)) = box17503_14_gram1812_run0 := by decide +kernel

private def box17503_14_gram1812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1812_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381a251503182a0215095a893a853a891a8))).map Grid.toRows)
private def box17503_14_gram1812_run8 : Option (Grid 11) := box17503_14_gram1812_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1812_run8_eq : (box17503_14_gram1812_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381a251503182a0215095a893a853a891a8)) = box17503_14_gram1812_run8 := by decide +kernel

private def box17503_14_gram1812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1812_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381))).map Grid.toRows)
private def box17503_14_gram1812_run16 : Option (Grid 11) := box17503_14_gram1812_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1812_run16_eq : (box17503_14_gram1812_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381)) = box17503_14_gram1812_run16 := by decide +kernel

private def box17503_14_gram1812_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1812_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a85098))).map Grid.toRows)
private def box17503_14_gram1812_run24 : Option (Grid 11) := box17503_14_gram1812_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1812_run24_eq : (box17503_14_gram1812_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a85098)) = box17503_14_gram1812_run24 := by decide +kernel

private def box17503_14_gram1812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1812_run24.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a94390435043))).map Grid.toRows)
private def box17503_14_gram1812_run32 : Option (Grid 11) := box17503_14_gram1812_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1812_run32_eq : (box17503_14_gram1812_run24.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a94390435043)) = box17503_14_gram1812_run32 := by decide +kernel

private def box17503_14_gram1812_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1812_run32.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a084909180))).map Grid.toRows)
private def box17503_14_gram1812_run40 : Option (Grid 11) := box17503_14_gram1812_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1812_run40_eq : (box17503_14_gram1812_run32.bind (run row17503Orientation.signs 8 0x409880944093905292a150a14381a251a04121a084909180)) = box17503_14_gram1812_run40 := by decide +kernel

private def box17503_14_gram1812_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1812_run40.bind (run row17503Orientation.signs 4 0x4098809440939052))).map Grid.toRows)
private def box17503_14_gram1812_run48 : Option (Grid 11) := box17503_14_gram1812_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1812_run48_eq : (box17503_14_gram1812_run40.bind (run row17503Orientation.signs 4 0x4098809440939052)) = box17503_14_gram1812_run48 := by decide +kernel

private theorem box17503_14_gram1812_run : box17503_14_gram1810_right.bind (run row17503Orientation.signs 52 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081) = box17503_14_gram1812_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081 box17503_14_gram1812_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381a251503182a0215095a893a853a891a8 box17503_14_gram1812_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381 box17503_14_gram1812_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a85098 box17503_14_gram1812_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a94390435043 box17503_14_gram1812_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x409880944093905292a150a14381a251a04121a084909180 box17503_14_gram1812_run40_eq (box17503_14_gram1812_run48_eq))))))

def box17503_14_gram1812 : Tree 11 := .close 52 0x409880944093905292a150a14381a251a04121a08490918095a893a8a0984098a285a9439043504390524381a25121a0849095a893a8509882959285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_14_gram1812_checked : box17503_14_gram1812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1810_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1812_run (by decide +kernel)

def box17503_14_gram1810 : Tree 11 := .split 16 0x8295928595a893a8a94393a882a5a9434381a251215051a850a884a1a381a081 8 10 (-58890198315323) box17503_14_gram1811 box17503_14_gram1812
private theorem box17503_14_gram1810_checked : box17503_14_gram1810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1809_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1810_run box17503_14_gram1810_left_eq box17503_14_gram1810_right_eq box17503_14_gram1811_checked box17503_14_gram1812_checked

private def box17503_14_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1809_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a2858295928595a893a882a5a943a25193a851a4a94354a1438193a851a851a4a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1813_run0 : Option (Grid 11) := box17503_14_gram1813_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1813_run0_eq : (box17503_14_gram1809_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a2858295928595a893a882a5a943a25193a851a4a94354a1438193a851a851a4a94384a1a381a081)) = box17503_14_gram1813_run0 := by decide +kernel

private def box17503_14_gram1813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1813_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a2858295928595a893a882a5a943a25193a851a4a94354a1))).map Grid.toRows)
private def box17503_14_gram1813_run8 : Option (Grid 11) := box17503_14_gram1813_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1813_run8_eq : (box17503_14_gram1813_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a2858295928595a893a882a5a943a25193a851a4a94354a1)) = box17503_14_gram1813_run8 := by decide +kernel

private def box17503_14_gram1813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1813_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a2858295928595a8))).map Grid.toRows)
private def box17503_14_gram1813_run16 : Option (Grid 11) := box17503_14_gram1813_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1813_run16_eq : (box17503_14_gram1813_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a2858295928595a8)) = box17503_14_gram1813_run16 := by decide +kernel

private def box17503_14_gram1813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1813_run16.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_14_gram1813_run24 : Option (Grid 11) := box17503_14_gram1813_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1813_run24_eq : (box17503_14_gram1813_run16.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_14_gram1813_run24 := by decide +kernel

private theorem box17503_14_gram1813_run : box17503_14_gram1809_right.bind (run row17503Orientation.signs 26 0xa25121a0a25121a0a25121a0a2858295928595a893a882a5a943a25193a851a4a94354a1438193a851a851a4a94384a1a381a081) = box17503_14_gram1813_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa25121a0a25121a0a25121a0a2858295928595a893a882a5a943a25193a851a4a94354a1438193a851a851a4a94384a1a381a081 box17503_14_gram1813_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a25121a0a25121a0a2858295928595a893a882a5a943a25193a851a4a94354a1 box17503_14_gram1813_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a25121a0a2858295928595a8 box17503_14_gram1813_run16_eq (box17503_14_gram1813_run24_eq)))

private def box17503_14_gram1813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1813_run24 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1813_left : Option (Grid 11) := box17503_14_gram1813_leftRows.map Grid.ofRows
private theorem box17503_14_gram1813_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1813_run24 0 0 8 10 (-58890198315323) false = box17503_14_gram1813_left := by decide +kernel

private def box17503_14_gram1813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1813_run24 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1813_right : Option (Grid 11) := box17503_14_gram1813_rightRows.map Grid.ofRows
private theorem box17503_14_gram1813_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1813_run24 0 0 8 10 (-58890198315323) true = box17503_14_gram1813_right := by decide +kernel

private def box17503_14_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1813_left.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a882a5829591a4a9434351a251503121a095a893a853a891a851a8a943a381a081))).map Grid.toRows)
private def box17503_14_gram1814_run0 : Option (Grid 11) := box17503_14_gram1814_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1814_run0_eq : (box17503_14_gram1813_left.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a882a5829591a4a9434351a251503121a095a893a853a891a851a8a943a381a081)) = box17503_14_gram1814_run0 := by decide +kernel

private def box17503_14_gram1814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1814_run0.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a882a5829591a4a9434351a251503121a0))).map Grid.toRows)
private def box17503_14_gram1814_run8 : Option (Grid 11) := box17503_14_gram1814_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1814_run8_eq : (box17503_14_gram1814_run0.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a882a5829591a4a9434351a251503121a0)) = box17503_14_gram1814_run8 := by decide +kernel

private def box17503_14_gram1814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1814_run8.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a8))).map Grid.toRows)
private def box17503_14_gram1814_run16 : Option (Grid 11) := box17503_14_gram1814_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1814_run16_eq : (box17503_14_gram1814_run8.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a8)) = box17503_14_gram1814_run16 := by decide +kernel

private def box17503_14_gram1814_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1814_run16.bind (run row17503Orientation.signs 7 0xa921a280918091302130321082a9))).map Grid.toRows)
private def box17503_14_gram1814_run24 : Option (Grid 11) := box17503_14_gram1814_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1814_run24_eq : (box17503_14_gram1814_run16.bind (run row17503Orientation.signs 7 0xa921a280918091302130321082a9)) = box17503_14_gram1814_run24 := by decide +kernel

private theorem box17503_14_gram1814_run : box17503_14_gram1813_left.bind (run row17503Orientation.signs 31 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a882a5829591a4a9434351a251503121a095a893a853a891a851a8a943a381a081) = box17503_14_gram1814_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a882a5829591a4a9434351a251503121a095a893a853a891a851a8a943a381a081 box17503_14_gram1814_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a882a5829591a4a9434351a251503121a0 box17503_14_gram1814_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a8 box17503_14_gram1814_run16_eq (box17503_14_gram1814_run24_eq)))

def box17503_14_gram1814 : Tree 11 := .close 31 0xa921a280918091302130321082a932a9905292a1a2512130321093a832a882a5829591a4a9434351a251503121a095a893a853a891a851a8a943a381a081
private theorem box17503_14_gram1814_checked : box17503_14_gram1814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1813_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1814_run (by decide +kernel)

private def box17503_14_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1813_right.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a251503121a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1815_run0 : Option (Grid 11) := box17503_14_gram1815_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1815_run0_eq : (box17503_14_gram1813_right.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a251503121a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0)) = box17503_14_gram1815_run0 := by decide +kernel

private def box17503_14_gram1815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1815_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a251503121a095a893a853a891a851a850a8a285))).map Grid.toRows)
private def box17503_14_gram1815_run8 : Option (Grid 11) := box17503_14_gram1815_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1815_run8_eq : (box17503_14_gram1815_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a251503121a095a893a853a891a851a850a8a285)) = box17503_14_gram1815_run8 := by decide +kernel

private def box17503_14_gram1815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1815_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a2515031))).map Grid.toRows)
private def box17503_14_gram1815_run16 : Option (Grid 11) := box17503_14_gram1815_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1815_run16_eq : (box17503_14_gram1815_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a2515031)) = box17503_14_gram1815_run16 := by decide +kernel

private def box17503_14_gram1815_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1815_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a8))).map Grid.toRows)
private def box17503_14_gram1815_run24 : Option (Grid 11) := box17503_14_gram1815_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1815_run24_eq : (box17503_14_gram1815_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a8)) = box17503_14_gram1815_run24 := by decide +kernel

private def box17503_14_gram1815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1815_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a94390439052))).map Grid.toRows)
private def box17503_14_gram1815_run32 : Option (Grid 11) := box17503_14_gram1815_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1815_run32_eq : (box17503_14_gram1815_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8a28591a4a94390439052)) = box17503_14_gram1815_run32 := by decide +kernel

private def box17503_14_gram1815_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1815_run32.bind (run row17503Orientation.signs 6 0xa291a921a280913021303210))).map Grid.toRows)
private def box17503_14_gram1815_run40 : Option (Grid 11) := box17503_14_gram1815_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1815_run40_eq : (box17503_14_gram1815_run32.bind (run row17503Orientation.signs 6 0xa291a921a280913021303210)) = box17503_14_gram1815_run40 := by decide +kernel

private theorem box17503_14_gram1815_run : box17503_14_gram1813_right.bind (run row17503Orientation.signs 46 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a251503121a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0) = box17503_14_gram1815_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a251503121a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0 box17503_14_gram1815_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a251503121a095a893a853a891a851a850a8a285 box17503_14_gram1815_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a2515031 box17503_14_gram1815_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a8 box17503_14_gram1815_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a921a28091302130321082a932a993a8a28591a4a94390439052 box17503_14_gram1815_run32_eq (box17503_14_gram1815_run40_eq)))))

def box17503_14_gram1815 : Tree 11 := .close 46 0xa291a921a28091302130321082a932a993a8a28591a4a9439043905292a14381a25184902130321093a832a882a58295a943905292a14381a251503121a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0
private theorem box17503_14_gram1815_checked : box17503_14_gram1815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1813_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1815_run (by decide +kernel)

def box17503_14_gram1813 : Tree 11 := .split 26 0xa25121a0a25121a0a25121a0a2858295928595a893a882a5a943a25193a851a4a94354a1438193a851a851a4a94384a1a381a081 8 10 (-58890198315323) box17503_14_gram1814 box17503_14_gram1815
private theorem box17503_14_gram1813_checked : box17503_14_gram1813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1809_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1813_run box17503_14_gram1813_left_eq box17503_14_gram1813_right_eq box17503_14_gram1814_checked box17503_14_gram1815_checked

def box17503_14_gram1809 : Tree 11 := .split 5 0x954350a14381a0818031 1 10 (145188335813993) box17503_14_gram1810 box17503_14_gram1813
private theorem box17503_14_gram1809_checked : box17503_14_gram1809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1808_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1809_run box17503_14_gram1809_left_eq box17503_14_gram1809_right_eq box17503_14_gram1810_checked box17503_14_gram1813_checked

private def box17503_14_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1808_right.bind (run row17503Orientation.signs 8 0x503153a891a851a89543a3814381a081))).map Grid.toRows)
private def box17503_14_gram1816_run0 : Option (Grid 11) := box17503_14_gram1816_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1816_run0_eq : (box17503_14_gram1808_right.bind (run row17503Orientation.signs 8 0x503153a891a851a89543a3814381a081)) = box17503_14_gram1816_run0 := by decide +kernel

private theorem box17503_14_gram1816_run : box17503_14_gram1808_right.bind (run row17503Orientation.signs 8 0x503153a891a851a89543a3814381a081) = box17503_14_gram1816_run0 :=
  box17503_14_gram1816_run0_eq

private def box17503_14_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1816_run0 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1816_left : Option (Grid 11) := box17503_14_gram1816_leftRows.map Grid.ofRows
private theorem box17503_14_gram1816_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1816_run0 0 0 1 10 (145188335813993) false = box17503_14_gram1816_left := by decide +kernel

private def box17503_14_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1816_run0 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1816_right : Option (Grid 11) := box17503_14_gram1816_rightRows.map Grid.ofRows
private theorem box17503_14_gram1816_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1816_run0 0 0 1 10 (145188335813993) true = box17503_14_gram1816_right := by decide +kernel

private def box17503_14_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1816_left.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a88295a94354a192a14351a251215095a893a853a851a850a854a1a381a941a031))).map Grid.toRows)
private def box17503_14_gram1817_run0 : Option (Grid 11) := box17503_14_gram1817_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1817_run0_eq : (box17503_14_gram1816_left.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a88295a94354a192a14351a251215095a893a853a851a850a854a1a381a941a031)) = box17503_14_gram1817_run0 := by decide +kernel

private def box17503_14_gram1817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1817_run0.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a88295a94354a192a14351a251215095a8))).map Grid.toRows)
private def box17503_14_gram1817_run8 : Option (Grid 11) := box17503_14_gram1817_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1817_run8_eq : (box17503_14_gram1817_run0.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a88295a94354a192a14351a251215095a8)) = box17503_14_gram1817_run8 := by decide +kernel

private def box17503_14_gram1817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1817_run8.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a8))).map Grid.toRows)
private def box17503_14_gram1817_run16 : Option (Grid 11) := box17503_14_gram1817_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1817_run16_eq : (box17503_14_gram1817_run8.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a8)) = box17503_14_gram1817_run16 := by decide +kernel

private def box17503_14_gram1817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1817_run16.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a943))).map Grid.toRows)
private def box17503_14_gram1817_run24 : Option (Grid 11) := box17503_14_gram1817_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1817_run24_eq : (box17503_14_gram1817_run16.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a943)) = box17503_14_gram1817_run24 := by decide +kernel

private def box17503_14_gram1817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1817_run24.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a2514251))).map Grid.toRows)
private def box17503_14_gram1817_run32 : Option (Grid 11) := box17503_14_gram1817_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1817_run32_eq : (box17503_14_gram1817_run24.bind (run row17503Orientation.signs 8 0xa285a25121a0429682959243a2514251)) = box17503_14_gram1817_run32 := by decide +kernel

private theorem box17503_14_gram1817_run : box17503_14_gram1816_left.bind (run row17503Orientation.signs 40 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a88295a94354a192a14351a251215095a893a853a851a850a854a1a381a941a031) = box17503_14_gram1817_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a88295a94354a192a14351a251215095a893a853a851a850a854a1a381a941a031 box17503_14_gram1817_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a88295a94354a192a14351a251215095a8 box17503_14_gram1817_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a8 box17503_14_gram1817_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a943 box17503_14_gram1817_run24_eq (box17503_14_gram1817_run32_eq))))

private def box17503_14_gram1817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1817_run32 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1817_left : Option (Grid 11) := box17503_14_gram1817_leftRows.map Grid.ofRows
private theorem box17503_14_gram1817_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1817_run32 0 0 8 10 (-58890198315323) false = box17503_14_gram1817_left := by decide +kernel

private def box17503_14_gram1817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1817_run32 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1817_right : Option (Grid 11) := box17503_14_gram1817_rightRows.map Grid.ofRows
private theorem box17503_14_gram1817_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1817_run32 0 0 8 10 (-58890198315323) true = box17503_14_gram1817_right := by decide +kernel

private def box17503_14_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1817_left.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25132512130321093a853a832a851a882a5a285a943a381a25121a0))).map Grid.toRows)
private def box17503_14_gram1818_run0 : Option (Grid 11) := box17503_14_gram1818_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1818_run0_eq : (box17503_14_gram1817_left.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25132512130321093a853a832a851a882a5a285a943a381a25121a0)) = box17503_14_gram1818_run0 := by decide +kernel

private def box17503_14_gram1818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1818_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25132512130321093a853a8))).map Grid.toRows)
private def box17503_14_gram1818_run8 : Option (Grid 11) := box17503_14_gram1818_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1818_run8_eq : (box17503_14_gram1818_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25132512130321093a853a8)) = box17503_14_gram1818_run8 := by decide +kernel

private def box17503_14_gram1818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1818_run8.bind (run row17503Orientation.signs 4 0x3210325421544293))).map Grid.toRows)
private def box17503_14_gram1818_run16 : Option (Grid 11) := box17503_14_gram1818_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1818_run16_eq : (box17503_14_gram1818_run8.bind (run row17503Orientation.signs 4 0x3210325421544293)) = box17503_14_gram1818_run16 := by decide +kernel

private theorem box17503_14_gram1818_run : box17503_14_gram1817_left.bind (run row17503Orientation.signs 20 0x321032542154429392a14351a25132512130321093a853a832a851a882a5a285a943a381a25121a0) = box17503_14_gram1818_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032542154429392a14351a25132512130321093a853a832a851a882a5a285a943a381a25121a0 box17503_14_gram1818_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032542154429392a14351a25132512130321093a853a8 box17503_14_gram1818_run8_eq (box17503_14_gram1818_run16_eq))

def box17503_14_gram1818 : Tree 11 := .close 20 0x321032542154429392a14351a25132512130321093a853a832a851a882a5a285a943a381a25121a0
private theorem box17503_14_gram1818_checked : box17503_14_gram1818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1817_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1818_run (by decide +kernel)

private def box17503_14_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1817_right.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a94392434351a25195a893a851a8))).map Grid.toRows)
private def box17503_14_gram1819_run0 : Option (Grid 11) := box17503_14_gram1819_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1819_run0_eq : (box17503_14_gram1817_right.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a58295a94392434351a25195a893a851a8)) = box17503_14_gram1819_run0 := by decide +kernel

private def box17503_14_gram1819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1819_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a5))).map Grid.toRows)
private def box17503_14_gram1819_run8 : Option (Grid 11) := box17503_14_gram1819_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1819_run8_eq : (box17503_14_gram1819_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a12130321093a832a8429682a5)) = box17503_14_gram1819_run8 := by decide +kernel

private def box17503_14_gram1819_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1819_run8.bind (run row17503Orientation.signs 3 0x321032542154))).map Grid.toRows)
private def box17503_14_gram1819_run16 : Option (Grid 11) := box17503_14_gram1819_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1819_run16_eq : (box17503_14_gram1819_run8.bind (run row17503Orientation.signs 3 0x321032542154)) = box17503_14_gram1819_run16 := by decide +kernel

private theorem box17503_14_gram1819_run : box17503_14_gram1817_right.bind (run row17503Orientation.signs 19 0x321032542154429392a12130321093a832a8429682a58295a94392434351a25195a893a851a8) = box17503_14_gram1819_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032542154429392a12130321093a832a8429682a58295a94392434351a25195a893a851a8 box17503_14_gram1819_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032542154429392a12130321093a832a8429682a5 box17503_14_gram1819_run8_eq (box17503_14_gram1819_run16_eq))

def box17503_14_gram1819 : Tree 11 := .close 19 0x321032542154429392a12130321093a832a8429682a58295a94392434351a25195a893a851a8
private theorem box17503_14_gram1819_checked : box17503_14_gram1819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1817_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1819_run (by decide +kernel)

def box17503_14_gram1817 : Tree 11 := .split 40 0xa285a25121a0429682959243a251425121a0321064a995a893a84296a285a94392434351a251425121a0321064a993a88295a94354a192a14351a251215095a893a853a851a850a854a1a381a941a031 8 10 (-58890198315323) box17503_14_gram1818 box17503_14_gram1819
private theorem box17503_14_gram1817_checked : box17503_14_gram1817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1816_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1817_run box17503_14_gram1817_left_eq box17503_14_gram1817_right_eq box17503_14_gram1818_checked box17503_14_gram1819_checked

private def box17503_14_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1816_right.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a993a853a8429654a192a1a251a9412150a31064a991a851a850a891a451a4a081a941a031))).map Grid.toRows)
private def box17503_14_gram1820_run0 : Option (Grid 11) := box17503_14_gram1820_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1820_run0_eq : (box17503_14_gram1816_right.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a993a853a8429654a192a1a251a9412150a31064a991a851a850a891a451a4a081a941a031)) = box17503_14_gram1820_run0 := by decide +kernel

private def box17503_14_gram1820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1820_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a993a853a8429654a192a1a251a9412150a31064a9))).map Grid.toRows)
private def box17503_14_gram1820_run8 : Option (Grid 11) := box17503_14_gram1820_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1820_run8_eq : (box17503_14_gram1820_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a993a853a8429654a192a1a251a9412150a31064a9)) = box17503_14_gram1820_run8 := by decide +kernel

private def box17503_14_gram1820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1820_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a993a853a8))).map Grid.toRows)
private def box17503_14_gram1820_run16 : Option (Grid 11) := box17503_14_gram1820_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1820_run16_eq : (box17503_14_gram1820_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a993a853a8)) = box17503_14_gram1820_run16 := by decide +kernel

private def box17503_14_gram1820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1820_run16.bind (run row17503Orientation.signs 4 0x3210325421544293))).map Grid.toRows)
private def box17503_14_gram1820_run24 : Option (Grid 11) := box17503_14_gram1820_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1820_run24_eq : (box17503_14_gram1820_run16.bind (run row17503Orientation.signs 4 0x3210325421544293)) = box17503_14_gram1820_run24 := by decide +kernel

private theorem box17503_14_gram1820_run : box17503_14_gram1816_right.bind (run row17503Orientation.signs 28 0x321032542154429392a14351a2512130321032a993a853a8429654a192a1a251a9412150a31064a991a851a850a891a451a4a081a941a031) = box17503_14_gram1820_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032542154429392a14351a2512130321032a993a853a8429654a192a1a251a9412150a31064a991a851a850a891a451a4a081a941a031 box17503_14_gram1820_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032542154429392a14351a2512130321032a993a853a8429654a192a1a251a9412150a31064a9 box17503_14_gram1820_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032542154429392a14351a2512130321032a993a853a8 box17503_14_gram1820_run16_eq (box17503_14_gram1820_run24_eq)))

def box17503_14_gram1820 : Tree 11 := .close 28 0x321032542154429392a14351a2512130321032a993a853a8429654a192a1a251a9412150a31064a991a851a850a891a451a4a081a941a031
private theorem box17503_14_gram1820_checked : box17503_14_gram1820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1816_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1820_run (by decide +kernel)

def box17503_14_gram1816 : Tree 11 := .split 8 0x503153a891a851a89543a3814381a081 1 10 (145188335813993) box17503_14_gram1817 box17503_14_gram1820
private theorem box17503_14_gram1816_checked : box17503_14_gram1816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1808_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1816_run box17503_14_gram1816_left_eq box17503_14_gram1816_right_eq box17503_14_gram1817_checked box17503_14_gram1820_checked

def box17503_14_gram1808 : Tree 11 := .split 6 0x903193a854a1a94153a851a8 1 8 (188687280159868) box17503_14_gram1809 box17503_14_gram1816
private theorem box17503_14_gram1808_checked : box17503_14_gram1808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1800_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1808_run box17503_14_gram1808_left_eq box17503_14_gram1808_right_eq box17503_14_gram1809_checked box17503_14_gram1816_checked

def box17503_14_gram1800 : Tree 11 := .split 6 0x54a1519891a451a484a1a371 8 10 (-65054350993799) box17503_14_gram1801 box17503_14_gram1808
theorem box17503_14_gram1800_checked : box17503_14_gram1800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1764_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1800_run box17503_14_gram1800_left_eq box17503_14_gram1800_right_eq box17503_14_gram1801_checked box17503_14_gram1808_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
