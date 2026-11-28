module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1812_right.bind (run row17503Orientation.signs 6 0x91a851a891a4a08184318031))).map Grid.toRows)
private def box17503_11_gram1832_run0 : Option (Grid 11) := box17503_11_gram1832_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1832_run0_eq : (box17503_11_gram1812_right.bind (run row17503Orientation.signs 6 0x91a851a891a4a08184318031)) = box17503_11_gram1832_run0 := by decide +kernel

private theorem box17503_11_gram1832_run : box17503_11_gram1812_right.bind (run row17503Orientation.signs 6 0x91a851a891a4a08184318031) = box17503_11_gram1832_run0 :=
  box17503_11_gram1832_run0_eq

private def box17503_11_gram1832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1832_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1832_left : Option (Grid 11) := box17503_11_gram1832_leftRows.map Grid.ofRows
private theorem box17503_11_gram1832_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1832_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1832_left := by decide +kernel

private def box17503_11_gram1832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1832_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1832_right : Option (Grid 11) := box17503_11_gram1832_rightRows.map Grid.ofRows
private theorem box17503_11_gram1832_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1832_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1832_right := by decide +kernel

private def box17503_11_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1832_left.bind (run row17503Orientation.signs 8 0x954354a193a853a851a454a150a14381a941a31091a451a484a1a941a031))).map Grid.toRows)
private def box17503_11_gram1833_run0 : Option (Grid 11) := box17503_11_gram1833_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1833_run0_eq : (box17503_11_gram1832_left.bind (run row17503Orientation.signs 8 0x954354a193a853a851a454a150a14381a941a31091a451a484a1a941a031)) = box17503_11_gram1833_run0 := by decide +kernel

private def box17503_11_gram1833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1833_run0.bind (run row17503Orientation.signs 7 0x954354a193a853a851a454a150a1))).map Grid.toRows)
private def box17503_11_gram1833_run8 : Option (Grid 11) := box17503_11_gram1833_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1833_run8_eq : (box17503_11_gram1833_run0.bind (run row17503Orientation.signs 7 0x954354a193a853a851a454a150a1)) = box17503_11_gram1833_run8 := by decide +kernel

private theorem box17503_11_gram1833_run : box17503_11_gram1832_left.bind (run row17503Orientation.signs 15 0x954354a193a853a851a454a150a14381a941a31091a451a484a1a941a031) = box17503_11_gram1833_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x954354a193a853a851a454a150a14381a941a31091a451a484a1a941a031 box17503_11_gram1833_run0_eq (box17503_11_gram1833_run8_eq)

private def box17503_11_gram1833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1833_run8 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1833_left : Option (Grid 11) := box17503_11_gram1833_leftRows.map Grid.ofRows
private theorem box17503_11_gram1833_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1833_run8 0 0 8 10 (-62136645636466) false = box17503_11_gram1833_left := by decide +kernel

private def box17503_11_gram1833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1833_run8 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1833_right : Option (Grid 11) := box17503_11_gram1833_rightRows.map Grid.ofRows
private theorem box17503_11_gram1833_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1833_run8 0 0 8 10 (-62136645636466) true = box17503_11_gram1833_right := by decide +kernel

private def box17503_11_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1833_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251213064a932a88295928595a853a882a5a251a9412150a31091a851a850a8a081))).map Grid.toRows)
private def box17503_11_gram1834_run0 : Option (Grid 11) := box17503_11_gram1834_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1834_run0_eq : (box17503_11_gram1833_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251213064a932a88295928595a853a882a5a251a9412150a31091a851a850a8a081)) = box17503_11_gram1834_run0 := by decide +kernel

private def box17503_11_gram1834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1834_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251213064a932a88295928595a853a882a5))).map Grid.toRows)
private def box17503_11_gram1834_run8 : Option (Grid 11) := box17503_11_gram1834_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1834_run8_eq : (box17503_11_gram1834_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251213064a932a88295928595a853a882a5)) = box17503_11_gram1834_run8 := by decide +kernel

private def box17503_11_gram1834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1834_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251))).map Grid.toRows)
private def box17503_11_gram1834_run16 : Option (Grid 11) := box17503_11_gram1834_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1834_run16_eq : (box17503_11_gram1834_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251)) = box17503_11_gram1834_run16 := by decide +kernel

private def box17503_11_gram1834_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1834_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130))).map Grid.toRows)
private def box17503_11_gram1834_run24 : Option (Grid 11) := box17503_11_gram1834_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1834_run24_eq : (box17503_11_gram1834_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130)) = box17503_11_gram1834_run24 := by decide +kernel

private def box17503_11_gram1834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1834_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_11_gram1834_run32 : Option (Grid 11) := box17503_11_gram1834_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1834_run32_eq : (box17503_11_gram1834_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_11_gram1834_run32 := by decide +kernel

private theorem box17503_11_gram1834_run : box17503_11_gram1833_left.bind (run row17503Orientation.signs 33 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251213064a932a88295928595a853a882a5a251a9412150a31091a851a850a8a081) = box17503_11_gram1834_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251213064a932a88295928595a853a882a5a251a9412150a31091a851a850a8a081 box17503_11_gram1834_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251213064a932a88295928595a853a882a5 box17503_11_gram1834_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251 box17503_11_gram1834_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43294429392a14351a25142512130 box17503_11_gram1834_run24_eq (box17503_11_gram1834_run32_eq))))

def box17503_11_gram1834 : Tree 11 := .close 33 0x321021a43294429392a14351a25142512130321093a832a84296a28554a192a1a251213064a932a88295928595a853a882a5a251a9412150a31091a851a850a8a081
private theorem box17503_11_gram1834_checked : box17503_11_gram1834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1833_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1834_run (by decide +kernel)

private def box17503_11_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1833_right.bind (run row17503Orientation.signs 5 0x84a554a151a454a151a8))).map Grid.toRows)
private def box17503_11_gram1835_run0 : Option (Grid 11) := box17503_11_gram1835_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1835_run0_eq : (box17503_11_gram1833_right.bind (run row17503Orientation.signs 5 0x84a554a151a454a151a8)) = box17503_11_gram1835_run0 := by decide +kernel

private theorem box17503_11_gram1835_run : box17503_11_gram1833_right.bind (run row17503Orientation.signs 5 0x84a554a151a454a151a8) = box17503_11_gram1835_run0 :=
  box17503_11_gram1835_run0_eq

private def box17503_11_gram1835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1835_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1835_left : Option (Grid 11) := box17503_11_gram1835_leftRows.map Grid.ofRows
private theorem box17503_11_gram1835_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1835_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1835_left := by decide +kernel

private def box17503_11_gram1835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1835_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1835_right : Option (Grid 11) := box17503_11_gram1835_rightRows.map Grid.ofRows
private theorem box17503_11_gram1835_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1835_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1835_right := by decide +kernel

private def box17503_11_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1835_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943438193a851a884a1a3818031))).map Grid.toRows)
private def box17503_11_gram1836_run0 : Option (Grid 11) := box17503_11_gram1836_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1836_run0_eq : (box17503_11_gram1835_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943438193a851a884a1a3818031)) = box17503_11_gram1836_run0 := by decide +kernel

private def box17503_11_gram1836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1836_run0.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_11_gram1836_run8 : Option (Grid 11) := box17503_11_gram1836_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1836_run8_eq : (box17503_11_gram1836_run0.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_11_gram1836_run8 := by decide +kernel

private theorem box17503_11_gram1836_run : box17503_11_gram1835_left.bind (run row17503Orientation.signs 10 0x93a8a94393a8a943438193a851a884a1a3818031) = box17503_11_gram1836_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a94393a8a943438193a851a884a1a3818031 box17503_11_gram1836_run0_eq (box17503_11_gram1836_run8_eq)

private def box17503_11_gram1836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1836_run8 0 0 1 10 (155709010922258) false).map Grid.toRows)
private def box17503_11_gram1836_left : Option (Grid 11) := box17503_11_gram1836_leftRows.map Grid.ofRows
private theorem box17503_11_gram1836_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1836_run8 0 0 1 10 (155709010922258) false = box17503_11_gram1836_left := by decide +kernel

private def box17503_11_gram1836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1836_run8 0 0 1 10 (155709010922258) true).map Grid.toRows)
private def box17503_11_gram1836_right : Option (Grid 11) := box17503_11_gram1836_rightRows.map Grid.ofRows
private theorem box17503_11_gram1836_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1836_run8 0 0 1 10 (155709010922258) true = box17503_11_gram1836_right := by decide +kernel

private def box17503_11_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1836_left.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a94354a14381a251215095a893a851a850a882a551a4a94384a154a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1837_run0 : Option (Grid 11) := box17503_11_gram1837_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1837_run0_eq : (box17503_11_gram1836_left.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a94354a14381a251215095a893a851a850a882a551a4a94384a154a1a381a081a251)) = box17503_11_gram1837_run0 := by decide +kernel

private def box17503_11_gram1837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1837_run0.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a94354a14381a251215095a893a851a850a8))).map Grid.toRows)
private def box17503_11_gram1837_run8 : Option (Grid 11) := box17503_11_gram1837_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1837_run8_eq : (box17503_11_gram1837_run0.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a94354a14381a251215095a893a851a850a8)) = box17503_11_gram1837_run8 := by decide +kernel

private def box17503_11_gram1837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1837_run8.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a943))).map Grid.toRows)
private def box17503_11_gram1837_run16 : Option (Grid 11) := box17503_11_gram1837_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1837_run16_eq : (box17503_11_gram1837_run8.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a943)) = box17503_11_gram1837_run16 := by decide +kernel

private def box17503_11_gram1837_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1837_run16.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a2512150))).map Grid.toRows)
private def box17503_11_gram1837_run24 : Option (Grid 11) := box17503_11_gram1837_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1837_run24_eq : (box17503_11_gram1837_run16.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a2512150)) = box17503_11_gram1837_run24 := by decide +kernel

private def box17503_11_gram1837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1837_run24.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a8))).map Grid.toRows)
private def box17503_11_gram1837_run32 : Option (Grid 11) := box17503_11_gram1837_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1837_run32_eq : (box17503_11_gram1837_run24.bind (run row17503Orientation.signs 8 0x321032942154429392a1a25142512130321093a832a8)) = box17503_11_gram1837_run32 := by decide +kernel

private def box17503_11_gram1837_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1837_run32.bind (run row17503Orientation.signs 3 0x321032942154))).map Grid.toRows)
private def box17503_11_gram1837_run40 : Option (Grid 11) := box17503_11_gram1837_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1837_run40_eq : (box17503_11_gram1837_run32.bind (run row17503Orientation.signs 3 0x321032942154)) = box17503_11_gram1837_run40 := by decide +kernel

private theorem box17503_11_gram1837_run : box17503_11_gram1836_left.bind (run row17503Orientation.signs 43 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a94354a14381a251215095a893a851a850a882a551a4a94384a154a1a381a081a251) = box17503_11_gram1837_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a94354a14381a251215095a893a851a850a882a551a4a94384a154a1a381a081a251 box17503_11_gram1837_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a94354a14381a251215095a893a851a850a8 box17503_11_gram1837_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a943 box17503_11_gram1837_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a2512150 box17503_11_gram1837_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032942154429392a1a25142512130321093a832a8 box17503_11_gram1837_run32_eq (box17503_11_gram1837_run40_eq)))))

def box17503_11_gram1837 : Tree 11 := .close 43 0x321032942154429392a1a25142512130321093a832a842968295a285928591a4a943a251215064a995a893a882a58295928551a4a94354a14381a251215095a893a851a850a882a551a4a94384a154a1a381a081a251
private theorem box17503_11_gram1837_checked : box17503_11_gram1837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1836_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1837_run (by decide +kernel)

private def box17503_11_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1836_right.bind (run row17503Orientation.signs 8 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a2514251215064a995a893a853a891a851a850a851a4a94354a140a1a381a081a031))).map Grid.toRows)
private def box17503_11_gram1838_run0 : Option (Grid 11) := box17503_11_gram1838_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1838_run0_eq : (box17503_11_gram1836_right.bind (run row17503Orientation.signs 8 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a2514251215064a995a893a853a891a851a850a851a4a94354a140a1a381a081a031)) = box17503_11_gram1838_run0 := by decide +kernel

private def box17503_11_gram1838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1838_run0.bind (run row17503Orientation.signs 8 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a2514251215064a995a893a853a891a851a8))).map Grid.toRows)
private def box17503_11_gram1838_run8 : Option (Grid 11) := box17503_11_gram1838_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1838_run8_eq : (box17503_11_gram1838_run0.bind (run row17503Orientation.signs 8 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a2514251215064a995a893a853a891a851a8)) = box17503_11_gram1838_run8 := by decide +kernel

private def box17503_11_gram1838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1838_run8.bind (run row17503Orientation.signs 8 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a251))).map Grid.toRows)
private def box17503_11_gram1838_run16 : Option (Grid 11) := box17503_11_gram1838_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1838_run16_eq : (box17503_11_gram1838_run8.bind (run row17503Orientation.signs 8 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a251)) = box17503_11_gram1838_run16 := by decide +kernel

private def box17503_11_gram1838_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1838_run16.bind (run row17503Orientation.signs 8 0x205442935092905254a192a1a251903150212130321093a832a8429682a5))).map Grid.toRows)
private def box17503_11_gram1838_run24 : Option (Grid 11) := box17503_11_gram1838_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1838_run24_eq : (box17503_11_gram1838_run16.bind (run row17503Orientation.signs 8 0x205442935092905254a192a1a251903150212130321093a832a8429682a5)) = box17503_11_gram1838_run24 := by decide +kernel

private def box17503_11_gram1838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1838_run24.bind (run row17503Orientation.signs 7 0x205442935092905254a192a1a251))).map Grid.toRows)
private def box17503_11_gram1838_run32 : Option (Grid 11) := box17503_11_gram1838_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1838_run32_eq : (box17503_11_gram1838_run24.bind (run row17503Orientation.signs 7 0x205442935092905254a192a1a251)) = box17503_11_gram1838_run32 := by decide +kernel

private theorem box17503_11_gram1838_run : box17503_11_gram1836_right.bind (run row17503Orientation.signs 39 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a2514251215064a995a893a853a891a851a850a851a4a94354a140a1a381a081a031) = box17503_11_gram1838_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a2514251215064a995a893a853a891a851a850a851a4a94354a140a1a381a081a031 box17503_11_gram1838_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a2514251215064a995a893a853a891a851a8 box17503_11_gram1838_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a251 box17503_11_gram1838_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x205442935092905254a192a1a251903150212130321093a832a8429682a5 box17503_11_gram1838_run24_eq (box17503_11_gram1838_run32_eq))))

def box17503_11_gram1838 : Tree 11 := .close 39 0x205442935092905254a192a1a251903150212130321093a832a8429682a5829591a451a492a3a94354a14351a2514251215064a995a893a853a891a851a850a851a4a94354a140a1a381a081a031
private theorem box17503_11_gram1838_checked : box17503_11_gram1838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1836_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1838_run (by decide +kernel)

def box17503_11_gram1836 : Tree 11 := .split 10 0x93a8a94393a8a943438193a851a884a1a3818031 1 10 (155709010922258) box17503_11_gram1837 box17503_11_gram1838
private theorem box17503_11_gram1836_checked : box17503_11_gram1836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1835_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1836_run box17503_11_gram1836_left_eq box17503_11_gram1836_right_eq box17503_11_gram1837_checked box17503_11_gram1838_checked

private def box17503_11_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1835_right.bind (run row17503Orientation.signs 8 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3a9434351a2512150a31064a993a853a851a850a8a943a3814381a08184318031))).map Grid.toRows)
private def box17503_11_gram1839_run0 : Option (Grid 11) := box17503_11_gram1839_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1839_run0_eq : (box17503_11_gram1835_right.bind (run row17503Orientation.signs 8 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3a9434351a2512150a31064a993a853a851a850a8a943a3814381a08184318031)) = box17503_11_gram1839_run0 := by decide +kernel

private def box17503_11_gram1839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1839_run0.bind (run row17503Orientation.signs 8 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3a9434351a2512150a31064a993a853a8))).map Grid.toRows)
private def box17503_11_gram1839_run8 : Option (Grid 11) := box17503_11_gram1839_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1839_run8_eq : (box17503_11_gram1839_run0.bind (run row17503Orientation.signs 8 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3a9434351a2512150a31064a993a853a8)) = box17503_11_gram1839_run8 := by decide +kernel

private def box17503_11_gram1839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1839_run8.bind (run row17503Orientation.signs 8 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3))).map Grid.toRows)
private def box17503_11_gram1839_run16 : Option (Grid 11) := box17503_11_gram1839_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1839_run16_eq : (box17503_11_gram1839_run8.bind (run row17503Orientation.signs 8 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3)) = box17503_11_gram1839_run16 := by decide +kernel

private def box17503_11_gram1839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1839_run16.bind (run row17503Orientation.signs 6 0x21a4a2934293a25192514251))).map Grid.toRows)
private def box17503_11_gram1839_run24 : Option (Grid 11) := box17503_11_gram1839_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1839_run24_eq : (box17503_11_gram1839_run16.bind (run row17503Orientation.signs 6 0x21a4a2934293a25192514251)) = box17503_11_gram1839_run24 := by decide +kernel

private theorem box17503_11_gram1839_run : box17503_11_gram1835_right.bind (run row17503Orientation.signs 30 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3a9434351a2512150a31064a993a853a851a850a8a943a3814381a08184318031) = box17503_11_gram1839_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3a9434351a2512150a31064a993a853a851a850a8a943a3814381a08184318031 box17503_11_gram1839_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3a9434351a2512150a31064a993a853a8 box17503_11_gram1839_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3 box17503_11_gram1839_run16_eq (box17503_11_gram1839_run24_eq)))

def box17503_11_gram1839 : Tree 11 := .close 30 0x21a4a2934293a251925142512130321032a995a893a8429691a492a3a9434351a2512150a31064a993a853a851a850a8a943a3814381a08184318031
private theorem box17503_11_gram1839_checked : box17503_11_gram1839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1835_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1839_run (by decide +kernel)

def box17503_11_gram1835 : Tree 11 := .split 5 0x84a554a151a454a151a8 1 8 (187267179800668) box17503_11_gram1836 box17503_11_gram1839
private theorem box17503_11_gram1835_checked : box17503_11_gram1835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1833_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1835_run box17503_11_gram1835_left_eq box17503_11_gram1835_right_eq box17503_11_gram1836_checked box17503_11_gram1839_checked

def box17503_11_gram1833 : Tree 11 := .split 15 0x954354a193a853a851a454a150a14381a941a31091a451a484a1a941a031 8 10 (-62136645636466) box17503_11_gram1834 box17503_11_gram1835
private theorem box17503_11_gram1833_checked : box17503_11_gram1833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1832_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1833_run box17503_11_gram1833_left_eq box17503_11_gram1833_right_eq box17503_11_gram1834_checked box17503_11_gram1835_checked

private def box17503_11_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1832_right.bind (run row17503Orientation.signs 8 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a8519891a451a495a354a1a941a31093a853a891a891a451a487a1a381a081a941a031))).map Grid.toRows)
private def box17503_11_gram1840_run0 : Option (Grid 11) := box17503_11_gram1840_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1840_run0_eq : (box17503_11_gram1832_right.bind (run row17503Orientation.signs 8 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a8519891a451a495a354a1a941a31093a853a891a891a451a487a1a381a081a941a031)) = box17503_11_gram1840_run0 := by decide +kernel

private def box17503_11_gram1840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1840_run0.bind (run row17503Orientation.signs 8 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a8519891a451a495a354a1a941a31093a853a8))).map Grid.toRows)
private def box17503_11_gram1840_run8 : Option (Grid 11) := box17503_11_gram1840_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1840_run8_eq : (box17503_11_gram1840_run0.bind (run row17503Orientation.signs 8 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a8519891a451a495a354a1a941a31093a853a8)) = box17503_11_gram1840_run8 := by decide +kernel

private def box17503_11_gram1840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1840_run8.bind (run row17503Orientation.signs 8 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a85198))).map Grid.toRows)
private def box17503_11_gram1840_run16 : Option (Grid 11) := box17503_11_gram1840_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1840_run16_eq : (box17503_11_gram1840_run8.bind (run row17503Orientation.signs 8 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a85198)) = box17503_11_gram1840_run16 := by decide +kernel

private def box17503_11_gram1840_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1840_run16.bind (run row17503Orientation.signs 8 0xa25132108295215064a995a8a941503191a451a454a1a94191a4))).map Grid.toRows)
private def box17503_11_gram1840_run24 : Option (Grid 11) := box17503_11_gram1840_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1840_run24_eq : (box17503_11_gram1840_run16.bind (run row17503Orientation.signs 8 0xa25132108295215064a995a8a941503191a451a454a1a94191a4)) = box17503_11_gram1840_run24 := by decide +kernel

private def box17503_11_gram1840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1840_run24.bind (run row17503Orientation.signs 5 0xa25132108295215064a9))).map Grid.toRows)
private def box17503_11_gram1840_run32 : Option (Grid 11) := box17503_11_gram1840_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1840_run32_eq : (box17503_11_gram1840_run24.bind (run row17503Orientation.signs 5 0xa25132108295215064a9)) = box17503_11_gram1840_run32 := by decide +kernel

private theorem box17503_11_gram1840_run : box17503_11_gram1832_right.bind (run row17503Orientation.signs 37 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a8519891a451a495a354a1a941a31093a853a891a891a451a487a1a381a081a941a031) = box17503_11_gram1840_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a8519891a451a495a354a1a941a31093a853a891a891a451a487a1a381a081a941a031 box17503_11_gram1840_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a8519891a451a495a354a1a941a31093a853a8 box17503_11_gram1840_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a85198 box17503_11_gram1840_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa25132108295215064a995a8a941503191a451a454a1a94191a4 box17503_11_gram1840_run24_eq (box17503_11_gram1840_run32_eq))))

private def box17503_11_gram1840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1840_run32 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1840_left : Option (Grid 11) := box17503_11_gram1840_leftRows.map Grid.ofRows
private theorem box17503_11_gram1840_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1840_run32 0 0 8 10 (-62136645636466) false = box17503_11_gram1840_left := by decide +kernel

private def box17503_11_gram1840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1840_run32 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1840_right : Option (Grid 11) := box17503_11_gram1840_rightRows.map Grid.ofRows
private theorem box17503_11_gram1840_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1840_run32 0 0 8 10 (-62136645636466) true = box17503_11_gram1840_right := by decide +kernel

private def box17503_11_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1840_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a9412130a31093a832a891a851a8a198a285a081))).map Grid.toRows)
private def box17503_11_gram1841_run0 : Option (Grid 11) := box17503_11_gram1841_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1841_run0_eq : (box17503_11_gram1840_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a9412130a31093a832a891a851a8a198a285a081)) = box17503_11_gram1841_run0 := by decide +kernel

private def box17503_11_gram1841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1841_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a9412130))).map Grid.toRows)
private def box17503_11_gram1841_run8 : Option (Grid 11) := box17503_11_gram1841_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1841_run8_eq : (box17503_11_gram1841_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a9412130)) = box17503_11_gram1841_run8 := by decide +kernel

private theorem box17503_11_gram1841_run : box17503_11_gram1840_left.bind (run row17503Orientation.signs 16 0x321032a921a993a8a293a251a9412130a31093a832a891a851a8a198a285a081) = box17503_11_gram1841_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a8a293a251a9412130a31093a832a891a851a8a198a285a081 box17503_11_gram1841_run0_eq (box17503_11_gram1841_run8_eq)

def box17503_11_gram1841 : Tree 11 := .close 16 0x321032a921a993a8a293a251a9412130a31093a832a891a851a8a198a285a081
private theorem box17503_11_gram1841_checked : box17503_11_gram1841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1840_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1841_run (by decide +kernel)

private def box17503_11_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1840_right.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351a25190315031213097a895a875a893a853a832a891a861a851a882a5a28587a3))).map Grid.toRows)
private def box17503_11_gram1842_run0 : Option (Grid 11) := box17503_11_gram1842_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1842_run0_eq : (box17503_11_gram1840_right.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351a25190315031213097a895a875a893a853a832a891a861a851a882a5a28587a3)) = box17503_11_gram1842_run0 := by decide +kernel

private def box17503_11_gram1842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1842_run0.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351a25190315031213097a895a875a893a8))).map Grid.toRows)
private def box17503_11_gram1842_run8 : Option (Grid 11) := box17503_11_gram1842_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1842_run8_eq : (box17503_11_gram1842_run0.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351a25190315031213097a895a875a893a8)) = box17503_11_gram1842_run8 := by decide +kernel

private def box17503_11_gram1842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1842_run8.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351))).map Grid.toRows)
private def box17503_11_gram1842_run16 : Option (Grid 11) := box17503_11_gram1842_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1842_run16_eq : (box17503_11_gram1842_run8.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351)) = box17503_11_gram1842_run16 := by decide +kernel

private def box17503_11_gram1842_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1842_run16.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a4))).map Grid.toRows)
private def box17503_11_gram1842_run24 : Option (Grid 11) := box17503_11_gram1842_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1842_run24_eq : (box17503_11_gram1842_run16.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a4)) = box17503_11_gram1842_run24 := by decide +kernel

private def box17503_11_gram1842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1842_run24.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a8))).map Grid.toRows)
private def box17503_11_gram1842_run32 : Option (Grid 11) := box17503_11_gram1842_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1842_run32_eq : (box17503_11_gram1842_run24.bind (run row17503Orientation.signs 8 0x6192615292a1a291a25191302130321093a8)) = box17503_11_gram1842_run32 := by decide +kernel

private def box17503_11_gram1842_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1842_run32.bind (run row17503Orientation.signs 1 0x6192))).map Grid.toRows)
private def box17503_11_gram1842_run40 : Option (Grid 11) := box17503_11_gram1842_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1842_run40_eq : (box17503_11_gram1842_run32.bind (run row17503Orientation.signs 1 0x6192)) = box17503_11_gram1842_run40 := by decide +kernel

private theorem box17503_11_gram1842_run : box17503_11_gram1840_right.bind (run row17503Orientation.signs 41 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351a25190315031213097a895a875a893a853a832a891a861a851a882a5a28587a3) = box17503_11_gram1842_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351a25190315031213097a895a875a893a853a832a891a861a851a882a5a28587a3 box17503_11_gram1842_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351a25190315031213097a895a875a893a8 box17503_11_gram1842_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351 box17503_11_gram1842_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a4 box17503_11_gram1842_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x6192615292a1a291a25191302130321093a8 box17503_11_gram1842_run32_eq (box17503_11_gram1842_run40_eq)))))

def box17503_11_gram1842 : Tree 11 := .close 41 0x6192615292a1a291a25191302130321093a832a8659886a7a69782a5829591a451a46194a293a943905254a192a165714351a25190315031213097a895a875a893a853a832a891a861a851a882a5a28587a3
private theorem box17503_11_gram1842_checked : box17503_11_gram1842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1840_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1842_run (by decide +kernel)

def box17503_11_gram1840 : Tree 11 := .split 37 0xa25132108295215064a995a8a941503191a451a454a1a94191a451a492a354a1a251a94193a853a8519891a451a495a354a1a941a31093a853a891a891a451a487a1a381a081a941a031 8 10 (-62136645636466) box17503_11_gram1841 box17503_11_gram1842
private theorem box17503_11_gram1840_checked : box17503_11_gram1840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1832_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1840_run box17503_11_gram1840_left_eq box17503_11_gram1840_right_eq box17503_11_gram1841_checked box17503_11_gram1842_checked

def box17503_11_gram1832 : Tree 11 := .split 6 0x91a851a891a4a08184318031 1 10 (161947168607978) box17503_11_gram1833 box17503_11_gram1840
theorem box17503_11_gram1832_checked : box17503_11_gram1832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1812_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1832_run box17503_11_gram1832_left_eq box17503_11_gram1832_right_eq box17503_11_gram1833_checked box17503_11_gram1840_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
