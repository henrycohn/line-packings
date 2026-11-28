module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box14299_1_start : Option (Grid 12) := box14299_1_startRows.map Grid.ofRows
private theorem box14299_1_start_eq : (some (angleStart row14299Pattern row14299Cuts (204526754952379, 204896190859312))) = box14299_1_start := by decide +kernel

private def box14299_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_start.bind (run row14299Orientation.signs 28 0x40312130431032104031213043103210a8714031a830213043103210508243a1a731a031403121303210b0978295a194a09343a1b0812130))).map Grid.toRows)
private def box14299_1_gram0_run0 : Option (Grid 12) := box14299_1_gram0_run0Rows.map Grid.ofRows
private theorem box14299_1_gram0_run0_eq : (box14299_1_start.bind (run row14299Orientation.signs 28 0x40312130431032104031213043103210a8714031a830213043103210508243a1a731a031403121303210b0978295a194a09343a1b0812130)) = box14299_1_gram0_run0 := by decide +kernel

private theorem box14299_1_gram0_run : box14299_1_start.bind (run row14299Orientation.signs 28 0x40312130431032104031213043103210a8714031a830213043103210508243a1a731a031403121303210b0978295a194a09343a1b0812130) = box14299_1_gram0_run0 :=
  box14299_1_gram0_run0_eq

private def box14299_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_1_gram0_run0 0 0 3 11 (-89584782315357) false).map Grid.toRows)
private def box14299_1_gram0_left : Option (Grid 12) := box14299_1_gram0_leftRows.map Grid.ofRows
private theorem box14299_1_gram0_left_eq : splitChild? row14299Orientation.signs box14299_1_gram0_run0 0 0 3 11 (-89584782315357) false = box14299_1_gram0_left := by decide +kernel

private def box14299_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_1_gram0_run0 0 0 3 11 (-89584782315357) true).map Grid.toRows)
private def box14299_1_gram0_right : Option (Grid 12) := box14299_1_gram0_rightRows.map Grid.ofRows
private theorem box14299_1_gram0_right_eq : splitChild? row14299Orientation.signs box14299_1_gram0_run0 0 0 3 11 (-89584782315357) true = box14299_1_gram0_right := by decide +kernel

private def box14299_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram0_left.bind (run row14299Orientation.signs 32 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0a5908250984072a6a895a0945084a7814081a27184b0a590984072a6a895a0945084a7814081a27184b0a590984072a6a895a09450845082a7814081a27184b0a590984072a6a895a0945084a781a281408184b0a59082509840b097a895a09450845082408184b0a5908250984070b9b0975084408184b070b9b09340314310))).map Grid.toRows)
private def box14299_1_gram1_run0 : Option (Grid 12) := box14299_1_gram1_run0Rows.map Grid.ofRows
private theorem box14299_1_gram1_run0_eq : (box14299_1_gram0_left.bind (run row14299Orientation.signs 32 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0a5908250984072a6a895a0945084a7814081a27184b0a590984072a6a895a0945084a7814081a27184b0a590984072a6a895a09450845082a7814081a27184b0a590984072a6a895a0945084a781a281408184b0a59082509840b097a895a09450845082408184b0a5908250984070b9b0975084408184b070b9b09340314310)) = box14299_1_gram1_run0 := by decide +kernel

private def box14299_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram1_run0.bind (run row14299Orientation.signs 32 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0a5908250984072a6a895a0945084a7814081a27184b0a590984072a6a895a0945084a7814081a27184b0a590984072a6a895a09450845082a7814081a27184b0))).map Grid.toRows)
private def box14299_1_gram1_run32 : Option (Grid 12) := box14299_1_gram1_run32Rows.map Grid.ofRows
private theorem box14299_1_gram1_run32_eq : (box14299_1_gram1_run0.bind (run row14299Orientation.signs 32 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0a5908250984072a6a895a0945084a7814081a27184b0a590984072a6a895a0945084a7814081a27184b0a590984072a6a895a09450845082a7814081a27184b0)) = box14299_1_gram1_run32 := by decide +kernel

private def box14299_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram1_run32.bind (run row14299Orientation.signs 32 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0))).map Grid.toRows)
private def box14299_1_gram1_run64 : Option (Grid 12) := box14299_1_gram1_run64Rows.map Grid.ofRows
private theorem box14299_1_gram1_run64_eq : (box14299_1_gram1_run32.bind (run row14299Orientation.signs 32 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0)) = box14299_1_gram1_run64 := by decide +kernel

private def box14299_1_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram1_run64.bind (run row14299Orientation.signs 2 0x53b972a6))).map Grid.toRows)
private def box14299_1_gram1_run96 : Option (Grid 12) := box14299_1_gram1_run96Rows.map Grid.ofRows
private theorem box14299_1_gram1_run96_eq : (box14299_1_gram1_run64.bind (run row14299Orientation.signs 2 0x53b972a6)) = box14299_1_gram1_run96 := by decide +kernel

private theorem box14299_1_gram1_run : box14299_1_gram0_left.bind (run row14299Orientation.signs 98 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0a5908250984072a6a895a0945084a7814081a27184b0a590984072a6a895a0945084a7814081a27184b0a590984072a6a895a09450845082a7814081a27184b0a590984072a6a895a0945084a781a281408184b0a59082509840b097a895a09450845082408184b0a5908250984070b9b0975084408184b070b9b09340314310) = box14299_1_gram1_run96 :=
  run_from_eq row14299Orientation.signs 32 66 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0a5908250984072a6a895a0945084a7814081a27184b0a590984072a6a895a0945084a7814081a27184b0a590984072a6a895a09450845082a7814081a27184b0a590984072a6a895a0945084a781a281408184b0a59082509840b097a895a09450845082408184b0a5908250984070b9b0975084408184b070b9b09340314310 box14299_1_gram1_run0_eq (run_from_eq row14299Orientation.signs 32 34 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0a5908250984072a6a895a0945084a7814081a27184b0a590984072a6a895a0945084a7814081a27184b0a590984072a6a895a09450845082a7814081a27184b0 box14299_1_gram1_run32_eq (run_from_eq row14299Orientation.signs 32 2 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0 box14299_1_gram1_run64_eq (box14299_1_gram1_run96_eq)))

private def box14299_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_1_gram1_run96 0 0 3 4 (87198838970550) false).map Grid.toRows)
private def box14299_1_gram1_left : Option (Grid 12) := box14299_1_gram1_leftRows.map Grid.ofRows
private theorem box14299_1_gram1_left_eq : splitChild? row14299Orientation.signs box14299_1_gram1_run96 0 0 3 4 (87198838970550) false = box14299_1_gram1_left := by decide +kernel

private def box14299_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_1_gram1_run96 0 0 3 4 (87198838970550) true).map Grid.toRows)
private def box14299_1_gram1_right : Option (Grid 12) := box14299_1_gram1_rightRows.map Grid.ofRows
private theorem box14299_1_gram1_right_eq : splitChild? row14299Orientation.signs box14299_1_gram1_run96 0 0 3 4 (87198838970550) true = box14299_1_gram1_right := by decide +kernel

private def box14299_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram1_left.bind (run row14299Orientation.signs 23 0x431040955094508490834083805243a184b082a09840a895a194a0945084a843a5439143a062a271403184b05340))).map Grid.toRows)
private def box14299_1_gram2_run0 : Option (Grid 12) := box14299_1_gram2_run0Rows.map Grid.ofRows
private theorem box14299_1_gram2_run0_eq : (box14299_1_gram1_left.bind (run row14299Orientation.signs 23 0x431040955094508490834083805243a184b082a09840a895a194a0945084a843a5439143a062a271403184b05340)) = box14299_1_gram2_run0 := by decide +kernel

private theorem box14299_1_gram2_run : box14299_1_gram1_left.bind (run row14299Orientation.signs 23 0x431040955094508490834083805243a184b082a09840a895a194a0945084a843a5439143a062a271403184b05340) = box14299_1_gram2_run0 :=
  box14299_1_gram2_run0_eq

def box14299_1_gram2 : Tree 12 := .close 23 0x431040955094508490834083805243a184b082a09840a895a194a0945084a843a5439143a062a271403184b05340
private theorem box14299_1_gram2_checked : box14299_1_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_1_gram2_run (by decide +kernel)

private def box14299_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram1_right.bind (run row14299Orientation.signs 6 0x805282a0a0945084a0624031))).map Grid.toRows)
private def box14299_1_gram3_run0 : Option (Grid 12) := box14299_1_gram3_run0Rows.map Grid.ofRows
private theorem box14299_1_gram3_run0_eq : (box14299_1_gram1_right.bind (run row14299Orientation.signs 6 0x805282a0a0945084a0624031)) = box14299_1_gram3_run0 := by decide +kernel

private theorem box14299_1_gram3_run : box14299_1_gram1_right.bind (run row14299Orientation.signs 6 0x805282a0a0945084a0624031) = box14299_1_gram3_run0 :=
  box14299_1_gram3_run0_eq

def box14299_1_gram3 : Tree 12 := .close 6 0x805282a0a0945084a0624031
private theorem box14299_1_gram3_checked : box14299_1_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_1_gram3_run (by decide +kernel)

def box14299_1_gram1 : Tree 12 := .split 98 0x53b972a660724081a27172a6a781a27172a6a895a781a27184b0a5909840b54072a6a895a09450845082a7814081a27184b0a59072a6a895a0945084a7814081a27184b0a5908250984072a6a895a0945084a7814081a27184b0a590984072a6a895a0945084a7814081a27184b0a590984072a6a895a09450845082a7814081a27184b0a590984072a6a895a0945084a781a281408184b0a59082509840b097a895a09450845082408184b0a5908250984070b9b0975084408184b070b9b09340314310 3 4 (87198838970550) box14299_1_gram2 box14299_1_gram3
private theorem box14299_1_gram1_checked : box14299_1_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_1_gram1_run box14299_1_gram1_left_eq box14299_1_gram1_right_eq box14299_1_gram2_checked box14299_1_gram3_checked

private def box14299_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram0_right.bind (run row14299Orientation.signs 1 0x4310))).map Grid.toRows)
private def box14299_1_gram4_run0 : Option (Grid 12) := box14299_1_gram4_run0Rows.map Grid.ofRows
private theorem box14299_1_gram4_run0_eq : (box14299_1_gram0_right.bind (run row14299Orientation.signs 1 0x4310)) = box14299_1_gram4_run0 := by decide +kernel

private theorem box14299_1_gram4_run : box14299_1_gram0_right.bind (run row14299Orientation.signs 1 0x4310) = box14299_1_gram4_run0 :=
  box14299_1_gram4_run0_eq

private def box14299_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_1_gram4_run0 0 0 3 4 (88548491728142) false).map Grid.toRows)
private def box14299_1_gram4_left : Option (Grid 12) := box14299_1_gram4_leftRows.map Grid.ofRows
private theorem box14299_1_gram4_left_eq : splitChild? row14299Orientation.signs box14299_1_gram4_run0 0 0 3 4 (88548491728142) false = box14299_1_gram4_left := by decide +kernel

private def box14299_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_1_gram4_run0 0 0 3 4 (88548491728142) true).map Grid.toRows)
private def box14299_1_gram4_right : Option (Grid 12) := box14299_1_gram4_rightRows.map Grid.ofRows
private theorem box14299_1_gram4_right_eq : splitChild? row14299Orientation.signs box14299_1_gram4_run0 0 0 3 4 (88548491728142) true = box14299_1_gram4_right := by decide +kernel

private def box14299_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram4_left.bind (run row14299Orientation.signs 32 0x82512130512082103210219772a69285508481a351939783a781a2718271a731403184b0984072a6a89581a3a543a781b081a271534072a6a895a39487b381a3a54343a1a781a271b34140315398b19772a6a895a3945394a194b184508487b38193a5439143b04343a1a781a731a23184909840a895a3945394a194a54391434031))).map Grid.toRows)
private def box14299_1_gram5_run0 : Option (Grid 12) := box14299_1_gram5_run0Rows.map Grid.ofRows
private theorem box14299_1_gram5_run0_eq : (box14299_1_gram4_left.bind (run row14299Orientation.signs 32 0x82512130512082103210219772a69285508481a351939783a781a2718271a731403184b0984072a6a89581a3a543a781b081a271534072a6a895a39487b381a3a54343a1a781a271b34140315398b19772a6a895a3945394a194b184508487b38193a5439143b04343a1a781a731a23184909840a895a3945394a194a54391434031)) = box14299_1_gram5_run0 := by decide +kernel

private def box14299_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram5_run0.bind (run row14299Orientation.signs 32 0x82512130512082103210219772a69285508481a351939783a781a2718271a731403184b0984072a6a89581a3a543a781b081a271534072a6a895a39487b381a3a543))).map Grid.toRows)
private def box14299_1_gram5_run32 : Option (Grid 12) := box14299_1_gram5_run32Rows.map Grid.ofRows
private theorem box14299_1_gram5_run32_eq : (box14299_1_gram5_run0.bind (run row14299Orientation.signs 32 0x82512130512082103210219772a69285508481a351939783a781a2718271a731403184b0984072a6a89581a3a543a781b081a271534072a6a895a39487b381a3a543)) = box14299_1_gram5_run32 := by decide +kernel

private def box14299_1_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram5_run32.bind (run row14299Orientation.signs 1 0x8251))).map Grid.toRows)
private def box14299_1_gram5_run64 : Option (Grid 12) := box14299_1_gram5_run64Rows.map Grid.ofRows
private theorem box14299_1_gram5_run64_eq : (box14299_1_gram5_run32.bind (run row14299Orientation.signs 1 0x8251)) = box14299_1_gram5_run64 := by decide +kernel

private theorem box14299_1_gram5_run : box14299_1_gram4_left.bind (run row14299Orientation.signs 65 0x82512130512082103210219772a69285508481a351939783a781a2718271a731403184b0984072a6a89581a3a543a781b081a271534072a6a895a39487b381a3a54343a1a781a271b34140315398b19772a6a895a3945394a194b184508487b38193a5439143b04343a1a781a731a23184909840a895a3945394a194a54391434031) = box14299_1_gram5_run64 :=
  run_from_eq row14299Orientation.signs 32 33 0x82512130512082103210219772a69285508481a351939783a781a2718271a731403184b0984072a6a89581a3a543a781b081a271534072a6a895a39487b381a3a54343a1a781a271b34140315398b19772a6a895a3945394a194b184508487b38193a5439143b04343a1a781a731a23184909840a895a3945394a194a54391434031 box14299_1_gram5_run0_eq (run_from_eq row14299Orientation.signs 32 1 0x82512130512082103210219772a69285508481a351939783a781a2718271a731403184b0984072a6a89581a3a543a781b081a271534072a6a895a39487b381a3a543 box14299_1_gram5_run32_eq (box14299_1_gram5_run64_eq))

def box14299_1_gram5 : Tree 12 := .close 65 0x82512130512082103210219772a69285508481a351939783a781a2718271a731403184b0984072a6a89581a3a543a781b081a271534072a6a895a39487b381a3a54343a1a781a271b34140315398b19772a6a895a3945394a194b184508487b38193a5439143b04343a1a781a731a23184909840a895a3945394a194a54391434031
private theorem box14299_1_gram5_checked : box14299_1_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box14299_1_gram5_run (by decide +kernel)

private def box14299_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_1_gram4_right.bind (run row14299Orientation.signs 23 0x703232a1218032708250723072a6a394a1945084a7837083a843914380435082a231403184304310a39480434031))).map Grid.toRows)
private def box14299_1_gram6_run0 : Option (Grid 12) := box14299_1_gram6_run0Rows.map Grid.ofRows
private theorem box14299_1_gram6_run0_eq : (box14299_1_gram4_right.bind (run row14299Orientation.signs 23 0x703232a1218032708250723072a6a394a1945084a7837083a843914380435082a231403184304310a39480434031)) = box14299_1_gram6_run0 := by decide +kernel

private theorem box14299_1_gram6_run : box14299_1_gram4_right.bind (run row14299Orientation.signs 23 0x703232a1218032708250723072a6a394a1945084a7837083a843914380435082a231403184304310a39480434031) = box14299_1_gram6_run0 :=
  box14299_1_gram6_run0_eq

def box14299_1_gram6 : Tree 12 := .close 23 0x703232a1218032708250723072a6a394a1945084a7837083a843914380435082a231403184304310a39480434031
private theorem box14299_1_gram6_checked : box14299_1_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_1_gram6_run (by decide +kernel)

def box14299_1_gram4 : Tree 12 := .split 1 0x4310 3 4 (88548491728142) box14299_1_gram5 box14299_1_gram6
private theorem box14299_1_gram4_checked : box14299_1_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_1_gram4_run box14299_1_gram4_left_eq box14299_1_gram4_right_eq box14299_1_gram5_checked box14299_1_gram6_checked

def box14299_1_gram0 : Tree 12 := .split 28 0x40312130431032104031213043103210a8714031a830213043103210508243a1a731a031403121303210b0978295a194a09343a1b0812130 3 11 (-89584782315357) box14299_1_gram1 box14299_1_gram4
private theorem box14299_1_gram0_checked : box14299_1_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_1_start = true :=
  Tree.checkToFrom_split_eq box14299_1_gram0_run box14299_1_gram0_left_eq box14299_1_gram0_right_eq box14299_1_gram1_checked box14299_1_gram4_checked

def box14299_1 : CoherenceTree 12 := .box box14299_1_gram0

theorem box14299_1_checked : box14299_1.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box14299_1_gram0)
    box14299_1_start_eq box14299_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
