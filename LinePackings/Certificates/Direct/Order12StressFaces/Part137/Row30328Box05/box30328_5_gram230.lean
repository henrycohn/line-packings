module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram229_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_5_gram230_run0 : Option (Grid 12) := box30328_5_gram230_run0Rows.map Grid.ofRows
private theorem box30328_5_gram230_run0_eq : (box30328_5_gram229_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_5_gram230_run0 := by decide +kernel

private theorem box30328_5_gram230_run : box30328_5_gram229_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_5_gram230_run0 :=
  box30328_5_gram230_run0_eq

private def box30328_5_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram230_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram230_left : Option (Grid 12) := box30328_5_gram230_leftRows.map Grid.ofRows
private theorem box30328_5_gram230_left_eq : splitChild? row30328Orientation.signs box30328_5_gram230_run0 0 0 0 7 (134169114948800) false = box30328_5_gram230_left := by decide +kernel

private def box30328_5_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram230_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram230_right : Option (Grid 12) := box30328_5_gram230_rightRows.map Grid.ofRows
private theorem box30328_5_gram230_right_eq : splitChild? row30328Orientation.signs box30328_5_gram230_run0 0 0 0 7 (134169114948800) true = box30328_5_gram230_right := by decide +kernel

private def box30328_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram230_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a07120a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_5_gram231_run0 : Option (Grid 12) := box30328_5_gram231_run0Rows.map Grid.ofRows
private theorem box30328_5_gram231_run0_eq : (box30328_5_gram230_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a07120a07272a0a07272a0a072)) = box30328_5_gram231_run0 := by decide +kernel

private theorem box30328_5_gram231_run : box30328_5_gram230_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a07120a07272a0a07272a0a072) = box30328_5_gram231_run0 :=
  box30328_5_gram231_run0_eq

private def box30328_5_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram231_run0 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram231_left : Option (Grid 12) := box30328_5_gram231_leftRows.map Grid.ofRows
private theorem box30328_5_gram231_left_eq : splitChild? row30328Orientation.signs box30328_5_gram231_run0 0 0 5 7 (-136654405605973) false = box30328_5_gram231_left := by decide +kernel

private def box30328_5_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram231_run0 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram231_right : Option (Grid 12) := box30328_5_gram231_rightRows.map Grid.ofRows
private theorem box30328_5_gram231_right_eq : splitChild? row30328Orientation.signs box30328_5_gram231_run0 0 0 5 7 (-136654405605973) true = box30328_5_gram231_right := by decide +kernel

private def box30328_5_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram231_left.bind (run row30328Orientation.signs 11 0x72a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_5_gram232_run0 : Option (Grid 12) := box30328_5_gram232_run0Rows.map Grid.ofRows
private theorem box30328_5_gram232_run0_eq : (box30328_5_gram231_left.bind (run row30328Orientation.signs 11 0x72a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0)) = box30328_5_gram232_run0 := by decide +kernel

private theorem box30328_5_gram232_run : box30328_5_gram231_left.bind (run row30328Orientation.signs 11 0x72a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0) = box30328_5_gram232_run0 :=
  box30328_5_gram232_run0_eq

private def box30328_5_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram232_run0 0 0 0 5 (122381268963715) false).map Grid.toRows)
private def box30328_5_gram232_left : Option (Grid 12) := box30328_5_gram232_leftRows.map Grid.ofRows
private theorem box30328_5_gram232_left_eq : splitChild? row30328Orientation.signs box30328_5_gram232_run0 0 0 0 5 (122381268963715) false = box30328_5_gram232_left := by decide +kernel

private def box30328_5_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram232_run0 0 0 0 5 (122381268963715) true).map Grid.toRows)
private def box30328_5_gram232_right : Option (Grid 12) := box30328_5_gram232_rightRows.map Grid.ofRows
private theorem box30328_5_gram232_right_eq : splitChild? row30328Orientation.signs box30328_5_gram232_run0 0 0 0 5 (122381268963715) true = box30328_5_gram232_right := by decide +kernel

private def box30328_5_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram232_left.bind (run row30328Orientation.signs 32 0x827686758753825365b082305320321053b7b07331726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17271202150))).map Grid.toRows)
private def box30328_5_gram233_run0 : Option (Grid 12) := box30328_5_gram233_run0Rows.map Grid.ofRows
private theorem box30328_5_gram233_run0_eq : (box30328_5_gram232_left.bind (run row30328Orientation.signs 32 0x827686758753825365b082305320321053b7b07331726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17271202150)) = box30328_5_gram233_run0 := by decide +kernel

private def box30328_5_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram233_run0.bind (run row30328Orientation.signs 1 0x8276))).map Grid.toRows)
private def box30328_5_gram233_run32 : Option (Grid 12) := box30328_5_gram233_run32Rows.map Grid.ofRows
private theorem box30328_5_gram233_run32_eq : (box30328_5_gram233_run0.bind (run row30328Orientation.signs 1 0x8276)) = box30328_5_gram233_run32 := by decide +kernel

private theorem box30328_5_gram233_run : box30328_5_gram232_left.bind (run row30328Orientation.signs 33 0x827686758753825365b082305320321053b7b07331726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17271202150) = box30328_5_gram233_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x827686758753825365b082305320321053b7b07331726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17271202150 box30328_5_gram233_run0_eq (box30328_5_gram233_run32_eq)

def box30328_5_gram233 : Tree 12 := .close 33 0x827686758753825365b082305320321053b7b07331726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17271202150
private theorem box30328_5_gram233_checked : box30328_5_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram232_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram233_run (by decide +kernel)

private def box30328_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram232_right.bind (run row30328Orientation.signs 32 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310531053b772b5b073a17231726072b052b3a07130b21072103210a0b571a5b073a372a1723172b052a051b3a0b21072103210a0b571a5b073a372a1723172b052b271b3a032707210a0b571a5a372a172b052b271a05172a0a0b571a5b0a5b3a2a372a172b052b271a051327071a5a17272a071203120a0b571a5a172b0522150))).map Grid.toRows)
private def box30328_5_gram234_run0 : Option (Grid 12) := box30328_5_gram234_run0Rows.map Grid.ofRows
private theorem box30328_5_gram234_run0_eq : (box30328_5_gram232_right.bind (run row30328Orientation.signs 32 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310531053b772b5b073a17231726072b052b3a07130b21072103210a0b571a5b073a372a1723172b052a051b3a0b21072103210a0b571a5b073a372a1723172b052b271b3a032707210a0b571a5a372a172b052b271a05172a0a0b571a5b0a5b3a2a372a172b052b271a051327071a5a17272a071203120a0b571a5a172b0522150)) = box30328_5_gram234_run0 := by decide +kernel

private def box30328_5_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram234_run0.bind (run row30328Orientation.signs 32 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310531053b772b5b073a17231726072b052b3a07130b21072103210a0b571a5b073a372a1723172b052a051b3a0b21072103210a0b571a5b073a372a1723172b052))).map Grid.toRows)
private def box30328_5_gram234_run32 : Option (Grid 12) := box30328_5_gram234_run32Rows.map Grid.ofRows
private theorem box30328_5_gram234_run32_eq : (box30328_5_gram234_run0.bind (run row30328Orientation.signs 32 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310531053b772b5b073a17231726072b052b3a07130b21072103210a0b571a5b073a372a1723172b052a051b3a0b21072103210a0b571a5b073a372a1723172b052)) = box30328_5_gram234_run32 := by decide +kernel

private def box30328_5_gram234_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram234_run32.bind (run row30328Orientation.signs 25 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310))).map Grid.toRows)
private def box30328_5_gram234_run64 : Option (Grid 12) := box30328_5_gram234_run64Rows.map Grid.ofRows
private theorem box30328_5_gram234_run64_eq : (box30328_5_gram234_run32.bind (run row30328Orientation.signs 25 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310)) = box30328_5_gram234_run64 := by decide +kernel

private theorem box30328_5_gram234_run : box30328_5_gram232_right.bind (run row30328Orientation.signs 89 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310531053b772b5b073a17231726072b052b3a07130b21072103210a0b571a5b073a372a1723172b052a051b3a0b21072103210a0b571a5b073a372a1723172b052b271b3a032707210a0b571a5a372a172b052b271a05172a0a0b571a5b0a5b3a2a372a172b052b271a051327071a5a17272a071203120a0b571a5a172b0522150) = box30328_5_gram234_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310531053b772b5b073a17231726072b052b3a07130b21072103210a0b571a5b073a372a1723172b052a051b3a0b21072103210a0b571a5b073a372a1723172b052b271b3a032707210a0b571a5a372a172b052b271a05172a0a0b571a5b0a5b3a2a372a172b052b271a051327071a5a17272a071203120a0b571a5a172b0522150 box30328_5_gram234_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310531053b772b5b073a17231726072b052b3a07130b21072103210a0b571a5b073a372a1723172b052a051b3a0b21072103210a0b571a5b073a372a1723172b052 box30328_5_gram234_run32_eq (box30328_5_gram234_run64_eq))

def box30328_5_gram234 : Tree 12 := .close 89 0x863286b086506520321063b8608782b6827686738753825380536372315053107210321053b771a5a175315082307130b310531053b772b5b073a17231726072b052b3a07130b21072103210a0b571a5b073a372a1723172b052a051b3a0b21072103210a0b571a5b073a372a1723172b052b271b3a032707210a0b571a5a372a172b052b271a05172a0a0b571a5b0a5b3a2a372a172b052b271a051327071a5a17272a071203120a0b571a5a172b0522150
private theorem box30328_5_gram234_checked : box30328_5_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram234_run (by decide +kernel)

def box30328_5_gram232 : Tree 12 := .split 11 0x72a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0 0 5 (122381268963715) box30328_5_gram233 box30328_5_gram234
private theorem box30328_5_gram232_checked : box30328_5_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram232_run box30328_5_gram232_left_eq box30328_5_gram232_right_eq box30328_5_gram233_checked box30328_5_gram234_checked

private def box30328_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram231_right.bind (run row30328Orientation.signs 32 0x658386536372653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b0736372b05271b0b3a072a032a0a3708650a120b210a0b7b0a780736072b052a05172a0b21065b7a1b765a7b3a7b0a787b5ba75a07272a0))).map Grid.toRows)
private def box30328_5_gram235_run0 : Option (Grid 12) := box30328_5_gram235_run0Rows.map Grid.ofRows
private theorem box30328_5_gram235_run0_eq : (box30328_5_gram231_right.bind (run row30328Orientation.signs 32 0x658386536372653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b0736372b05271b0b3a072a032a0a3708650a120b210a0b7b0a780736072b052a05172a0b21065b7a1b765a7b3a7b0a787b5ba75a07272a0)) = box30328_5_gram235_run0 := by decide +kernel

private def box30328_5_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram235_run0.bind (run row30328Orientation.signs 15 0x658386536372653272a032a05320321063b8a3b753b731b7a0b7a2b572b5))).map Grid.toRows)
private def box30328_5_gram235_run32 : Option (Grid 12) := box30328_5_gram235_run32Rows.map Grid.ofRows
private theorem box30328_5_gram235_run32_eq : (box30328_5_gram235_run0.bind (run row30328Orientation.signs 15 0x658386536372653272a032a05320321063b8a3b753b731b7a0b7a2b572b5)) = box30328_5_gram235_run32 := by decide +kernel

private theorem box30328_5_gram235_run : box30328_5_gram231_right.bind (run row30328Orientation.signs 47 0x658386536372653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b0736372b05271b0b3a072a032a0a3708650a120b210a0b7b0a780736072b052a05172a0b21065b7a1b765a7b3a7b0a787b5ba75a07272a0) = box30328_5_gram235_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x658386536372653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b0736372b05271b0b3a072a032a0a3708650a120b210a0b7b0a780736072b052a05172a0b21065b7a1b765a7b3a7b0a787b5ba75a07272a0 box30328_5_gram235_run0_eq (box30328_5_gram235_run32_eq)

def box30328_5_gram235 : Tree 12 := .close 47 0x658386536372653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b0736372b05271b0b3a072a032a0a3708650a120b210a0b7b0a780736072b052a05172a0b21065b7a1b765a7b3a7b0a787b5ba75a07272a0
private theorem box30328_5_gram235_checked : box30328_5_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram231_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram235_run (by decide +kernel)

def box30328_5_gram231 : Tree 12 := .split 10 0xa07272a0a07272a07120a07272a0a07272a0a072 5 7 (-136654405605973) box30328_5_gram232 box30328_5_gram235
private theorem box30328_5_gram231_checked : box30328_5_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram230_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram231_run box30328_5_gram231_left_eq box30328_5_gram231_right_eq box30328_5_gram232_checked box30328_5_gram235_checked

private def box30328_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram230_right.bind (run row30328Orientation.signs 32 0x53a771a56572a372a172a072607272a032a071a5a372a172a07272a032a071a5a372a172a07272a032a0a372a07272a0a07272a03270a12071203120a07272a0a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_5_gram236_run0 : Option (Grid 12) := box30328_5_gram236_run0Rows.map Grid.ofRows
private theorem box30328_5_gram236_run0_eq : (box30328_5_gram230_right.bind (run row30328Orientation.signs 32 0x53a771a56572a372a172a072607272a032a071a5a372a172a07272a032a071a5a372a172a07272a032a0a372a07272a0a07272a03270a12071203120a07272a0a07272a06372a07272a0a073807332707230)) = box30328_5_gram236_run0 := by decide +kernel

private def box30328_5_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram236_run0.bind (run row30328Orientation.signs 9 0x53a771a56572a372a172a072607272a032a0))).map Grid.toRows)
private def box30328_5_gram236_run32 : Option (Grid 12) := box30328_5_gram236_run32Rows.map Grid.ofRows
private theorem box30328_5_gram236_run32_eq : (box30328_5_gram236_run0.bind (run row30328Orientation.signs 9 0x53a771a56572a372a172a072607272a032a0)) = box30328_5_gram236_run32 := by decide +kernel

private theorem box30328_5_gram236_run : box30328_5_gram230_right.bind (run row30328Orientation.signs 41 0x53a771a56572a372a172a072607272a032a071a5a372a172a07272a032a071a5a372a172a07272a032a0a372a07272a0a07272a03270a12071203120a07272a0a07272a06372a07272a0a073807332707230) = box30328_5_gram236_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x53a771a56572a372a172a072607272a032a071a5a372a172a07272a032a071a5a372a172a07272a032a0a372a07272a0a07272a03270a12071203120a07272a0a07272a06372a07272a0a073807332707230 box30328_5_gram236_run0_eq (box30328_5_gram236_run32_eq)

private def box30328_5_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram236_run32 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram236_left : Option (Grid 12) := box30328_5_gram236_leftRows.map Grid.ofRows
private theorem box30328_5_gram236_left_eq : splitChild? row30328Orientation.signs box30328_5_gram236_run32 0 0 5 7 (-136654405605973) false = box30328_5_gram236_left := by decide +kernel

private def box30328_5_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram236_run32 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram236_right : Option (Grid 12) := box30328_5_gram236_rightRows.map Grid.ofRows
private theorem box30328_5_gram236_right_eq : splitChild? row30328Orientation.signs box30328_5_gram236_run32 0 0 5 7 (-136654405605973) true = box30328_5_gram236_right := by decide +kernel

private def box30328_5_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram236_left.bind (run row30328Orientation.signs 20 0x763063b886b0b3a08650652060738053b0525320b21063b853b7b073b3a263708650b2a7ba756572))).map Grid.toRows)
private def box30328_5_gram237_run0 : Option (Grid 12) := box30328_5_gram237_run0Rows.map Grid.ofRows
private theorem box30328_5_gram237_run0_eq : (box30328_5_gram236_left.bind (run row30328Orientation.signs 20 0x763063b886b0b3a08650652060738053b0525320b21063b853b7b073b3a263708650b2a7ba756572)) = box30328_5_gram237_run0 := by decide +kernel

private theorem box30328_5_gram237_run : box30328_5_gram236_left.bind (run row30328Orientation.signs 20 0x763063b886b0b3a08650652060738053b0525320b21063b853b7b073b3a263708650b2a7ba756572) = box30328_5_gram237_run0 :=
  box30328_5_gram237_run0_eq

def box30328_5_gram237 : Tree 12 := .close 20 0x763063b886b0b3a08650652060738053b0525320b21063b853b7b073b3a263708650b2a7ba756572
private theorem box30328_5_gram237_checked : box30328_5_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram237_run (by decide +kernel)

private def box30328_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram236_right.bind (run row30328Orientation.signs 32 0x856086508530652053b780b6b3a565838673b073607380536372b05272a03250531063b8a3b753b731b7b3a7b2a787b5b3a571a5ba75a372a172a07272a032a086505320))).map Grid.toRows)
private def box30328_5_gram238_run0 : Option (Grid 12) := box30328_5_gram238_run0Rows.map Grid.ofRows
private theorem box30328_5_gram238_run0_eq : (box30328_5_gram236_right.bind (run row30328Orientation.signs 32 0x856086508530652053b780b6b3a565838673b073607380536372b05272a03250531063b8a3b753b731b7b3a7b2a787b5b3a571a5ba75a372a172a07272a032a086505320)) = box30328_5_gram238_run0 := by decide +kernel

private def box30328_5_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram238_run0.bind (run row30328Orientation.signs 2 0x85608650))).map Grid.toRows)
private def box30328_5_gram238_run32 : Option (Grid 12) := box30328_5_gram238_run32Rows.map Grid.ofRows
private theorem box30328_5_gram238_run32_eq : (box30328_5_gram238_run0.bind (run row30328Orientation.signs 2 0x85608650)) = box30328_5_gram238_run32 := by decide +kernel

private theorem box30328_5_gram238_run : box30328_5_gram236_right.bind (run row30328Orientation.signs 34 0x856086508530652053b780b6b3a565838673b073607380536372b05272a03250531063b8a3b753b731b7b3a7b2a787b5b3a571a5ba75a372a172a07272a032a086505320) = box30328_5_gram238_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x856086508530652053b780b6b3a565838673b073607380536372b05272a03250531063b8a3b753b731b7b3a7b2a787b5b3a571a5ba75a372a172a07272a032a086505320 box30328_5_gram238_run0_eq (box30328_5_gram238_run32_eq)

def box30328_5_gram238 : Tree 12 := .close 34 0x856086508530652053b780b6b3a565838673b073607380536372b05272a03250531063b8a3b753b731b7b3a7b2a787b5b3a571a5ba75a372a172a07272a032a086505320
private theorem box30328_5_gram238_checked : box30328_5_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram236_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram238_run (by decide +kernel)

def box30328_5_gram236 : Tree 12 := .split 41 0x53a771a56572a372a172a072607272a032a071a5a372a172a07272a032a071a5a372a172a07272a032a0a372a07272a0a07272a03270a12071203120a07272a0a07272a06372a07272a0a073807332707230 5 7 (-136654405605973) box30328_5_gram237 box30328_5_gram238
private theorem box30328_5_gram236_checked : box30328_5_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram230_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram236_run box30328_5_gram236_left_eq box30328_5_gram236_right_eq box30328_5_gram237_checked box30328_5_gram238_checked

def box30328_5_gram230 : Tree 12 := .split 1 0x2150 0 7 (134169114948800) box30328_5_gram231 box30328_5_gram236
theorem box30328_5_gram230_checked : box30328_5_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram229_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram230_run box30328_5_gram230_left_eq box30328_5_gram230_right_eq box30328_5_gram231_checked box30328_5_gram236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
