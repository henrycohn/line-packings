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
private def box17503_14_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1705_left.bind (run row17503Orientation.signs 8 0x954353a854a14381a310519884a1a031))).map Grid.toRows)
private def box17503_14_gram1706_run0 : Option (Grid 11) := box17503_14_gram1706_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1706_run0_eq : (box17503_14_gram1705_left.bind (run row17503Orientation.signs 8 0x954353a854a14381a310519884a1a031)) = box17503_14_gram1706_run0 := by decide +kernel

private theorem box17503_14_gram1706_run : box17503_14_gram1705_left.bind (run row17503Orientation.signs 8 0x954353a854a14381a310519884a1a031) = box17503_14_gram1706_run0 :=
  box17503_14_gram1706_run0_eq

private def box17503_14_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1706_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1706_left : Option (Grid 11) := box17503_14_gram1706_leftRows.map Grid.ofRows
private theorem box17503_14_gram1706_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1706_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1706_left := by decide +kernel

private def box17503_14_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1706_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1706_right : Option (Grid 11) := box17503_14_gram1706_rightRows.map Grid.ofRows
private theorem box17503_14_gram1706_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1706_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1706_right := by decide +kernel

private def box17503_14_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1706_left.bind (run row17503Orientation.signs 3 0xa25191a887a1))).map Grid.toRows)
private def box17503_14_gram1707_run0 : Option (Grid 11) := box17503_14_gram1707_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1707_run0_eq : (box17503_14_gram1706_left.bind (run row17503Orientation.signs 3 0xa25191a887a1)) = box17503_14_gram1707_run0 := by decide +kernel

private theorem box17503_14_gram1707_run : box17503_14_gram1706_left.bind (run row17503Orientation.signs 3 0xa25191a887a1) = box17503_14_gram1707_run0 :=
  box17503_14_gram1707_run0_eq

private def box17503_14_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1707_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1707_left : Option (Grid 11) := box17503_14_gram1707_leftRows.map Grid.ofRows
private theorem box17503_14_gram1707_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1707_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1707_left := by decide +kernel

private def box17503_14_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1707_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1707_right : Option (Grid 11) := box17503_14_gram1707_rightRows.map Grid.ofRows
private theorem box17503_14_gram1707_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1707_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1707_right := by decide +kernel

private def box17503_14_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1707_left.bind (run row17503Orientation.signs 3 0x7183a0818031))).map Grid.toRows)
private def box17503_14_gram1708_run0 : Option (Grid 11) := box17503_14_gram1708_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1708_run0_eq : (box17503_14_gram1707_left.bind (run row17503Orientation.signs 3 0x7183a0818031)) = box17503_14_gram1708_run0 := by decide +kernel

private theorem box17503_14_gram1708_run : box17503_14_gram1707_left.bind (run row17503Orientation.signs 3 0x7183a0818031) = box17503_14_gram1708_run0 :=
  box17503_14_gram1708_run0_eq

private def box17503_14_gram1708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1708_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1708_left : Option (Grid 11) := box17503_14_gram1708_leftRows.map Grid.ofRows
private theorem box17503_14_gram1708_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1708_run0 0 0 1 10 (132860030457040) false = box17503_14_gram1708_left := by decide +kernel

private def box17503_14_gram1708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1708_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1708_right : Option (Grid 11) := box17503_14_gram1708_rightRows.map Grid.ofRows
private theorem box17503_14_gram1708_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1708_run0 0 0 1 10 (132860030457040) true = box17503_14_gram1708_right := by decide +kernel

private def box17503_14_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1708_left.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a25121506598504354a1867143515198619464a995a853a884a140a1a381a941a031))).map Grid.toRows)
private def box17503_14_gram1709_run0 : Option (Grid 11) := box17503_14_gram1709_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1709_run0_eq : (box17503_14_gram1708_left.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a25121506598504354a1867143515198619464a995a853a884a140a1a381a941a031)) = box17503_14_gram1709_run0 := by decide +kernel

private def box17503_14_gram1709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1709_run0.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a25121506598504354a18671435151986194))).map Grid.toRows)
private def box17503_14_gram1709_run8 : Option (Grid 11) := box17503_14_gram1709_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1709_run8_eq : (box17503_14_gram1709_run0.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a25121506598504354a18671435151986194)) = box17503_14_gram1709_run8 := by decide +kernel

private def box17503_14_gram1709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1709_run8.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a251))).map Grid.toRows)
private def box17503_14_gram1709_run16 : Option (Grid 11) := box17503_14_gram1709_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1709_run16_eq : (box17503_14_gram1709_run8.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a251)) = box17503_14_gram1709_run16 := by decide +kernel

private def box17503_14_gram1709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1709_run16.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a2512150a285))).map Grid.toRows)
private def box17503_14_gram1709_run24 : Option (Grid 11) := box17503_14_gram1709_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1709_run24_eq : (box17503_14_gram1709_run16.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a2512150a285)) = box17503_14_gram1709_run24 := by decide +kernel

private def box17503_14_gram1709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1709_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1709_run32 : Option (Grid 11) := box17503_14_gram1709_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1709_run32_eq : (box17503_14_gram1709_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1709_run32 := by decide +kernel

private theorem box17503_14_gram1709_run : box17503_14_gram1708_left.bind (run row17503Orientation.signs 33 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a25121506598504354a1867143515198619464a995a853a884a140a1a381a941a031) = box17503_14_gram1709_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a25121506598504354a1867143515198619464a995a853a884a140a1a381a941a031 box17503_14_gram1709_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a25121506598504354a18671435151986194 box17503_14_gram1709_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a251 box17503_14_gram1709_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa285829592a1a285829592a1a2512150a285 box17503_14_gram1709_run24_eq (box17503_14_gram1709_run32_eq))))

private def box17503_14_gram1709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1709_run32 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1709_left : Option (Grid 11) := box17503_14_gram1709_leftRows.map Grid.ofRows
private theorem box17503_14_gram1709_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1709_run32 0 0 8 10 (-95875114386182) false = box17503_14_gram1709_left := by decide +kernel

private def box17503_14_gram1709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1709_run32 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1709_right : Option (Grid 11) := box17503_14_gram1709_rightRows.map Grid.ofRows
private theorem box17503_14_gram1709_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1709_run32 0 0 8 10 (-95875114386182) true = box17503_14_gram1709_right := by decide +kernel

private def box17503_14_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1709_left.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a192a19381a251a94121a06480a21095a853a891a851a886a787a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram1710_run0 : Option (Grid 11) := box17503_14_gram1710_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1710_run0_eq : (box17503_14_gram1709_left.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a192a19381a251a94121a06480a21095a853a891a851a886a787a184a1a381a081)) = box17503_14_gram1710_run0 := by decide +kernel

private def box17503_14_gram1710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1710_run0.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a192a19381a251a94121a06480a21095a8))).map Grid.toRows)
private def box17503_14_gram1710_run8 : Option (Grid 11) := box17503_14_gram1710_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1710_run8_eq : (box17503_14_gram1710_run0.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a192a19381a251a94121a06480a21095a8)) = box17503_14_gram1710_run8 := by decide +kernel

private def box17503_14_gram1710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1710_run8.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a1))).map Grid.toRows)
private def box17503_14_gram1710_run16 : Option (Grid 11) := box17503_14_gram1710_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1710_run16_eq : (box17503_14_gram1710_run8.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a1)) = box17503_14_gram1710_run16 := by decide +kernel

private def box17503_14_gram1710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1710_run16.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a2516521))).map Grid.toRows)
private def box17503_14_gram1710_run24 : Option (Grid 11) := box17503_14_gram1710_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1710_run24_eq : (box17503_14_gram1710_run16.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a2516521)) = box17503_14_gram1710_run24 := by decide +kernel

private def box17503_14_gram1710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1710_run24.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a68561948673))).map Grid.toRows)
private def box17503_14_gram1710_run32 : Option (Grid 11) := box17503_14_gram1710_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1710_run32_eq : (box17503_14_gram1710_run24.bind (run row17503Orientation.signs 8 0x726172512130321032a861a7a6978295a68561948673)) = box17503_14_gram1710_run32 := by decide +kernel

private def box17503_14_gram1710_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1710_run32.bind (run row17503Orientation.signs 3 0x726172512130))).map Grid.toRows)
private def box17503_14_gram1710_run40 : Option (Grid 11) := box17503_14_gram1710_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1710_run40_eq : (box17503_14_gram1710_run32.bind (run row17503Orientation.signs 3 0x726172512130)) = box17503_14_gram1710_run40 := by decide +kernel

private theorem box17503_14_gram1710_run : box17503_14_gram1709_left.bind (run row17503Orientation.signs 43 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a192a19381a251a94121a06480a21095a853a891a851a886a787a184a1a381a081) = box17503_14_gram1710_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a192a19381a251a94121a06480a21095a853a891a851a886a787a184a1a381a081 box17503_14_gram1710_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a192a19381a251a94121a06480a21095a8 box17503_14_gram1710_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a1 box17503_14_gram1710_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a2516521 box17503_14_gram1710_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x726172512130321032a861a7a6978295a68561948673 box17503_14_gram1710_run32_eq (box17503_14_gram1710_run40_eq)))))

def box17503_14_gram1710 : Tree 11 := .close 43 0x726172512130321032a861a7a6978295a685619486736453615292a1657163514351a25165212130321061a997a895a83295619475a192a19381a251a94121a06480a21095a853a891a851a886a787a184a1a381a081
private theorem box17503_14_gram1710_checked : box17503_14_gram1710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1709_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1710_run (by decide +kernel)

private def box17503_14_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1709_right.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a285504375a154a192a14351a251a941215095a853a891a861a851a88295a28592a1a381))).map Grid.toRows)
private def box17503_14_gram1711_run0 : Option (Grid 11) := box17503_14_gram1711_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run0_eq : (box17503_14_gram1709_right.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a285504375a154a192a14351a251a941215095a853a891a861a851a88295a28592a1a381)) = box17503_14_gram1711_run0 := by decide +kernel

private def box17503_14_gram1711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1711_run0.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a285504375a154a192a14351a251a941215095a8))).map Grid.toRows)
private def box17503_14_gram1711_run8 : Option (Grid 11) := box17503_14_gram1711_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run8_eq : (box17503_14_gram1711_run0.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a285504375a154a192a14351a251a941215095a8)) = box17503_14_gram1711_run8 := by decide +kernel

private def box17503_14_gram1711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1711_run8.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a2855043))).map Grid.toRows)
private def box17503_14_gram1711_run16 : Option (Grid 11) := box17503_14_gram1711_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run16_eq : (box17503_14_gram1711_run8.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a2855043)) = box17503_14_gram1711_run16 := by decide +kernel

private def box17503_14_gram1711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1711_run16.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351))).map Grid.toRows)
private def box17503_14_gram1711_run24 : Option (Grid 11) := box17503_14_gram1711_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run24_eq : (box17503_14_gram1711_run16.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351)) = box17503_14_gram1711_run24 := by decide +kernel

private def box17503_14_gram1711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1711_run24.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a8))).map Grid.toRows)
private def box17503_14_gram1711_run32 : Option (Grid 11) := box17503_14_gram1711_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run32_eq : (box17503_14_gram1711_run24.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a8)) = box17503_14_gram1711_run32 := by decide +kernel

private def box17503_14_gram1711_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1711_run32.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194))).map Grid.toRows)
private def box17503_14_gram1711_run40 : Option (Grid 11) := box17503_14_gram1711_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run40_eq : (box17503_14_gram1711_run32.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194)) = box17503_14_gram1711_run40 := by decide +kernel

private def box17503_14_gram1711_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1711_run40.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a251725165212130))).map Grid.toRows)
private def box17503_14_gram1711_run48 : Option (Grid 11) := box17503_14_gram1711_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run48_eq : (box17503_14_gram1711_run40.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a16571a27175617261a251725165212130)) = box17503_14_gram1711_run48 := by decide +kernel

private def box17503_14_gram1711_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1711_run48.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a1))).map Grid.toRows)
private def box17503_14_gram1711_run56 : Option (Grid 11) := box17503_14_gram1711_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run56_eq : (box17503_14_gram1711_run48.bind (run row17503Orientation.signs 8 0x312032a8a387217687a582a561946452615242a1)) = box17503_14_gram1711_run56 := by decide +kernel

private def box17503_14_gram1711_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1711_run56.bind (run row17503Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box17503_14_gram1711_run64 : Option (Grid 11) := box17503_14_gram1711_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1711_run64_eq : (box17503_14_gram1711_run56.bind (run row17503Orientation.signs 2 0x312032a8)) = box17503_14_gram1711_run64 := by decide +kernel

private theorem box17503_14_gram1711_run : box17503_14_gram1709_right.bind (run row17503Orientation.signs 66 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a285504375a154a192a14351a251a941215095a853a891a861a851a88295a28592a1a381) = box17503_14_gram1711_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a285504375a154a192a14351a251a941215095a853a891a861a851a88295a28592a1a381 box17503_14_gram1711_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a285504375a154a192a14351a251a941215095a8 box17503_14_gram1711_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a2855043 box17503_14_gram1711_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351 box17503_14_gram1711_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a8 box17503_14_gram1711_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194 box17503_14_gram1711_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a8a387217687a582a561946452615242a16571a27175617261a251725165212130 box17503_14_gram1711_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a8a387217687a582a561946452615242a1 box17503_14_gram1711_run56_eq (box17503_14_gram1711_run64_eq))))))))

def box17503_14_gram1711 : Tree 11 := .close 66 0x312032a8a387217687a582a561946452615242a16571a27175617261a2517251652121306120321032a8429682a58295a2856194605292a1a251425164802130321032a865988295a2855043605292a186714351a2514031215095a865988295a285504375a154a192a14351a251a941215095a853a891a861a851a88295a28592a1a381
private theorem box17503_14_gram1711_checked : box17503_14_gram1711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1709_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1711_run (by decide +kernel)

def box17503_14_gram1709 : Tree 11 := .split 33 0xa285829592a1a285829592a1a2512150a2855043605240318295504392a14351a25121506598504354a1867143515198619464a995a853a884a140a1a381a941a031 8 10 (-95875114386182) box17503_14_gram1710 box17503_14_gram1711
private theorem box17503_14_gram1709_checked : box17503_14_gram1709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1708_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1709_run box17503_14_gram1709_left_eq box17503_14_gram1709_right_eq box17503_14_gram1710_checked box17503_14_gram1711_checked

private def box17503_14_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1708_right.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251a94121a0a21064a995a853a891a861a851a891a451a475a1a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram1712_run0 : Option (Grid 11) := box17503_14_gram1712_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1712_run0_eq : (box17503_14_gram1708_right.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251a94121a0a21064a995a853a891a861a851a891a451a475a1a381a081a941a031)) = box17503_14_gram1712_run0 := by decide +kernel

private def box17503_14_gram1712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1712_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251a94121a0a21064a995a853a891a861a8))).map Grid.toRows)
private def box17503_14_gram1712_run8 : Option (Grid 11) := box17503_14_gram1712_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1712_run8_eq : (box17503_14_gram1712_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251a94121a0a21064a995a853a891a861a8)) = box17503_14_gram1712_run8 := by decide +kernel

private def box17503_14_gram1712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1712_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251))).map Grid.toRows)
private def box17503_14_gram1712_run16 : Option (Grid 11) := box17503_14_gram1712_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1712_run16_eq : (box17503_14_gram1712_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251)) = box17503_14_gram1712_run16 := by decide +kernel

private def box17503_14_gram1712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1712_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a8))).map Grid.toRows)
private def box17503_14_gram1712_run24 : Option (Grid 11) := box17503_14_gram1712_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1712_run24_eq : (box17503_14_gram1712_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a8)) = box17503_14_gram1712_run24 := by decide +kernel

private def box17503_14_gram1712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1712_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a685))).map Grid.toRows)
private def box17503_14_gram1712_run32 : Option (Grid 11) := box17503_14_gram1712_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1712_run32_eq : (box17503_14_gram1712_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a685)) = box17503_14_gram1712_run32 := by decide +kernel

private def box17503_14_gram1712_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1712_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a2516521))).map Grid.toRows)
private def box17503_14_gram1712_run40 : Option (Grid 11) := box17503_14_gram1712_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1712_run40_eq : (box17503_14_gram1712_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a27172616451a2516521)) = box17503_14_gram1712_run40 := by decide +kernel

private theorem box17503_14_gram1712_run : box17503_14_gram1708_right.bind (run row17503Orientation.signs 48 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251a94121a0a21064a995a853a891a861a851a891a451a475a1a381a081a941a031) = box17503_14_gram1712_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251a94121a0a21064a995a853a891a861a851a891a451a475a1a381a081a941a031 box17503_14_gram1712_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251a94121a0a21064a995a853a891a861a8 box17503_14_gram1712_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251 box17503_14_gram1712_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a8 box17503_14_gram1712_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a685 box17503_14_gram1712_run32_eq (box17503_14_gram1712_run40_eq)))))

def box17503_14_gram1712 : Tree 11 := .close 48 0x964292a142a1a27172616451a25165212130321032a861a8429682a58295a68592a186716451a25165212130321095a865983295619454a192a193816571a251a94121a0a21064a995a853a891a861a851a891a451a475a1a381a081a941a031
private theorem box17503_14_gram1712_checked : box17503_14_gram1712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1708_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1712_run (by decide +kernel)

def box17503_14_gram1708 : Tree 11 := .split 3 0x7183a0818031 1 10 (132860030457040) box17503_14_gram1709 box17503_14_gram1712
private theorem box17503_14_gram1708_checked : box17503_14_gram1708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1707_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1708_run box17503_14_gram1708_left_eq box17503_14_gram1708_right_eq box17503_14_gram1709_checked box17503_14_gram1712_checked

private def box17503_14_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1707_right.bind (run row17503Orientation.signs 8 0xa921a2809280923082302130321032a882a592a19381a251a941903121a0a21091a851a8a381a0818031))).map Grid.toRows)
private def box17503_14_gram1713_run0 : Option (Grid 11) := box17503_14_gram1713_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1713_run0_eq : (box17503_14_gram1707_right.bind (run row17503Orientation.signs 8 0xa921a2809280923082302130321032a882a592a19381a251a941903121a0a21091a851a8a381a0818031)) = box17503_14_gram1713_run0 := by decide +kernel

private def box17503_14_gram1713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1713_run0.bind (run row17503Orientation.signs 8 0xa921a2809280923082302130321032a882a592a19381a251a941))).map Grid.toRows)
private def box17503_14_gram1713_run8 : Option (Grid 11) := box17503_14_gram1713_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1713_run8_eq : (box17503_14_gram1713_run0.bind (run row17503Orientation.signs 8 0xa921a2809280923082302130321032a882a592a19381a251a941)) = box17503_14_gram1713_run8 := by decide +kernel

private def box17503_14_gram1713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1713_run8.bind (run row17503Orientation.signs 5 0xa921a280928092308230))).map Grid.toRows)
private def box17503_14_gram1713_run16 : Option (Grid 11) := box17503_14_gram1713_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1713_run16_eq : (box17503_14_gram1713_run8.bind (run row17503Orientation.signs 5 0xa921a280928092308230)) = box17503_14_gram1713_run16 := by decide +kernel

private theorem box17503_14_gram1713_run : box17503_14_gram1707_right.bind (run row17503Orientation.signs 21 0xa921a2809280923082302130321032a882a592a19381a251a941903121a0a21091a851a8a381a0818031) = box17503_14_gram1713_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa921a2809280923082302130321032a882a592a19381a251a941903121a0a21091a851a8a381a0818031 box17503_14_gram1713_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa921a2809280923082302130321032a882a592a19381a251a941 box17503_14_gram1713_run8_eq (box17503_14_gram1713_run16_eq))

def box17503_14_gram1713 : Tree 11 := .close 21 0xa921a2809280923082302130321032a882a592a19381a251a941903121a0a21091a851a8a381a0818031
private theorem box17503_14_gram1713_checked : box17503_14_gram1713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1707_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1713_run (by decide +kernel)

def box17503_14_gram1707 : Tree 11 := .split 3 0xa25191a887a1 1 8 (188687280159868) box17503_14_gram1708 box17503_14_gram1713
private theorem box17503_14_gram1707_checked : box17503_14_gram1707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1706_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1707_run box17503_14_gram1707_left_eq box17503_14_gram1707_right_eq box17503_14_gram1708_checked box17503_14_gram1713_checked

private def box17503_14_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1706_right.bind (run row17503Orientation.signs 4 0x9031503153a891a8))).map Grid.toRows)
private def box17503_14_gram1714_run0 : Option (Grid 11) := box17503_14_gram1714_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1714_run0_eq : (box17503_14_gram1706_right.bind (run row17503Orientation.signs 4 0x9031503153a891a8)) = box17503_14_gram1714_run0 := by decide +kernel

private theorem box17503_14_gram1714_run : box17503_14_gram1706_right.bind (run row17503Orientation.signs 4 0x9031503153a891a8) = box17503_14_gram1714_run0 :=
  box17503_14_gram1714_run0_eq

private def box17503_14_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1714_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1714_left : Option (Grid 11) := box17503_14_gram1714_leftRows.map Grid.ofRows
private theorem box17503_14_gram1714_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1714_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1714_left := by decide +kernel

private def box17503_14_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1714_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1714_right : Option (Grid 11) := box17503_14_gram1714_rightRows.map Grid.ofRows
private theorem box17503_14_gram1714_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1714_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1714_right := by decide +kernel

private def box17503_14_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1714_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_14_gram1715_run0 : Option (Grid 11) := box17503_14_gram1715_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1715_run0_eq : (box17503_14_gram1714_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_14_gram1715_run0 := by decide +kernel

private theorem box17503_14_gram1715_run : box17503_14_gram1714_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_14_gram1715_run0 :=
  box17503_14_gram1715_run0_eq

private def box17503_14_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1715_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1715_left : Option (Grid 11) := box17503_14_gram1715_leftRows.map Grid.ofRows
private theorem box17503_14_gram1715_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1715_run0 0 0 1 10 (132860030457040) false = box17503_14_gram1715_left := by decide +kernel

private def box17503_14_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1715_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1715_right : Option (Grid 11) := box17503_14_gram1715_rightRows.map Grid.ofRows
private theorem box17503_14_gram1715_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1715_run0 0 0 1 10 (132860030457040) true = box17503_14_gram1715_right := by decide +kernel

private def box17503_14_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1715_left.bind (run row17503Orientation.signs 6 0xa251215051a850a8a941a031))).map Grid.toRows)
private def box17503_14_gram1716_run0 : Option (Grid 11) := box17503_14_gram1716_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1716_run0_eq : (box17503_14_gram1715_left.bind (run row17503Orientation.signs 6 0xa251215051a850a8a941a031)) = box17503_14_gram1716_run0 := by decide +kernel

private theorem box17503_14_gram1716_run : box17503_14_gram1715_left.bind (run row17503Orientation.signs 6 0xa251215051a850a8a941a031) = box17503_14_gram1716_run0 :=
  box17503_14_gram1716_run0_eq

private def box17503_14_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1716_run0 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1716_left : Option (Grid 11) := box17503_14_gram1716_leftRows.map Grid.ofRows
private theorem box17503_14_gram1716_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1716_run0 0 0 8 10 (-83546809029229) false = box17503_14_gram1716_left := by decide +kernel

private def box17503_14_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1716_run0 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1716_right : Option (Grid 11) := box17503_14_gram1716_rightRows.map Grid.ofRows
private theorem box17503_14_gram1716_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1716_run0 0 0 8 10 (-83546809029229) true = box17503_14_gram1716_right := by decide +kernel

private def box17503_14_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1716_left.bind (run row17503Orientation.signs 8 0x829592a1a2512150504340316194435164a995a854a1a94153a891a861a851a887a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1717_run0 : Option (Grid 11) := box17503_14_gram1717_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1717_run0_eq : (box17503_14_gram1716_left.bind (run row17503Orientation.signs 8 0x829592a1a2512150504340316194435164a995a854a1a94153a891a861a851a887a184a140a1a381a081)) = box17503_14_gram1717_run0 := by decide +kernel

private def box17503_14_gram1717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1717_run0.bind (run row17503Orientation.signs 8 0x829592a1a2512150504340316194435164a995a854a1a94153a8))).map Grid.toRows)
private def box17503_14_gram1717_run8 : Option (Grid 11) := box17503_14_gram1717_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1717_run8_eq : (box17503_14_gram1717_run0.bind (run row17503Orientation.signs 8 0x829592a1a2512150504340316194435164a995a854a1a94153a8)) = box17503_14_gram1717_run8 := by decide +kernel

private def box17503_14_gram1717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1717_run8.bind (run row17503Orientation.signs 5 0x829592a1a25121505043))).map Grid.toRows)
private def box17503_14_gram1717_run16 : Option (Grid 11) := box17503_14_gram1717_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1717_run16_eq : (box17503_14_gram1717_run8.bind (run row17503Orientation.signs 5 0x829592a1a25121505043)) = box17503_14_gram1717_run16 := by decide +kernel

private theorem box17503_14_gram1717_run : box17503_14_gram1716_left.bind (run row17503Orientation.signs 21 0x829592a1a2512150504340316194435164a995a854a1a94153a891a861a851a887a184a140a1a381a081) = box17503_14_gram1717_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x829592a1a2512150504340316194435164a995a854a1a94153a891a861a851a887a184a140a1a381a081 box17503_14_gram1717_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x829592a1a2512150504340316194435164a995a854a1a94153a8 box17503_14_gram1717_run8_eq (box17503_14_gram1717_run16_eq))

private def box17503_14_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1717_run16 0 0 1 8 (182698065279661) false).map Grid.toRows)
private def box17503_14_gram1717_left : Option (Grid 11) := box17503_14_gram1717_leftRows.map Grid.ofRows
private theorem box17503_14_gram1717_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1717_run16 0 0 1 8 (182698065279661) false = box17503_14_gram1717_left := by decide +kernel

private def box17503_14_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1717_run16 0 0 1 8 (182698065279661) true).map Grid.toRows)
private def box17503_14_gram1717_right : Option (Grid 11) := box17503_14_gram1717_rightRows.map Grid.ofRows
private theorem box17503_14_gram1717_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1717_run16 0 0 1 8 (182698065279661) true = box17503_14_gram1717_right := by decide +kernel

private def box17503_14_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1717_left.bind (run row17503Orientation.signs 8 0x7261725121306120321032a993a861947183a943605275a143816571a25121a064a975a893a851a850a8a28587a37183a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram1718_run0 : Option (Grid 11) := box17503_14_gram1718_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1718_run0_eq : (box17503_14_gram1717_left.bind (run row17503Orientation.signs 8 0x7261725121306120321032a993a861947183a943605275a143816571a25121a064a975a893a851a850a8a28587a37183a94384a1a38193814381a0818031)) = box17503_14_gram1718_run0 := by decide +kernel

private def box17503_14_gram1718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1718_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a993a861947183a943605275a143816571a25121a064a975a893a851a850a8a28587a3))).map Grid.toRows)
private def box17503_14_gram1718_run8 : Option (Grid 11) := box17503_14_gram1718_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1718_run8_eq : (box17503_14_gram1718_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a993a861947183a943605275a143816571a25121a064a975a893a851a850a8a28587a3)) = box17503_14_gram1718_run8 := by decide +kernel

private def box17503_14_gram1718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1718_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a993a861947183a943605275a143816571a251))).map Grid.toRows)
private def box17503_14_gram1718_run16 : Option (Grid 11) := box17503_14_gram1718_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1718_run16_eq : (box17503_14_gram1718_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a993a861947183a943605275a143816571a251)) = box17503_14_gram1718_run16 := by decide +kernel

private def box17503_14_gram1718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1718_run16.bind (run row17503Orientation.signs 7 0x7261725121306120321032a993a8))).map Grid.toRows)
private def box17503_14_gram1718_run24 : Option (Grid 11) := box17503_14_gram1718_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1718_run24_eq : (box17503_14_gram1718_run16.bind (run row17503Orientation.signs 7 0x7261725121306120321032a993a8)) = box17503_14_gram1718_run24 := by decide +kernel

private theorem box17503_14_gram1718_run : box17503_14_gram1717_left.bind (run row17503Orientation.signs 31 0x7261725121306120321032a993a861947183a943605275a143816571a25121a064a975a893a851a850a8a28587a37183a94384a1a38193814381a0818031) = box17503_14_gram1718_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7261725121306120321032a993a861947183a943605275a143816571a25121a064a975a893a851a850a8a28587a37183a94384a1a38193814381a0818031 box17503_14_gram1718_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7261725121306120321032a993a861947183a943605275a143816571a25121a064a975a893a851a850a8a28587a3 box17503_14_gram1718_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7261725121306120321032a993a861947183a943605275a143816571a251 box17503_14_gram1718_run16_eq (box17503_14_gram1718_run24_eq)))

def box17503_14_gram1718 : Tree 11 := .close 31 0x7261725121306120321032a993a861947183a943605275a143816571a25121a064a975a893a851a850a8a28587a37183a94384a1a38193814381a0818031
private theorem box17503_14_gram1718_checked : box17503_14_gram1718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1717_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1718_run (by decide +kernel)

private def box17503_14_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1717_right.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a891a861a851a8a2857183a943504387a184a140a1a38193814381a08190818031))).map Grid.toRows)
private def box17503_14_gram1719_run0 : Option (Grid 11) := box17503_14_gram1719_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1719_run0_eq : (box17503_14_gram1717_right.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a891a861a851a8a2857183a943504387a184a140a1a38193814381a08190818031)) = box17503_14_gram1719_run0 := by decide +kernel

private def box17503_14_gram1719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1719_run0.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a891a861a851a8a2857183a943504387a1))).map Grid.toRows)
private def box17503_14_gram1719_run8 : Option (Grid 11) := box17503_14_gram1719_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1719_run8_eq : (box17503_14_gram1719_run0.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a891a861a851a8a2857183a943504387a1)) = box17503_14_gram1719_run8 := by decide +kernel

private def box17503_14_gram1719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1719_run8.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a8))).map Grid.toRows)
private def box17503_14_gram1719_run16 : Option (Grid 11) := box17503_14_gram1719_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1719_run16_eq : (box17503_14_gram1719_run8.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a8)) = box17503_14_gram1719_run16 := by decide +kernel

private def box17503_14_gram1719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1719_run16.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295))).map Grid.toRows)
private def box17503_14_gram1719_run24 : Option (Grid 11) := box17503_14_gram1719_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1719_run24_eq : (box17503_14_gram1719_run16.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295)) = box17503_14_gram1719_run24 := by decide +kernel

private def box17503_14_gram1719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1719_run24.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251))).map Grid.toRows)
private def box17503_14_gram1719_run32 : Option (Grid 11) := box17503_14_gram1719_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1719_run32_eq : (box17503_14_gram1719_run24.bind (run row17503Orientation.signs 8 0x8064865454a386926492609264529052605292a142a16571a2514251)) = box17503_14_gram1719_run32 := by decide +kernel

private def box17503_14_gram1719_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1719_run32.bind (run row17503Orientation.signs 6 0x8064865454a3869264926092))).map Grid.toRows)
private def box17503_14_gram1719_run40 : Option (Grid 11) := box17503_14_gram1719_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1719_run40_eq : (box17503_14_gram1719_run32.bind (run row17503Orientation.signs 6 0x8064865454a3869264926092)) = box17503_14_gram1719_run40 := by decide +kernel

private theorem box17503_14_gram1719_run : box17503_14_gram1717_right.bind (run row17503Orientation.signs 46 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a891a861a851a8a2857183a943504387a184a140a1a38193814381a08190818031) = box17503_14_gram1719_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a891a861a851a8a2857183a943504387a184a140a1a38193814381a08190818031 box17503_14_gram1719_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a891a861a851a8a2857183a943504387a1 box17503_14_gram1719_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a8 box17503_14_gram1719_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295 box17503_14_gram1719_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x8064865454a386926492609264529052605292a142a16571a2514251 box17503_14_gram1719_run32_eq (box17503_14_gram1719_run40_eq)))))

def box17503_14_gram1719 : Tree 11 := .close 46 0x8064865454a386926492609264529052605292a142a16571a2514251823165212130321032a8429682a58295619492a375a1a25121a064a995a853a891a861a851a8a2857183a943504387a184a140a1a38193814381a08190818031
private theorem box17503_14_gram1719_checked : box17503_14_gram1719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1717_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1719_run (by decide +kernel)

def box17503_14_gram1717 : Tree 11 := .split 21 0x829592a1a2512150504340316194435164a995a854a1a94153a891a861a851a887a184a140a1a381a081 1 8 (182698065279661) box17503_14_gram1718 box17503_14_gram1719
private theorem box17503_14_gram1717_checked : box17503_14_gram1717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1716_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1717_run box17503_14_gram1717_left_eq box17503_14_gram1717_right_eq box17503_14_gram1718_checked box17503_14_gram1719_checked

private def box17503_14_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1716_right.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295a94354a192a143819081a25121a095a893a853a891a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1720_run0 : Option (Grid 11) := box17503_14_gram1720_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run0_eq : (box17503_14_gram1716_right.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295a94354a192a143819081a25121a095a893a853a891a851a884a140a1a381a081)) = box17503_14_gram1720_run0 := by decide +kernel

private def box17503_14_gram1720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295a94354a192a143819081a25121a095a8))).map Grid.toRows)
private def box17503_14_gram1720_run8 : Option (Grid 11) := box17503_14_gram1720_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run8_eq : (box17503_14_gram1720_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295a94354a192a143819081a25121a095a8)) = box17503_14_gram1720_run8 := by decide +kernel

private def box17503_14_gram1720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295))).map Grid.toRows)
private def box17503_14_gram1720_run16 : Option (Grid 11) := box17503_14_gram1720_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run16_eq : (box17503_14_gram1720_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295)) = box17503_14_gram1720_run16 := by decide +kernel

private def box17503_14_gram1720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943))).map Grid.toRows)
private def box17503_14_gram1720_run24 : Option (Grid 11) := box17503_14_gram1720_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run24_eq : (box17503_14_gram1720_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943)) = box17503_14_gram1720_run24 := by decide +kernel

private def box17503_14_gram1720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8))).map Grid.toRows)
private def box17503_14_gram1720_run32 : Option (Grid 11) := box17503_14_gram1720_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run32_eq : (box17503_14_gram1720_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8)) = box17503_14_gram1720_run32 := by decide +kernel

private def box17503_14_gram1720_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run32.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295))).map Grid.toRows)
private def box17503_14_gram1720_run40 : Option (Grid 11) := box17503_14_gram1720_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run40_eq : (box17503_14_gram1720_run32.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295)) = box17503_14_gram1720_run40 := by decide +kernel

private def box17503_14_gram1720_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run40.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a8))).map Grid.toRows)
private def box17503_14_gram1720_run48 : Option (Grid 11) := box17503_14_gram1720_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run48_eq : (box17503_14_gram1720_run40.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a8)) = box17503_14_gram1720_run48 := by decide +kernel

private def box17503_14_gram1720_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run48.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a8))).map Grid.toRows)
private def box17503_14_gram1720_run56 : Option (Grid 11) := box17503_14_gram1720_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run56_eq : (box17503_14_gram1720_run48.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a8)) = box17503_14_gram1720_run56 := by decide +kernel

private def box17503_14_gram1720_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run56.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a8))).map Grid.toRows)
private def box17503_14_gram1720_run64 : Option (Grid 11) := box17503_14_gram1720_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run64_eq : (box17503_14_gram1720_run56.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25142512130321093a8)) = box17503_14_gram1720_run64 := by decide +kernel

private def box17503_14_gram1720_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1720_run64.bind (run row17503Orientation.signs 2 0x321021a4))).map Grid.toRows)
private def box17503_14_gram1720_run72 : Option (Grid 11) := box17503_14_gram1720_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1720_run72_eq : (box17503_14_gram1720_run64.bind (run row17503Orientation.signs 2 0x321021a4)) = box17503_14_gram1720_run72 := by decide +kernel

private theorem box17503_14_gram1720_run : box17503_14_gram1716_right.bind (run row17503Orientation.signs 74 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295a94354a192a143819081a25121a095a893a853a891a851a884a140a1a381a081) = box17503_14_gram1720_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295a94354a192a143819081a25121a095a893a853a891a851a884a140a1a381a081 box17503_14_gram1720_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295a94354a192a143819081a25121a095a8 box17503_14_gram1720_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295 box17503_14_gram1720_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943 box17503_14_gram1720_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8 box17503_14_gram1720_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295 box17503_14_gram1720_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a8 box17503_14_gram1720_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a8 box17503_14_gram1720_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a43254429392a1a25142512130321093a8 box17503_14_gram1720_run64_eq (box17503_14_gram1720_run72_eq)))))))))

def box17503_14_gram1720 : Tree 11 := .close 74 0x321021a43254429392a1a25142512130321093a832a882a5a251a94191802130321032a882a5905292a1a25150212130321032a882a58295a285a2512130321095a88295a943325121303210325121a095a893a8a285a943a25121a093a88295a285a943504392a14351a25121a095a893a88295a94354a192a143819081a25121a095a893a853a891a851a884a140a1a381a081
private theorem box17503_14_gram1720_checked : box17503_14_gram1720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1716_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1720_run (by decide +kernel)

def box17503_14_gram1716 : Tree 11 := .split 6 0xa251215051a850a8a941a031 8 10 (-83546809029229) box17503_14_gram1717 box17503_14_gram1720
private theorem box17503_14_gram1716_checked : box17503_14_gram1716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1715_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1716_run box17503_14_gram1716_left_eq box17503_14_gram1716_right_eq box17503_14_gram1717_checked box17503_14_gram1720_checked

private def box17503_14_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1715_right.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285829592a1a285829592a195a8a251a941215091a851a850a891a451a4a081a031))).map Grid.toRows)
private def box17503_14_gram1721_run0 : Option (Grid 11) := box17503_14_gram1721_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1721_run0_eq : (box17503_14_gram1715_right.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285829592a1a285829592a195a8a251a941215091a851a850a891a451a4a081a031)) = box17503_14_gram1721_run0 := by decide +kernel

private def box17503_14_gram1721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1721_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285829592a1a285829592a195a8a251a941))).map Grid.toRows)
private def box17503_14_gram1721_run8 : Option (Grid 11) := box17503_14_gram1721_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1721_run8_eq : (box17503_14_gram1721_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285829592a1a285829592a195a8a251a941)) = box17503_14_gram1721_run8 := by decide +kernel

private def box17503_14_gram1721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1721_run8.bind (run row17503Orientation.signs 6 0x829592a1a285829592a1a285))).map Grid.toRows)
private def box17503_14_gram1721_run16 : Option (Grid 11) := box17503_14_gram1721_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1721_run16_eq : (box17503_14_gram1721_run8.bind (run row17503Orientation.signs 6 0x829592a1a285829592a1a285)) = box17503_14_gram1721_run16 := by decide +kernel

private theorem box17503_14_gram1721_run : box17503_14_gram1715_right.bind (run row17503Orientation.signs 22 0x829592a1a285829592a1a285829592a1a285829592a195a8a251a941215091a851a850a891a451a4a081a031) = box17503_14_gram1721_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x829592a1a285829592a1a285829592a1a285829592a195a8a251a941215091a851a850a891a451a4a081a031 box17503_14_gram1721_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x829592a1a285829592a1a285829592a1a285829592a195a8a251a941 box17503_14_gram1721_run8_eq (box17503_14_gram1721_run16_eq))

private def box17503_14_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1721_run16 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1721_left : Option (Grid 11) := box17503_14_gram1721_leftRows.map Grid.ofRows
private theorem box17503_14_gram1721_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1721_run16 0 0 8 10 (-83546809029229) false = box17503_14_gram1721_left := by decide +kernel

private def box17503_14_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1721_run16 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1721_right : Option (Grid 11) := box17503_14_gram1721_rightRows.map Grid.ofRows
private theorem box17503_14_gram1721_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1721_run16 0 0 8 10 (-83546809029229) true = box17503_14_gram1721_right := by decide +kernel

private def box17503_14_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1721_left.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081a251a9415031215095a853a891a861a851a850a886a7a285718387a1a381a081))).map Grid.toRows)
private def box17503_14_gram1722_run0 : Option (Grid 11) := box17503_14_gram1722_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run0_eq : (box17503_14_gram1721_left.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081a251a9415031215095a853a891a861a851a850a886a7a285718387a1a381a081)) = box17503_14_gram1722_run0 := by decide +kernel

private def box17503_14_gram1722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run0.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081a251a9415031215095a853a891a861a8))).map Grid.toRows)
private def box17503_14_gram1722_run8 : Option (Grid 11) := box17503_14_gram1722_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run8_eq : (box17503_14_gram1722_run0.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081a251a9415031215095a853a891a861a8)) = box17503_14_gram1722_run8 := by decide +kernel

private def box17503_14_gram1722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run8.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081))).map Grid.toRows)
private def box17503_14_gram1722_run16 : Option (Grid 11) := box17503_14_gram1722_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run16_eq : (box17503_14_gram1722_run8.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081)) = box17503_14_gram1722_run16 := by decide +kernel

private def box17503_14_gram1722_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run16.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a9))).map Grid.toRows)
private def box17503_14_gram1722_run24 : Option (Grid 11) := box17503_14_gram1722_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run24_eq : (box17503_14_gram1722_run16.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a9)) = box17503_14_gram1722_run24 := by decide +kernel

private def box17503_14_gram1722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run24.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295))).map Grid.toRows)
private def box17503_14_gram1722_run32 : Option (Grid 11) := box17503_14_gram1722_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run32_eq : (box17503_14_gram1722_run24.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295)) = box17503_14_gram1722_run32 := by decide +kernel

private def box17503_14_gram1722_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run32.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031))).map Grid.toRows)
private def box17503_14_gram1722_run40 : Option (Grid 11) := box17503_14_gram1722_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run40_eq : (box17503_14_gram1722_run32.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031)) = box17503_14_gram1722_run40 := by decide +kernel

private def box17503_14_gram1722_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run40.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a685619460944093867364539762615290526052))).map Grid.toRows)
private def box17503_14_gram1722_run48 : Option (Grid 11) := box17503_14_gram1722_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run48_eq : (box17503_14_gram1722_run40.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a685619460944093867364539762615290526052)) = box17503_14_gram1722_run48 := by decide +kernel

private def box17503_14_gram1722_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run48.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a6856194))).map Grid.toRows)
private def box17503_14_gram1722_run56 : Option (Grid 11) := box17503_14_gram1722_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run56_eq : (box17503_14_gram1722_run48.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a6856194)) = box17503_14_gram1722_run56 := by decide +kernel

private def box17503_14_gram1722_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run56.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a865985098))).map Grid.toRows)
private def box17503_14_gram1722_run64 : Option (Grid 11) := box17503_14_gram1722_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run64_eq : (box17503_14_gram1722_run56.bind (run row17503Orientation.signs 8 0x65216180213051208610321086a932a865985098)) = box17503_14_gram1722_run64 := by decide +kernel

private def box17503_14_gram1722_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1722_run64.bind (run row17503Orientation.signs 2 0x65216180))).map Grid.toRows)
private def box17503_14_gram1722_run72 : Option (Grid 11) := box17503_14_gram1722_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1722_run72_eq : (box17503_14_gram1722_run64.bind (run row17503Orientation.signs 2 0x65216180)) = box17503_14_gram1722_run72 := by decide +kernel

private theorem box17503_14_gram1722_run : box17503_14_gram1721_left.bind (run row17503Orientation.signs 74 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081a251a9415031215095a853a891a861a851a850a886a7a285718387a1a381a081) = box17503_14_gram1722_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081a251a9415031215095a853a891a861a851a850a886a7a285718387a1a381a081 box17503_14_gram1722_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081a251a9415031215095a853a891a861a8 box17503_14_gram1722_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081 box17503_14_gram1722_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a9 box17503_14_gram1722_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295 box17503_14_gram1722_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031 box17503_14_gram1722_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a685619460944093867364539762615290526052 box17503_14_gram1722_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a6856194 box17503_14_gram1722_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x65216180213051208610321086a932a865985098 box17503_14_gram1722_run64_eq (box17503_14_gram1722_run72_eq)))))))))

def box17503_14_gram1722 : Tree 11 := .close 74 0x65216180213051208610321086a932a86598509886a761a7a697217687a582a5a68561946094409386736453976261529052605292a1a271756172616351a25172514031652150212130321032a8659882a58295a285619492a14351a2512130321064a995a88295329575a154a192a193819081a251a9415031215095a853a891a861a851a850a886a7a285718387a1a381a081
private theorem box17503_14_gram1722_checked : box17503_14_gram1722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1721_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1722_run (by decide +kernel)

private def box17503_14_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1721_right.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285435142512150829554a192a1a2515031215095a893a853a851a850a8a285a381))).map Grid.toRows)
private def box17503_14_gram1723_run0 : Option (Grid 11) := box17503_14_gram1723_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1723_run0_eq : (box17503_14_gram1721_right.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285435142512150829554a192a1a2515031215095a893a853a851a850a8a285a381)) = box17503_14_gram1723_run0 := by decide +kernel

private def box17503_14_gram1723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1723_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285435142512150829554a192a1a2515031))).map Grid.toRows)
private def box17503_14_gram1723_run8 : Option (Grid 11) := box17503_14_gram1723_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1723_run8_eq : (box17503_14_gram1723_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285435142512150829554a192a1a2515031)) = box17503_14_gram1723_run8 := by decide +kernel

private def box17503_14_gram1723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1723_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285))).map Grid.toRows)
private def box17503_14_gram1723_run16 : Option (Grid 11) := box17503_14_gram1723_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1723_run16_eq : (box17503_14_gram1723_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285)) = box17503_14_gram1723_run16 := by decide +kernel

private def box17503_14_gram1723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1723_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a25121303210))).map Grid.toRows)
private def box17503_14_gram1723_run24 : Option (Grid 11) := box17503_14_gram1723_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1723_run24_eq : (box17503_14_gram1723_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a25121303210)) = box17503_14_gram1723_run24 := by decide +kernel

private def box17503_14_gram1723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1723_run24.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a8))).map Grid.toRows)
private def box17503_14_gram1723_run32 : Option (Grid 11) := box17503_14_gram1723_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1723_run32_eq : (box17503_14_gram1723_run24.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a8)) = box17503_14_gram1723_run32 := by decide +kernel

private def box17503_14_gram1723_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1723_run32.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25121303210))).map Grid.toRows)
private def box17503_14_gram1723_run40 : Option (Grid 11) := box17503_14_gram1723_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1723_run40_eq : (box17503_14_gram1723_run32.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25121303210)) = box17503_14_gram1723_run40 := by decide +kernel

private def box17503_14_gram1723_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1723_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_14_gram1723_run48 : Option (Grid 11) := box17503_14_gram1723_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1723_run48_eq : (box17503_14_gram1723_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_14_gram1723_run48 := by decide +kernel

private theorem box17503_14_gram1723_run : box17503_14_gram1721_right.bind (run row17503Orientation.signs 49 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285435142512150829554a192a1a2515031215095a893a853a851a850a8a285a381) = box17503_14_gram1723_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285435142512150829554a192a1a2515031215095a893a853a851a850a8a285a381 box17503_14_gram1723_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285435142512150829554a192a1a2515031 box17503_14_gram1723_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285 box17503_14_gram1723_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a25121303210 box17503_14_gram1723_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a8 box17503_14_gram1723_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321032942194429392a142a1a25121303210 box17503_14_gram1723_run40_eq (box17503_14_gram1723_run48_eq))))))

def box17503_14_gram1723 : Tree 11 := .close 49 0x321032942194429392a142a1a2512130321032a882a58295a2512130321095a832a882a58295a285a94392a1a2512130321095a893a882953295a94392a1a251a285435142512150829554a192a1a2515031215095a893a853a851a850a8a285a381
private theorem box17503_14_gram1723_checked : box17503_14_gram1723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1721_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1723_run (by decide +kernel)

def box17503_14_gram1721 : Tree 11 := .split 22 0x829592a1a285829592a1a285829592a1a285829592a195a8a251a941215091a851a850a891a451a4a081a031 8 10 (-83546809029229) box17503_14_gram1722 box17503_14_gram1723
private theorem box17503_14_gram1721_checked : box17503_14_gram1721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1715_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1721_run box17503_14_gram1721_left_eq box17503_14_gram1721_right_eq box17503_14_gram1722_checked box17503_14_gram1723_checked

def box17503_14_gram1715 : Tree 11 := .split 2 0xa0818031 1 10 (132860030457040) box17503_14_gram1716 box17503_14_gram1721
private theorem box17503_14_gram1715_checked : box17503_14_gram1715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1714_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1715_run box17503_14_gram1715_left_eq box17503_14_gram1715_right_eq box17503_14_gram1716_checked box17503_14_gram1721_checked

private def box17503_14_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1714_right.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251215064a995a851989381a941503153a891a861a851a886a787a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1724_run0 : Option (Grid 11) := box17503_14_gram1724_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1724_run0_eq : (box17503_14_gram1714_right.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251215064a995a851989381a941503153a891a861a851a886a787a140a1a381a081)) = box17503_14_gram1724_run0 := by decide +kernel

private def box17503_14_gram1724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1724_run0.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251215064a995a851989381a941503153a8))).map Grid.toRows)
private def box17503_14_gram1724_run8 : Option (Grid 11) := box17503_14_gram1724_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1724_run8_eq : (box17503_14_gram1724_run0.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251215064a995a851989381a941503153a8)) = box17503_14_gram1724_run8 := by decide +kernel

private def box17503_14_gram1724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1724_run8.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251))).map Grid.toRows)
private def box17503_14_gram1724_run16 : Option (Grid 11) := box17503_14_gram1724_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1724_run16_eq : (box17503_14_gram1724_run8.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251)) = box17503_14_gram1724_run16 := by decide +kernel

private def box17503_14_gram1724_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1724_run16.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210))).map Grid.toRows)
private def box17503_14_gram1724_run24 : Option (Grid 11) := box17503_14_gram1724_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1724_run24_eq : (box17503_14_gram1724_run16.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210)) = box17503_14_gram1724_run24 := by decide +kernel

private def box17503_14_gram1724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1724_run24.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a25142512150))).map Grid.toRows)
private def box17503_14_gram1724_run32 : Option (Grid 11) := box17503_14_gram1724_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1724_run32_eq : (box17503_14_gram1724_run24.bind (run row17503Orientation.signs 8 0x8295a285924342969243429692433210429682959243a25142512150)) = box17503_14_gram1724_run32 := by decide +kernel

private def box17503_14_gram1724_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1724_run32.bind (run row17503Orientation.signs 6 0x8295a2859243429692434296))).map Grid.toRows)
private def box17503_14_gram1724_run40 : Option (Grid 11) := box17503_14_gram1724_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1724_run40_eq : (box17503_14_gram1724_run32.bind (run row17503Orientation.signs 6 0x8295a2859243429692434296)) = box17503_14_gram1724_run40 := by decide +kernel

private theorem box17503_14_gram1724_run : box17503_14_gram1714_right.bind (run row17503Orientation.signs 46 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251215064a995a851989381a941503153a891a861a851a886a787a140a1a381a081) = box17503_14_gram1724_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251215064a995a851989381a941503153a891a861a851a886a787a140a1a381a081 box17503_14_gram1724_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251215064a995a851989381a941503153a8 box17503_14_gram1724_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251 box17503_14_gram1724_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210 box17503_14_gram1724_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x8295a285924342969243429692433210429682959243a25142512150 box17503_14_gram1724_run32_eq (box17503_14_gram1724_run40_eq)))))

private def box17503_14_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1724_run40 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1724_left : Option (Grid 11) := box17503_14_gram1724_leftRows.map Grid.ofRows
private theorem box17503_14_gram1724_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1724_run40 0 0 1 10 (132860030457040) false = box17503_14_gram1724_left := by decide +kernel

private def box17503_14_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1724_run40 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1724_right : Option (Grid 11) := box17503_14_gram1724_rightRows.map Grid.ofRows
private theorem box17503_14_gram1724_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1724_run40 0 0 1 10 (132860030457040) true = box17503_14_gram1724_right := by decide +kernel

private def box17503_14_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1724_left.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a2856194504392a14351a25121a064a995a853a88295a28554a192a140a1a381a251a941a031))).map Grid.toRows)
private def box17503_14_gram1725_run0 : Option (Grid 11) := box17503_14_gram1725_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1725_run0_eq : (box17503_14_gram1724_left.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a2856194504392a14351a25121a064a995a853a88295a28554a192a140a1a381a251a941a031)) = box17503_14_gram1725_run0 := by decide +kernel

private def box17503_14_gram1725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1725_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a2856194504392a14351a25121a064a995a853a88295))).map Grid.toRows)
private def box17503_14_gram1725_run8 : Option (Grid 11) := box17503_14_gram1725_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1725_run8_eq : (box17503_14_gram1725_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a2856194504392a14351a25121a064a995a853a88295)) = box17503_14_gram1725_run8 := by decide +kernel

private def box17503_14_gram1725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1725_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a28561945043))).map Grid.toRows)
private def box17503_14_gram1725_run16 : Option (Grid 11) := box17503_14_gram1725_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1725_run16_eq : (box17503_14_gram1725_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a28561945043)) = box17503_14_gram1725_run16 := by decide +kernel

private def box17503_14_gram1725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1725_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a2516521502121303210))).map Grid.toRows)
private def box17503_14_gram1725_run24 : Option (Grid 11) := box17503_14_gram1725_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1725_run24_eq : (box17503_14_gram1725_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a2516521502121303210)) = box17503_14_gram1725_run24 := by decide +kernel

private def box17503_14_gram1725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1725_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a561946052))).map Grid.toRows)
private def box17503_14_gram1725_run32 : Option (Grid 11) := box17503_14_gram1725_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1725_run32_eq : (box17503_14_gram1725_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a561946052)) = box17503_14_gram1725_run32 := by decide +kernel

private def box17503_14_gram1725_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1725_run32.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a2516521))).map Grid.toRows)
private def box17503_14_gram1725_run40 : Option (Grid 11) := box17503_14_gram1725_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1725_run40_eq : (box17503_14_gram1725_run32.bind (run row17503Orientation.signs 8 0xa251a2412130321042963254649292a142a1a27172616451a2516521)) = box17503_14_gram1725_run40 := by decide +kernel

private def box17503_14_gram1725_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1725_run40.bind (run row17503Orientation.signs 6 0xa251a2412130321042963254))).map Grid.toRows)
private def box17503_14_gram1725_run48 : Option (Grid 11) := box17503_14_gram1725_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1725_run48_eq : (box17503_14_gram1725_run40.bind (run row17503Orientation.signs 6 0xa251a2412130321042963254)) = box17503_14_gram1725_run48 := by decide +kernel

private theorem box17503_14_gram1725_run : box17503_14_gram1724_left.bind (run row17503Orientation.signs 54 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a2856194504392a14351a25121a064a995a853a88295a28554a192a140a1a381a251a941a031) = box17503_14_gram1725_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a2856194504392a14351a25121a064a995a853a88295a28554a192a140a1a381a251a941a031 box17503_14_gram1725_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a2856194504392a14351a25121a064a995a853a88295 box17503_14_gram1725_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a28561945043 box17503_14_gram1725_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a2516521502121303210 box17503_14_gram1725_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a561946052 box17503_14_gram1725_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa251a2412130321042963254649292a142a1a27172616451a2516521 box17503_14_gram1725_run40_eq (box17503_14_gram1725_run48_eq))))))

def box17503_14_gram1725 : Tree 11 := .close 54 0xa251a2412130321042963254649292a142a1a27172616451a251652121306120321032a8429682a56194605254a192a16451a251652150212130321032a86598519882a58295a2856194504392a14351a25121a064a995a853a88295a28554a192a140a1a381a251a941a031
private theorem box17503_14_gram1725_checked : box17503_14_gram1725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1724_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1725_run (by decide +kernel)

private def box17503_14_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1724_right.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a891a861a851a8659886a7a69791a451a497a187a184a154a1a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram1726_run0 : Option (Grid 11) := box17503_14_gram1726_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1726_run0_eq : (box17503_14_gram1724_right.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a891a861a851a8659886a7a69791a451a497a187a184a154a1a381a081a941a031)) = box17503_14_gram1726_run0 := by decide +kernel

private def box17503_14_gram1726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1726_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a891a861a851a8659886a7a69791a451a4))).map Grid.toRows)
private def box17503_14_gram1726_run8 : Option (Grid 11) := box17503_14_gram1726_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1726_run8_eq : (box17503_14_gram1726_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a891a861a851a8659886a7a69791a451a4)) = box17503_14_gram1726_run8 := by decide +kernel

private def box17503_14_gram1726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1726_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a8))).map Grid.toRows)
private def box17503_14_gram1726_run16 : Option (Grid 11) := box17503_14_gram1726_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1726_run16_eq : (box17503_14_gram1726_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a8)) = box17503_14_gram1726_run16 := by decide +kernel

private def box17503_14_gram1726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1726_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251))).map Grid.toRows)
private def box17503_14_gram1726_run24 : Option (Grid 11) := box17503_14_gram1726_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1726_run24_eq : (box17503_14_gram1726_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251)) = box17503_14_gram1726_run24 := by decide +kernel

private def box17503_14_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1726_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697))).map Grid.toRows)
private def box17503_14_gram1726_run32 : Option (Grid 11) := box17503_14_gram1726_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1726_run32_eq : (box17503_14_gram1726_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a251a24164802130321086a932a85198a697)) = box17503_14_gram1726_run32 := by decide +kernel

private def box17503_14_gram1726_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1726_run32.bind (run row17503Orientation.signs 4 0x964292a142a1a251))).map Grid.toRows)
private def box17503_14_gram1726_run40 : Option (Grid 11) := box17503_14_gram1726_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1726_run40_eq : (box17503_14_gram1726_run32.bind (run row17503Orientation.signs 4 0x964292a142a1a251)) = box17503_14_gram1726_run40 := by decide +kernel

private theorem box17503_14_gram1726_run : box17503_14_gram1724_right.bind (run row17503Orientation.signs 44 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a891a861a851a8659886a7a69791a451a497a187a184a154a1a381a081a941a031) = box17503_14_gram1726_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a891a861a851a8659886a7a69791a451a497a187a184a154a1a381a081a941a031 box17503_14_gram1726_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a891a861a851a8659886a7a69791a451a4 box17503_14_gram1726_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a8 box17503_14_gram1726_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251 box17503_14_gram1726_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x964292a142a1a251a24164802130321086a932a85198a697 box17503_14_gram1726_run32_eq (box17503_14_gram1726_run40_eq)))))

def box17503_14_gram1726 : Tree 11 := .close 44 0x964292a142a1a251a24164802130321086a932a85198a697429682a56084605297a192a16451a251a94150316521502121a0a21095a853a891a861a851a8659886a7a69791a451a497a187a184a154a1a381a081a941a031
private theorem box17503_14_gram1726_checked : box17503_14_gram1726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1724_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1726_run (by decide +kernel)

def box17503_14_gram1724 : Tree 11 := .split 46 0x8295a285924342969243429692433210429682959243a2514251215032104296924350434251403121503210657143515198619475a154a192a1a251215064a995a851989381a941503153a891a861a851a886a787a140a1a381a081 1 10 (132860030457040) box17503_14_gram1725 box17503_14_gram1726
private theorem box17503_14_gram1724_checked : box17503_14_gram1724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1714_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1724_run box17503_14_gram1724_left_eq box17503_14_gram1724_right_eq box17503_14_gram1725_checked box17503_14_gram1726_checked

def box17503_14_gram1714 : Tree 11 := .split 4 0x9031503153a891a8 1 8 (188687280159868) box17503_14_gram1715 box17503_14_gram1724
private theorem box17503_14_gram1714_checked : box17503_14_gram1714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1706_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1714_run box17503_14_gram1714_left_eq box17503_14_gram1714_right_eq box17503_14_gram1715_checked box17503_14_gram1724_checked

def box17503_14_gram1706 : Tree 11 := .split 8 0x954353a854a14381a310519884a1a031 8 10 (-89710961707705) box17503_14_gram1707 box17503_14_gram1714
theorem box17503_14_gram1706_checked : box17503_14_gram1706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1705_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1706_run box17503_14_gram1706_left_eq box17503_14_gram1706_right_eq box17503_14_gram1707_checked box17503_14_gram1714_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
