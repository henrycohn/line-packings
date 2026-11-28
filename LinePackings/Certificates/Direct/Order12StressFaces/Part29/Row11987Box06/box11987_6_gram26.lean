module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box06.Bounds

/-! # Gram checks for row 11987 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram0_right.bind (run row11987Orientation.signs 8 0x407170a5b085a085b875b07560528750))).map Grid.toRows)
private def box11987_6_gram26_run0 : Option (Grid 12) := box11987_6_gram26_run0Rows.map Grid.ofRows
private theorem box11987_6_gram26_run0_eq : (box11987_6_gram0_right.bind (run row11987Orientation.signs 8 0x407170a5b085a085b875b07560528750)) = box11987_6_gram26_run0 := by decide +kernel

private theorem box11987_6_gram26_run : box11987_6_gram0_right.bind (run row11987Orientation.signs 8 0x407170a5b085a085b875b07560528750) = box11987_6_gram26_run0 :=
  box11987_6_gram26_run0_eq

private def box11987_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram26_run0 0 0 0 7 (75161352517974) false).map Grid.toRows)
private def box11987_6_gram26_left : Option (Grid 12) := box11987_6_gram26_leftRows.map Grid.ofRows
private theorem box11987_6_gram26_left_eq : splitChild? row11987Orientation.signs box11987_6_gram26_run0 0 0 0 7 (75161352517974) false = box11987_6_gram26_left := by decide +kernel

private def box11987_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram26_run0 0 0 0 7 (75161352517974) true).map Grid.toRows)
private def box11987_6_gram26_right : Option (Grid 12) := box11987_6_gram26_rightRows.map Grid.ofRows
private theorem box11987_6_gram26_right_eq : splitChild? row11987Orientation.signs box11987_6_gram26_run0 0 0 0 7 (75161352517974) true = box11987_6_gram26_right := by decide +kernel

private def box11987_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram26_left.bind (run row11987Orientation.signs 10 0x54bab37553404310421040715480b47084702170))).map Grid.toRows)
private def box11987_6_gram27_run0 : Option (Grid 12) := box11987_6_gram27_run0Rows.map Grid.ofRows
private theorem box11987_6_gram27_run0_eq : (box11987_6_gram26_left.bind (run row11987Orientation.signs 10 0x54bab37553404310421040715480b47084702170)) = box11987_6_gram27_run0 := by decide +kernel

private theorem box11987_6_gram27_run : box11987_6_gram26_left.bind (run row11987Orientation.signs 10 0x54bab37553404310421040715480b47084702170) = box11987_6_gram27_run0 :=
  box11987_6_gram27_run0_eq

private def box11987_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram27_run0 0 0 0 5 (152065802003162) false).map Grid.toRows)
private def box11987_6_gram27_left : Option (Grid 12) := box11987_6_gram27_leftRows.map Grid.ofRows
private theorem box11987_6_gram27_left_eq : splitChild? row11987Orientation.signs box11987_6_gram27_run0 0 0 0 5 (152065802003162) false = box11987_6_gram27_left := by decide +kernel

private def box11987_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram27_run0 0 0 0 5 (152065802003162) true).map Grid.toRows)
private def box11987_6_gram27_right : Option (Grid 12) := box11987_6_gram27_rightRows.map Grid.ofRows
private theorem box11987_6_gram27_right_eq : splitChild? row11987Orientation.signs box11987_6_gram27_run0 0 0 0 5 (152065802003162) true = box11987_6_gram27_right := by decide +kernel

private theorem box11987_6_gram28_run : box11987_6_gram27_left.bind (run row11987Orientation.signs 0 0x0) = box11987_6_gram27_left :=
  run_from_zero row11987Orientation.signs 0 box11987_6_gram27_left

private def box11987_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram27_left 0 0 0 7 (49841089900423) false).map Grid.toRows)
private def box11987_6_gram28_left : Option (Grid 12) := box11987_6_gram28_leftRows.map Grid.ofRows
private theorem box11987_6_gram28_left_eq : splitChild? row11987Orientation.signs box11987_6_gram27_left 0 0 0 7 (49841089900423) false = box11987_6_gram28_left := by decide +kernel

private def box11987_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram27_left 0 0 0 7 (49841089900423) true).map Grid.toRows)
private def box11987_6_gram28_right : Option (Grid 12) := box11987_6_gram28_rightRows.map Grid.ofRows
private theorem box11987_6_gram28_right_eq : splitChild? row11987Orientation.signs box11987_6_gram27_left 0 0 0 7 (49841089900423) true = box11987_6_gram28_right := by decide +kernel

private def box11987_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram28_left.bind (run row11987Orientation.signs 32 0xb375b1a45174b054a183b073b470b370427054baa3b753b7b2767285b375b07376b26072b2518231b470b3702170b13053b7b2767285b375b1a48254b054a1835183b07376b251748231b37042702170534054baa3b7b276b2857285b3758254b0545480b4708470b37042705340514053a8b875a875b054b0734071823154808470817021708730))).map Grid.toRows)
private def box11987_6_gram29_run0 : Option (Grid 12) := box11987_6_gram29_run0Rows.map Grid.ofRows
private theorem box11987_6_gram29_run0_eq : (box11987_6_gram28_left.bind (run row11987Orientation.signs 32 0xb375b1a45174b054a183b073b470b370427054baa3b753b7b2767285b375b07376b26072b2518231b470b3702170b13053b7b2767285b375b1a48254b054a1835183b07376b251748231b37042702170534054baa3b7b276b2857285b3758254b0545480b4708470b37042705340514053a8b875a875b054b0734071823154808470817021708730)) = box11987_6_gram29_run0 := by decide +kernel

private def box11987_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram29_run0.bind (run row11987Orientation.signs 32 0xb375b1a45174b054a183b073b470b370427054baa3b753b7b2767285b375b07376b26072b2518231b470b3702170b13053b7b2767285b375b1a48254b054a1835183b07376b25174))).map Grid.toRows)
private def box11987_6_gram29_run32 : Option (Grid 12) := box11987_6_gram29_run32Rows.map Grid.ofRows
private theorem box11987_6_gram29_run32_eq : (box11987_6_gram29_run0.bind (run row11987Orientation.signs 32 0xb375b1a45174b054a183b073b470b370427054baa3b753b7b2767285b375b07376b26072b2518231b470b3702170b13053b7b2767285b375b1a48254b054a1835183b07376b25174)) = box11987_6_gram29_run32 := by decide +kernel

private def box11987_6_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram29_run32.bind (run row11987Orientation.signs 4 0xb375b1a45174b054))).map Grid.toRows)
private def box11987_6_gram29_run64 : Option (Grid 12) := box11987_6_gram29_run64Rows.map Grid.ofRows
private theorem box11987_6_gram29_run64_eq : (box11987_6_gram29_run32.bind (run row11987Orientation.signs 4 0xb375b1a45174b054)) = box11987_6_gram29_run64 := by decide +kernel

private theorem box11987_6_gram29_run : box11987_6_gram28_left.bind (run row11987Orientation.signs 68 0xb375b1a45174b054a183b073b470b370427054baa3b753b7b2767285b375b07376b26072b2518231b470b3702170b13053b7b2767285b375b1a48254b054a1835183b07376b251748231b37042702170534054baa3b7b276b2857285b3758254b0545480b4708470b37042705340514053a8b875a875b054b0734071823154808470817021708730) = box11987_6_gram29_run64 :=
  run_from_eq row11987Orientation.signs 32 36 0xb375b1a45174b054a183b073b470b370427054baa3b753b7b2767285b375b07376b26072b2518231b470b3702170b13053b7b2767285b375b1a48254b054a1835183b07376b251748231b37042702170534054baa3b7b276b2857285b3758254b0545480b4708470b37042705340514053a8b875a875b054b0734071823154808470817021708730 box11987_6_gram29_run0_eq (run_from_eq row11987Orientation.signs 32 4 0xb375b1a45174b054a183b073b470b370427054baa3b753b7b2767285b375b07376b26072b2518231b470b3702170b13053b7b2767285b375b1a48254b054a1835183b07376b25174 box11987_6_gram29_run32_eq (box11987_6_gram29_run64_eq))

private def box11987_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram29_run64 0 0 0 5 (132565865379993) false).map Grid.toRows)
private def box11987_6_gram29_left : Option (Grid 12) := box11987_6_gram29_leftRows.map Grid.ofRows
private theorem box11987_6_gram29_left_eq : splitChild? row11987Orientation.signs box11987_6_gram29_run64 0 0 0 5 (132565865379993) false = box11987_6_gram29_left := by decide +kernel

private def box11987_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram29_run64 0 0 0 5 (132565865379993) true).map Grid.toRows)
private def box11987_6_gram29_right : Option (Grid 12) := box11987_6_gram29_rightRows.map Grid.ofRows
private theorem box11987_6_gram29_right_eq : splitChild? row11987Orientation.signs box11987_6_gram29_run64 0 0 0 5 (132565865379993) true = box11987_6_gram29_right := by decide +kernel

private def box11987_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram29_left.bind (run row11987Orientation.signs 1 0x5470))).map Grid.toRows)
private def box11987_6_gram30_run0 : Option (Grid 12) := box11987_6_gram30_run0Rows.map Grid.ofRows
private theorem box11987_6_gram30_run0_eq : (box11987_6_gram29_left.bind (run row11987Orientation.signs 1 0x5470)) = box11987_6_gram30_run0 := by decide +kernel

private theorem box11987_6_gram30_run : box11987_6_gram29_left.bind (run row11987Orientation.signs 1 0x5470) = box11987_6_gram30_run0 :=
  box11987_6_gram30_run0_eq

def box11987_6_gram30 : Tree 12 := .close 1 0x5470
private theorem box11987_6_gram30_checked : box11987_6_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram30_run (by decide +kernel)

private def box11987_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram29_right.bind (run row11987Orientation.signs 32 0x706460b26472407276424071b251742176b0647042702170b13051b8649842b6b27681b5b2857285b375b1a48694517460748254b054a183718360b286b076b0b4805480847064708170b850845082505340873053a8a3b7b27681b580b5b285b085a875b375437551748254b154b0545183875376b26052b25182315480b47084708170b85087505340b1305130))).map Grid.toRows)
private def box11987_6_gram31_run0 : Option (Grid 12) := box11987_6_gram31_run0Rows.map Grid.ofRows
private theorem box11987_6_gram31_run0_eq : (box11987_6_gram29_right.bind (run row11987Orientation.signs 32 0x706460b26472407276424071b251742176b0647042702170b13051b8649842b6b27681b5b2857285b375b1a48694517460748254b054a183718360b286b076b0b4805480847064708170b850845082505340873053a8a3b7b27681b580b5b285b085a875b375437551748254b154b0545183875376b26052b25182315480b47084708170b85087505340b1305130)) = box11987_6_gram31_run0 := by decide +kernel

private def box11987_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram31_run0.bind (run row11987Orientation.signs 32 0x706460b26472407276424071b251742176b0647042702170b13051b8649842b6b27681b5b2857285b375b1a48694517460748254b054a183718360b286b076b0b4805480847064708170b8508450))).map Grid.toRows)
private def box11987_6_gram31_run32 : Option (Grid 12) := box11987_6_gram31_run32Rows.map Grid.ofRows
private theorem box11987_6_gram31_run32_eq : (box11987_6_gram31_run0.bind (run row11987Orientation.signs 32 0x706460b26472407276424071b251742176b0647042702170b13051b8649842b6b27681b5b2857285b375b1a48694517460748254b054a183718360b286b076b0b4805480847064708170b8508450)) = box11987_6_gram31_run32 := by decide +kernel

private def box11987_6_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram31_run32.bind (run row11987Orientation.signs 7 0x706460b26472407276424071b251))).map Grid.toRows)
private def box11987_6_gram31_run64 : Option (Grid 12) := box11987_6_gram31_run64Rows.map Grid.ofRows
private theorem box11987_6_gram31_run64_eq : (box11987_6_gram31_run32.bind (run row11987Orientation.signs 7 0x706460b26472407276424071b251)) = box11987_6_gram31_run64 := by decide +kernel

private theorem box11987_6_gram31_run : box11987_6_gram29_right.bind (run row11987Orientation.signs 71 0x706460b26472407276424071b251742176b0647042702170b13051b8649842b6b27681b5b2857285b375b1a48694517460748254b054a183718360b286b076b0b4805480847064708170b850845082505340873053a8a3b7b27681b580b5b285b085a875b375437551748254b154b0545183875376b26052b25182315480b47084708170b85087505340b1305130) = box11987_6_gram31_run64 :=
  run_from_eq row11987Orientation.signs 32 39 0x706460b26472407276424071b251742176b0647042702170b13051b8649842b6b27681b5b2857285b375b1a48694517460748254b054a183718360b286b076b0b4805480847064708170b850845082505340873053a8a3b7b27681b580b5b285b085a875b375437551748254b154b0545183875376b26052b25182315480b47084708170b85087505340b1305130 box11987_6_gram31_run0_eq (run_from_eq row11987Orientation.signs 32 7 0x706460b26472407276424071b251742176b0647042702170b13051b8649842b6b27681b5b2857285b375b1a48694517460748254b054a183718360b286b076b0b4805480847064708170b8508450 box11987_6_gram31_run32_eq (box11987_6_gram31_run64_eq))

def box11987_6_gram31 : Tree 12 := .close 71 0x706460b26472407276424071b251742176b0647042702170b13051b8649842b6b27681b5b2857285b375b1a48694517460748254b054a183718360b286b076b0b4805480847064708170b850845082505340873053a8a3b7b27681b580b5b285b085a875b375437551748254b154b0545183875376b26052b25182315480b47084708170b85087505340b1305130
private theorem box11987_6_gram31_checked : box11987_6_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram31_run (by decide +kernel)

def box11987_6_gram29 : Tree 12 := .split 68 0xb375b1a45174b054a183b073b470b370427054baa3b753b7b2767285b375b07376b26072b2518231b470b3702170b13053b7b2767285b375b1a48254b054a1835183b07376b251748231b37042702170534054baa3b7b276b2857285b3758254b0545480b4708470b37042705340514053a8b875a875b054b0734071823154808470817021708730 0 5 (132565865379993) box11987_6_gram30 box11987_6_gram31
private theorem box11987_6_gram29_checked : box11987_6_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram29_run box11987_6_gram29_left_eq box11987_6_gram29_right_eq box11987_6_gram30_checked box11987_6_gram31_checked

private def box11987_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram28_right.bind (run row11987Orientation.signs 5 0x431090a4a07440717130))).map Grid.toRows)
private def box11987_6_gram32_run0 : Option (Grid 12) := box11987_6_gram32_run0Rows.map Grid.ofRows
private theorem box11987_6_gram32_run0_eq : (box11987_6_gram28_right.bind (run row11987Orientation.signs 5 0x431090a4a07440717130)) = box11987_6_gram32_run0 := by decide +kernel

private theorem box11987_6_gram32_run : box11987_6_gram28_right.bind (run row11987Orientation.signs 5 0x431090a4a07440717130) = box11987_6_gram32_run0 :=
  box11987_6_gram32_run0_eq

private def box11987_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram32_run0 0 0 0 5 (132565865379993) false).map Grid.toRows)
private def box11987_6_gram32_left : Option (Grid 12) := box11987_6_gram32_leftRows.map Grid.ofRows
private theorem box11987_6_gram32_left_eq : splitChild? row11987Orientation.signs box11987_6_gram32_run0 0 0 0 5 (132565865379993) false = box11987_6_gram32_left := by decide +kernel

private def box11987_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram32_run0 0 0 0 5 (132565865379993) true).map Grid.toRows)
private def box11987_6_gram32_right : Option (Grid 12) := box11987_6_gram32_rightRows.map Grid.ofRows
private theorem box11987_6_gram32_right_eq : splitChild? row11987Orientation.signs box11987_6_gram32_run0 0 0 0 5 (132565865379993) true = box11987_6_gram32_right := by decide +kernel

private def box11987_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram32_left.bind (run row11987Orientation.signs 11 0xb27687b576b2b850b2a7b276b0548450a25054bab450))).map Grid.toRows)
private def box11987_6_gram33_run0 : Option (Grid 12) := box11987_6_gram33_run0Rows.map Grid.ofRows
private theorem box11987_6_gram33_run0_eq : (box11987_6_gram32_left.bind (run row11987Orientation.signs 11 0xb27687b576b2b850b2a7b276b0548450a25054bab450)) = box11987_6_gram33_run0 := by decide +kernel

private theorem box11987_6_gram33_run : box11987_6_gram32_left.bind (run row11987Orientation.signs 11 0xb27687b576b2b850b2a7b276b0548450a25054bab450) = box11987_6_gram33_run0 :=
  box11987_6_gram33_run0_eq

private def box11987_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram33_run0 0 0 0 7 (62501221209198) false).map Grid.toRows)
private def box11987_6_gram33_left : Option (Grid 12) := box11987_6_gram33_leftRows.map Grid.ofRows
private theorem box11987_6_gram33_left_eq : splitChild? row11987Orientation.signs box11987_6_gram33_run0 0 0 0 7 (62501221209198) false = box11987_6_gram33_left := by decide +kernel

private def box11987_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram33_run0 0 0 0 7 (62501221209198) true).map Grid.toRows)
private def box11987_6_gram33_right : Option (Grid 12) := box11987_6_gram33_rightRows.map Grid.ofRows
private theorem box11987_6_gram33_right_eq : splitChild? row11987Orientation.signs box11987_6_gram33_run0 0 0 0 7 (62501221209198) true = box11987_6_gram33_right := by decide +kernel

private def box11987_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram33_left.bind (run row11987Orientation.signs 32 0xb096b985b07590846074507490a3954360b2407176b08470647054704370b8507450b25053404310a3b7a0b7b276b07540759384b05476b240715480b4708470b37043707130))).map Grid.toRows)
private def box11987_6_gram34_run0 : Option (Grid 12) := box11987_6_gram34_run0Rows.map Grid.ofRows
private theorem box11987_6_gram34_run0_eq : (box11987_6_gram33_left.bind (run row11987Orientation.signs 32 0xb096b985b07590846074507490a3954360b2407176b08470647054704370b8507450b25053404310a3b7a0b7b276b07540759384b05476b240715480b4708470b37043707130)) = box11987_6_gram34_run0 := by decide +kernel

private def box11987_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram34_run0.bind (run row11987Orientation.signs 3 0xb096b985b075))).map Grid.toRows)
private def box11987_6_gram34_run32 : Option (Grid 12) := box11987_6_gram34_run32Rows.map Grid.ofRows
private theorem box11987_6_gram34_run32_eq : (box11987_6_gram34_run0.bind (run row11987Orientation.signs 3 0xb096b985b075)) = box11987_6_gram34_run32 := by decide +kernel

private theorem box11987_6_gram34_run : box11987_6_gram33_left.bind (run row11987Orientation.signs 35 0xb096b985b07590846074507490a3954360b2407176b08470647054704370b8507450b25053404310a3b7a0b7b276b07540759384b05476b240715480b4708470b37043707130) = box11987_6_gram34_run32 :=
  run_from_eq row11987Orientation.signs 32 3 0xb096b985b07590846074507490a3954360b2407176b08470647054704370b8507450b25053404310a3b7a0b7b276b07540759384b05476b240715480b4708470b37043707130 box11987_6_gram34_run0_eq (box11987_6_gram34_run32_eq)

def box11987_6_gram34 : Tree 12 := .close 35 0xb096b985b07590846074507490a3954360b2407176b08470647054704370b8507450b25053404310a3b7a0b7b276b07540759384b05476b240715480b4708470b37043707130
private theorem box11987_6_gram34_checked : box11987_6_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram34_run (by decide +kernel)

private def box11987_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram33_right.bind (run row11987Orientation.signs 25 0xb296b985b28592439580b85095a842b6a875938490848254b0545480b4708470647043708450807342714071327087507130))).map Grid.toRows)
private def box11987_6_gram35_run0 : Option (Grid 12) := box11987_6_gram35_run0Rows.map Grid.ofRows
private theorem box11987_6_gram35_run0_eq : (box11987_6_gram33_right.bind (run row11987Orientation.signs 25 0xb296b985b28592439580b85095a842b6a875938490848254b0545480b4708470647043708450807342714071327087507130)) = box11987_6_gram35_run0 := by decide +kernel

private theorem box11987_6_gram35_run : box11987_6_gram33_right.bind (run row11987Orientation.signs 25 0xb296b985b28592439580b85095a842b6a875938490848254b0545480b4708470647043708450807342714071327087507130) = box11987_6_gram35_run0 :=
  box11987_6_gram35_run0_eq

def box11987_6_gram35 : Tree 12 := .close 25 0xb296b985b28592439580b85095a842b6a875938490848254b0545480b4708470647043708450807342714071327087507130
private theorem box11987_6_gram35_checked : box11987_6_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram35_run (by decide +kernel)

def box11987_6_gram33 : Tree 12 := .split 11 0xb27687b576b2b850b2a7b276b0548450a25054bab450 0 7 (62501221209198) box11987_6_gram34 box11987_6_gram35
private theorem box11987_6_gram33_checked : box11987_6_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram33_run box11987_6_gram33_left_eq box11987_6_gram33_right_eq box11987_6_gram34_checked box11987_6_gram35_checked

private def box11987_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram32_right.bind (run row11987Orientation.signs 23 0xb096b985b87590846074407176b074a095808470713090a880b570a5b085a085a875b07590846052847087508450))).map Grid.toRows)
private def box11987_6_gram36_run0 : Option (Grid 12) := box11987_6_gram36_run0Rows.map Grid.ofRows
private theorem box11987_6_gram36_run0_eq : (box11987_6_gram32_right.bind (run row11987Orientation.signs 23 0xb096b985b87590846074407176b074a095808470713090a880b570a5b085a085a875b07590846052847087508450)) = box11987_6_gram36_run0 := by decide +kernel

private theorem box11987_6_gram36_run : box11987_6_gram32_right.bind (run row11987Orientation.signs 23 0xb096b985b87590846074407176b074a095808470713090a880b570a5b085a085a875b07590846052847087508450) = box11987_6_gram36_run0 :=
  box11987_6_gram36_run0_eq

def box11987_6_gram36 : Tree 12 := .close 23 0xb096b985b87590846074407176b074a095808470713090a880b570a5b085a085a875b07590846052847087508450
private theorem box11987_6_gram36_checked : box11987_6_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram36_run (by decide +kernel)

def box11987_6_gram32 : Tree 12 := .split 5 0x431090a4a07440717130 0 5 (132565865379993) box11987_6_gram33 box11987_6_gram36
private theorem box11987_6_gram32_checked : box11987_6_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram32_run box11987_6_gram32_left_eq box11987_6_gram32_right_eq box11987_6_gram33_checked box11987_6_gram36_checked

def box11987_6_gram28 : Tree 12 := .split 0 0x0 0 7 (49841089900423) box11987_6_gram29 box11987_6_gram32
private theorem box11987_6_gram28_checked : box11987_6_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram28_run box11987_6_gram28_left_eq box11987_6_gram28_right_eq box11987_6_gram29_checked box11987_6_gram32_checked

private def box11987_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram27_right.bind (run row11987Orientation.signs 15 0x431043baa3b740a770b5b385b085a085b375b075b4534351548053405130))).map Grid.toRows)
private def box11987_6_gram37_run0 : Option (Grid 12) := box11987_6_gram37_run0Rows.map Grid.ofRows
private theorem box11987_6_gram37_run0_eq : (box11987_6_gram27_right.bind (run row11987Orientation.signs 15 0x431043baa3b740a770b5b385b085a085b375b075b4534351548053405130)) = box11987_6_gram37_run0 := by decide +kernel

private theorem box11987_6_gram37_run : box11987_6_gram27_right.bind (run row11987Orientation.signs 15 0x431043baa3b740a770b5b385b085a085b375b075b4534351548053405130) = box11987_6_gram37_run0 :=
  box11987_6_gram37_run0_eq

def box11987_6_gram37 : Tree 12 := .close 15 0x431043baa3b740a770b5b385b085a085b375b075b4534351548053405130
private theorem box11987_6_gram37_checked : box11987_6_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram37_run (by decide +kernel)

def box11987_6_gram27 : Tree 12 := .split 10 0x54bab37553404310421040715480b47084702170 0 5 (152065802003162) box11987_6_gram28 box11987_6_gram37
private theorem box11987_6_gram27_checked : box11987_6_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram27_run box11987_6_gram27_left_eq box11987_6_gram27_right_eq box11987_6_gram28_checked box11987_6_gram37_checked

private def box11987_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram26_right.bind (run row11987Orientation.signs 24 0xb276b0758073407176b084a082a0713050b8a0b770a5b07550b8b07542a0a250a0b750b7b875b0758073607250728750))).map Grid.toRows)
private def box11987_6_gram38_run0 : Option (Grid 12) := box11987_6_gram38_run0Rows.map Grid.ofRows
private theorem box11987_6_gram38_run0_eq : (box11987_6_gram26_right.bind (run row11987Orientation.signs 24 0xb276b0758073407176b084a082a0713050b8a0b770a5b07550b8b07542a0a250a0b750b7b875b0758073607250728750)) = box11987_6_gram38_run0 := by decide +kernel

private theorem box11987_6_gram38_run : box11987_6_gram26_right.bind (run row11987Orientation.signs 24 0xb276b0758073407176b084a082a0713050b8a0b770a5b07550b8b07542a0a250a0b750b7b875b0758073607250728750) = box11987_6_gram38_run0 :=
  box11987_6_gram38_run0_eq

private def box11987_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram38_run0 0 0 0 5 (130285351792940) false).map Grid.toRows)
private def box11987_6_gram38_left : Option (Grid 12) := box11987_6_gram38_leftRows.map Grid.ofRows
private theorem box11987_6_gram38_left_eq : splitChild? row11987Orientation.signs box11987_6_gram38_run0 0 0 0 5 (130285351792940) false = box11987_6_gram38_left := by decide +kernel

private def box11987_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram38_run0 0 0 0 5 (130285351792940) true).map Grid.toRows)
private def box11987_6_gram38_right : Option (Grid 12) := box11987_6_gram38_rightRows.map Grid.ofRows
private theorem box11987_6_gram38_right_eq : splitChild? row11987Orientation.signs box11987_6_gram38_run0 0 0 0 5 (130285351792940) true = box11987_6_gram38_right := by decide +kernel

private def box11987_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram38_left.bind (run row11987Orientation.signs 32 0x1075706460527642407176b064704250654074ba54ba649842b6b28572858694607460b2407186b076b054a0b480847064708450825074bab2766074807376b260b24071b48084706470713074bab27670a5b2857285b07576b2b4808450b2508250))).map Grid.toRows)
private def box11987_6_gram39_run0 : Option (Grid 12) := box11987_6_gram39_run0Rows.map Grid.ofRows
private theorem box11987_6_gram39_run0_eq : (box11987_6_gram38_left.bind (run row11987Orientation.signs 32 0x1075706460527642407176b064704250654074ba54ba649842b6b28572858694607460b2407186b076b054a0b480847064708450825074bab2766074807376b260b24071b48084706470713074bab27670a5b2857285b07576b2b4808450b2508250)) = box11987_6_gram39_run0 := by decide +kernel

private def box11987_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram39_run0.bind (run row11987Orientation.signs 17 0x1075706460527642407176b064704250654074ba54ba649842b6b285728586946074))).map Grid.toRows)
private def box11987_6_gram39_run32 : Option (Grid 12) := box11987_6_gram39_run32Rows.map Grid.ofRows
private theorem box11987_6_gram39_run32_eq : (box11987_6_gram39_run0.bind (run row11987Orientation.signs 17 0x1075706460527642407176b064704250654074ba54ba649842b6b285728586946074)) = box11987_6_gram39_run32 := by decide +kernel

private theorem box11987_6_gram39_run : box11987_6_gram38_left.bind (run row11987Orientation.signs 49 0x1075706460527642407176b064704250654074ba54ba649842b6b28572858694607460b2407186b076b054a0b480847064708450825074bab2766074807376b260b24071b48084706470713074bab27670a5b2857285b07576b2b4808450b2508250) = box11987_6_gram39_run32 :=
  run_from_eq row11987Orientation.signs 32 17 0x1075706460527642407176b064704250654074ba54ba649842b6b28572858694607460b2407186b076b054a0b480847064708450825074bab2766074807376b260b24071b48084706470713074bab27670a5b2857285b07576b2b4808450b2508250 box11987_6_gram39_run0_eq (box11987_6_gram39_run32_eq)

def box11987_6_gram39 : Tree 12 := .close 49 0x1075706460527642407176b064704250654074ba54ba649842b6b28572858694607460b2407186b076b054a0b480847064708450825074bab2766074807376b260b24071b48084706470713074bab27670a5b2857285b07576b2b4808450b2508250
private theorem box11987_6_gram39_checked : box11987_6_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram39_run (by decide +kernel)

private def box11987_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram38_right.bind (run row11987Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11987_6_gram40_run0 : Option (Grid 12) := box11987_6_gram40_run0Rows.map Grid.ofRows
private theorem box11987_6_gram40_run0_eq : (box11987_6_gram38_right.bind (run row11987Orientation.signs 1 0x7150)) = box11987_6_gram40_run0 := by decide +kernel

private theorem box11987_6_gram40_run : box11987_6_gram38_right.bind (run row11987Orientation.signs 1 0x7150) = box11987_6_gram40_run0 :=
  box11987_6_gram40_run0_eq

def box11987_6_gram40 : Tree 12 := .close 1 0x7150
private theorem box11987_6_gram40_checked : box11987_6_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram40_run (by decide +kernel)

def box11987_6_gram38 : Tree 12 := .split 24 0xb276b0758073407176b084a082a0713050b8a0b770a5b07550b8b07542a0a250a0b750b7b875b0758073607250728750 0 5 (130285351792940) box11987_6_gram39 box11987_6_gram40
private theorem box11987_6_gram38_checked : box11987_6_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram38_run box11987_6_gram38_left_eq box11987_6_gram38_right_eq box11987_6_gram39_checked box11987_6_gram40_checked

def box11987_6_gram26 : Tree 12 := .split 8 0x407170a5b085a085b875b07560528750 0 7 (75161352517974) box11987_6_gram27 box11987_6_gram38
theorem box11987_6_gram26_checked : box11987_6_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram26_run box11987_6_gram26_left_eq box11987_6_gram26_right_eq box11987_6_gram27_checked box11987_6_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
