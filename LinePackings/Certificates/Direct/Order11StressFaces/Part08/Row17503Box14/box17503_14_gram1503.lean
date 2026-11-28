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
private def box17503_14_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1483_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram1503_run0 : Option (Grid 11) := box17503_14_gram1503_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1503_run0_eq : (box17503_14_gram1483_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram1503_run0 := by decide +kernel

private theorem box17503_14_gram1503_run : box17503_14_gram1483_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram1503_run0 :=
  box17503_14_gram1503_run0_eq

private def box17503_14_gram1503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1503_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1503_left : Option (Grid 11) := box17503_14_gram1503_leftRows.map Grid.ofRows
private theorem box17503_14_gram1503_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1503_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1503_left := by decide +kernel

private def box17503_14_gram1503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1503_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1503_right : Option (Grid 11) := box17503_14_gram1503_rightRows.map Grid.ofRows
private theorem box17503_14_gram1503_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1503_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1503_right := by decide +kernel

private def box17503_14_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1503_left.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25190a1a081a941903151a8a083a3818031))).map Grid.toRows)
private def box17503_14_gram1504_run0 : Option (Grid 11) := box17503_14_gram1504_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1504_run0_eq : (box17503_14_gram1503_left.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25190a1a081a941903151a8a083a3818031)) = box17503_14_gram1504_run0 := by decide +kernel

private def box17503_14_gram1504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1504_run0.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_14_gram1504_run8 : Option (Grid 11) := box17503_14_gram1504_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1504_run8_eq : (box17503_14_gram1504_run0.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_14_gram1504_run8 := by decide +kernel

private def box17503_14_gram1504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1504_run8.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_14_gram1504_run16 : Option (Grid 11) := box17503_14_gram1504_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1504_run16_eq : (box17503_14_gram1504_run8.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_14_gram1504_run16 := by decide +kernel

private def box17503_14_gram1504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1504_run16.bind (run row17503Orientation.signs 3 0xa28582a0a251))).map Grid.toRows)
private def box17503_14_gram1504_run24 : Option (Grid 11) := box17503_14_gram1504_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1504_run24_eq : (box17503_14_gram1504_run16.bind (run row17503Orientation.signs 3 0xa28582a0a251)) = box17503_14_gram1504_run24 := by decide +kernel

private theorem box17503_14_gram1504_run : box17503_14_gram1503_left.bind (run row17503Orientation.signs 27 0xa28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25190a1a081a941903151a8a083a3818031) = box17503_14_gram1504_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25190a1a081a941903151a8a083a3818031 box17503_14_gram1504_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251 box17503_14_gram1504_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a25121a0a25121a0a25121a0a25121a0a251 box17503_14_gram1504_run16_eq (box17503_14_gram1504_run24_eq)))

private def box17503_14_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1504_run24 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1504_left : Option (Grid 11) := box17503_14_gram1504_leftRows.map Grid.ofRows
private theorem box17503_14_gram1504_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1504_run24 0 0 1 10 (108203419743134) false = box17503_14_gram1504_left := by decide +kernel

private def box17503_14_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1504_run24 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1504_right : Option (Grid 11) := box17503_14_gram1504_rightRows.map Grid.ofRows
private theorem box17503_14_gram1504_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1504_run24 0 0 1 10 (108203419743134) true = box17503_14_gram1504_right := by decide +kernel

private def box17503_14_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1504_left.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a25172514251a94182a021a051a850a89184908475a184a154a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1505_run0 : Option (Grid 11) := box17503_14_gram1505_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1505_run0_eq : (box17503_14_gram1504_left.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a25172514251a94182a021a051a850a89184908475a184a154a140a1a381a081a25121a0)) = box17503_14_gram1505_run0 := by decide +kernel

private def box17503_14_gram1505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1505_run0.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a25172514251a94182a021a051a850a891849084))).map Grid.toRows)
private def box17503_14_gram1505_run8 : Option (Grid 11) := box17503_14_gram1505_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1505_run8_eq : (box17503_14_gram1505_run0.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a25172514251a94182a021a051a850a891849084)) = box17503_14_gram1505_run8 := by decide +kernel

private def box17503_14_gram1505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1505_run8.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a2517251))).map Grid.toRows)
private def box17503_14_gram1505_run16 : Option (Grid 11) := box17503_14_gram1505_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1505_run16_eq : (box17503_14_gram1505_run8.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a2517251)) = box17503_14_gram1505_run16 := by decide +kernel

private def box17503_14_gram1505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1505_run16.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943))).map Grid.toRows)
private def box17503_14_gram1505_run24 : Option (Grid 11) := box17503_14_gram1505_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1505_run24_eq : (box17503_14_gram1505_run16.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943)) = box17503_14_gram1505_run24 := by decide +kernel

private def box17503_14_gram1505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1505_run24.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a251))).map Grid.toRows)
private def box17503_14_gram1505_run32 : Option (Grid 11) := box17503_14_gram1505_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1505_run32_eq : (box17503_14_gram1505_run24.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a251)) = box17503_14_gram1505_run32 := by decide +kernel

private def box17503_14_gram1505_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1505_run32.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276))).map Grid.toRows)
private def box17503_14_gram1505_run40 : Option (Grid 11) := box17503_14_gram1505_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1505_run40_eq : (box17503_14_gram1505_run32.bind (run row17503Orientation.signs 8 0xa941a921918021303210219772969276)) = box17503_14_gram1505_run40 := by decide +kernel

private theorem box17503_14_gram1505_run : box17503_14_gram1504_left.bind (run row17503Orientation.signs 48 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a25172514251a94182a021a051a850a89184908475a184a154a140a1a381a081a25121a0) = box17503_14_gram1505_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a25172514251a94182a021a051a850a89184908475a184a154a140a1a381a081a25121a0 box17503_14_gram1505_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a25172514251a94182a021a051a850a891849084 box17503_14_gram1505_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a2517251 box17503_14_gram1505_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943 box17503_14_gram1505_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa941a921918021303210219772969276329491729762905297a192a142a1a251 box17503_14_gram1505_run32_eq (box17503_14_gram1505_run40_eq)))))

def box17503_14_gram1505 : Tree 11 := .close 48 0xa941a921918021303210219772969276329491729762905297a192a142a1a2517251502121a072969276a2859384a943954397a175a192a193814381a25172514251a94182a021a051a850a89184908475a184a154a140a1a381a081a25121a0
private theorem box17503_14_gram1505_checked : box17503_14_gram1505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1504_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1505_run (by decide +kernel)

private def box17503_14_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1504_right.bind (run row17503Orientation.signs 8 0x93a8a25121a0a943a25121a093a8a94375a193814381a25121a051a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1506_run0 : Option (Grid 11) := box17503_14_gram1506_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1506_run0_eq : (box17503_14_gram1504_right.bind (run row17503Orientation.signs 8 0x93a8a25121a0a943a25121a093a8a94375a193814381a25121a051a884a1a381a081)) = box17503_14_gram1506_run0 := by decide +kernel

private def box17503_14_gram1506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1506_run0.bind (run row17503Orientation.signs 8 0x93a8a25121a0a943a25121a093a8a94375a1))).map Grid.toRows)
private def box17503_14_gram1506_run8 : Option (Grid 11) := box17503_14_gram1506_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1506_run8_eq : (box17503_14_gram1506_run0.bind (run row17503Orientation.signs 8 0x93a8a25121a0a943a25121a093a8a94375a1)) = box17503_14_gram1506_run8 := by decide +kernel

private def box17503_14_gram1506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1506_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_14_gram1506_run16 : Option (Grid 11) := box17503_14_gram1506_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1506_run16_eq : (box17503_14_gram1506_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_14_gram1506_run16 := by decide +kernel

private theorem box17503_14_gram1506_run : box17503_14_gram1504_right.bind (run row17503Orientation.signs 17 0x93a8a25121a0a943a25121a093a8a94375a193814381a25121a051a884a1a381a081) = box17503_14_gram1506_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a25121a0a943a25121a093a8a94375a193814381a25121a051a884a1a381a081 box17503_14_gram1506_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a25121a0a943a25121a093a8a94375a1 box17503_14_gram1506_run8_eq (box17503_14_gram1506_run16_eq))

private def box17503_14_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1506_run16 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1506_left : Option (Grid 11) := box17503_14_gram1506_leftRows.map Grid.ofRows
private theorem box17503_14_gram1506_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1506_run16 0 0 8 10 (-83546809029229) false = box17503_14_gram1506_left := by decide +kernel

private def box17503_14_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1506_run16 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1506_right : Option (Grid 11) := box17503_14_gram1506_rightRows.map Grid.ofRows
private theorem box17503_14_gram1506_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1506_run16 0 0 8 10 (-83546809029229) true = box17503_14_gram1506_right := by decide +kernel

private def box17503_14_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1506_left.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251a94121a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1507_run0 : Option (Grid 11) := box17503_14_gram1507_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1507_run0_eq : (box17503_14_gram1506_left.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251a94121a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0)) = box17503_14_gram1507_run0 := by decide +kernel

private def box17503_14_gram1507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1507_run0.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251a94121a093a891a851a850a891849084))).map Grid.toRows)
private def box17503_14_gram1507_run8 : Option (Grid 11) := box17503_14_gram1507_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1507_run8_eq : (box17503_14_gram1507_run0.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251a94121a093a891a851a850a891849084)) = box17503_14_gram1507_run8 := by decide +kernel

private def box17503_14_gram1507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1507_run8.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251))).map Grid.toRows)
private def box17503_14_gram1507_run16 : Option (Grid 11) := box17503_14_gram1507_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1507_run16_eq : (box17503_14_gram1507_run8.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251)) = box17503_14_gram1507_run16 := by decide +kernel

private def box17503_14_gram1507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1507_run16.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943))).map Grid.toRows)
private def box17503_14_gram1507_run24 : Option (Grid 11) := box17503_14_gram1507_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1507_run24_eq : (box17503_14_gram1507_run16.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943)) = box17503_14_gram1507_run24 := by decide +kernel

private def box17503_14_gram1507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1507_run24.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271))).map Grid.toRows)
private def box17503_14_gram1507_run32 : Option (Grid 11) := box17503_14_gram1507_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1507_run32_eq : (box17503_14_gram1507_run24.bind (run row17503Orientation.signs 8 0x972070a87296927687a5709390a29762905292a1a271)) = box17503_14_gram1507_run32 := by decide +kernel

private def box17503_14_gram1507_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1507_run32.bind (run row17503Orientation.signs 3 0x972070a87296))).map Grid.toRows)
private def box17503_14_gram1507_run40 : Option (Grid 11) := box17503_14_gram1507_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1507_run40_eq : (box17503_14_gram1507_run32.bind (run row17503Orientation.signs 3 0x972070a87296)) = box17503_14_gram1507_run40 := by decide +kernel

private theorem box17503_14_gram1507_run : box17503_14_gram1506_left.bind (run row17503Orientation.signs 43 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251a94121a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0) = box17503_14_gram1507_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251a94121a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0 box17503_14_gram1507_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251a94121a093a891a851a850a891849084 box17503_14_gram1507_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251 box17503_14_gram1507_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943 box17503_14_gram1507_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x972070a87296927687a5709390a29762905292a1a271 box17503_14_gram1507_run32_eq (box17503_14_gram1507_run40_eq)))))

def box17503_14_gram1507 : Tree 11 := .close 43 0x972070a87296927687a5709390a29762905292a1a271a2517251752121a093a872969276a943954397a175a154a192a14381a2517251a94121a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0
private theorem box17503_14_gram1507_checked : box17503_14_gram1507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1506_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1507_run (by decide +kernel)

private def box17503_14_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1506_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1508_run0 : Option (Grid 11) := box17503_14_gram1508_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1508_run0_eq : (box17503_14_gram1506_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081)) = box17503_14_gram1508_run0 := by decide +kernel

private def box17503_14_gram1508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1508_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a192a14381a2517251a94121a0))).map Grid.toRows)
private def box17503_14_gram1508_run8 : Option (Grid 11) := box17503_14_gram1508_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1508_run8_eq : (box17503_14_gram1508_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a192a14381a2517251a94121a0)) = box17503_14_gram1508_run8 := by decide +kernel

private def box17503_14_gram1508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1508_run8.bind (run row17503Orientation.signs 5 0x312032a921a993a89276))).map Grid.toRows)
private def box17503_14_gram1508_run16 : Option (Grid 11) := box17503_14_gram1508_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1508_run16_eq : (box17503_14_gram1508_run8.bind (run row17503Orientation.signs 5 0x312032a921a993a89276)) = box17503_14_gram1508_run16 := by decide +kernel

private theorem box17503_14_gram1508_run : box17503_14_gram1506_right.bind (run row17503Orientation.signs 21 0x312032a921a993a89276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081) = box17503_14_gram1508_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a921a993a89276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081 box17503_14_gram1508_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a993a89276a94397a192a14381a2517251a94121a0 box17503_14_gram1508_run8_eq (box17503_14_gram1508_run16_eq))

def box17503_14_gram1508 : Tree 11 := .close 21 0x312032a921a993a89276a94397a192a14381a2517251a94121a093a891a851a89184a94384a1a381a081
private theorem box17503_14_gram1508_checked : box17503_14_gram1508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1506_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1508_run (by decide +kernel)

def box17503_14_gram1506 : Tree 11 := .split 17 0x93a8a25121a0a943a25121a093a8a94375a193814381a25121a051a884a1a381a081 8 10 (-83546809029229) box17503_14_gram1507 box17503_14_gram1508
private theorem box17503_14_gram1506_checked : box17503_14_gram1506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1504_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1506_run box17503_14_gram1506_left_eq box17503_14_gram1506_right_eq box17503_14_gram1507_checked box17503_14_gram1508_checked

def box17503_14_gram1504 : Tree 11 := .split 27 0xa28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25190a1a081a941903151a8a083a3818031 1 10 (108203419743134) box17503_14_gram1505 box17503_14_gram1506
private theorem box17503_14_gram1504_checked : box17503_14_gram1504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1503_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1504_run box17503_14_gram1504_left_eq box17503_14_gram1504_right_eq box17503_14_gram1505_checked box17503_14_gram1506_checked

private def box17503_14_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1503_right.bind (run row17503Orientation.signs 8 0x7451a0414031954354a1438153a851a884a18031))).map Grid.toRows)
private def box17503_14_gram1509_run0 : Option (Grid 11) := box17503_14_gram1509_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1509_run0_eq : (box17503_14_gram1503_right.bind (run row17503Orientation.signs 8 0x7451a0414031954354a1438153a851a884a18031)) = box17503_14_gram1509_run0 := by decide +kernel

private def box17503_14_gram1509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1509_run0.bind (run row17503Orientation.signs 2 0x7451a041))).map Grid.toRows)
private def box17503_14_gram1509_run8 : Option (Grid 11) := box17503_14_gram1509_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1509_run8_eq : (box17503_14_gram1509_run0.bind (run row17503Orientation.signs 2 0x7451a041)) = box17503_14_gram1509_run8 := by decide +kernel

private theorem box17503_14_gram1509_run : box17503_14_gram1503_right.bind (run row17503Orientation.signs 10 0x7451a0414031954354a1438153a851a884a18031) = box17503_14_gram1509_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x7451a0414031954354a1438153a851a884a18031 box17503_14_gram1509_run0_eq (box17503_14_gram1509_run8_eq)

private def box17503_14_gram1509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1509_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1509_left : Option (Grid 11) := box17503_14_gram1509_leftRows.map Grid.ofRows
private theorem box17503_14_gram1509_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1509_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1509_left := by decide +kernel

private def box17503_14_gram1509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1509_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1509_right : Option (Grid 11) := box17503_14_gram1509_rightRows.map Grid.ofRows
private theorem box17503_14_gram1509_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1509_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1509_right := by decide +kernel

private def box17503_14_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1509_left.bind (run row17503Orientation.signs 5 0xa251215051a850a8a081))).map Grid.toRows)
private def box17503_14_gram1510_run0 : Option (Grid 11) := box17503_14_gram1510_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1510_run0_eq : (box17503_14_gram1509_left.bind (run row17503Orientation.signs 5 0xa251215051a850a8a081)) = box17503_14_gram1510_run0 := by decide +kernel

private theorem box17503_14_gram1510_run : box17503_14_gram1509_left.bind (run row17503Orientation.signs 5 0xa251215051a850a8a081) = box17503_14_gram1510_run0 :=
  box17503_14_gram1510_run0_eq

private def box17503_14_gram1510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1510_run0 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1510_left : Option (Grid 11) := box17503_14_gram1510_leftRows.map Grid.ofRows
private theorem box17503_14_gram1510_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1510_run0 0 0 8 10 (-83546809029229) false = box17503_14_gram1510_left := by decide +kernel

private def box17503_14_gram1510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1510_run0 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1510_right : Option (Grid 11) := box17503_14_gram1510_rightRows.map Grid.ofRows
private theorem box17503_14_gram1510_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1510_run0 0 0 8 10 (-83546809029229) true = box17503_14_gram1510_right := by decide +kernel

private def box17503_14_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1510_left.bind (run row17503Orientation.signs 8 0xa251725121a0a25121a093a875a1a251a94121a091a851a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1511_run0 : Option (Grid 11) := box17503_14_gram1511_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1511_run0_eq : (box17503_14_gram1510_left.bind (run row17503Orientation.signs 8 0xa251725121a0a25121a093a875a1a251a94121a091a851a884a1a381a081)) = box17503_14_gram1511_run0 := by decide +kernel

private def box17503_14_gram1511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1511_run0.bind (run row17503Orientation.signs 7 0xa251725121a0a25121a093a875a1))).map Grid.toRows)
private def box17503_14_gram1511_run8 : Option (Grid 11) := box17503_14_gram1511_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1511_run8_eq : (box17503_14_gram1511_run0.bind (run row17503Orientation.signs 7 0xa251725121a0a25121a093a875a1)) = box17503_14_gram1511_run8 := by decide +kernel

private theorem box17503_14_gram1511_run : box17503_14_gram1510_left.bind (run row17503Orientation.signs 15 0xa251725121a0a25121a093a875a1a251a94121a091a851a884a1a381a081) = box17503_14_gram1511_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa251725121a0a25121a093a875a1a251a94121a091a851a884a1a381a081 box17503_14_gram1511_run0_eq (box17503_14_gram1511_run8_eq)

private def box17503_14_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1511_run8 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1511_left : Option (Grid 11) := box17503_14_gram1511_leftRows.map Grid.ofRows
private theorem box17503_14_gram1511_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1511_run8 0 0 1 8 (194676495040075) false = box17503_14_gram1511_left := by decide +kernel

private def box17503_14_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1511_run8 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1511_right : Option (Grid 11) := box17503_14_gram1511_rightRows.map Grid.ofRows
private theorem box17503_14_gram1511_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1511_run8 0 0 1 8 (194676495040075) true = box17503_14_gram1511_right := by decide +kernel

private def box17503_14_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1511_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a1a3814381))).map Grid.toRows)
private def box17503_14_gram1512_run0 : Option (Grid 11) := box17503_14_gram1512_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1512_run0_eq : (box17503_14_gram1511_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a1a3814381)) = box17503_14_gram1512_run0 := by decide +kernel

private def box17503_14_gram1512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1512_run0.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_14_gram1512_run8 : Option (Grid 11) := box17503_14_gram1512_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1512_run8_eq : (box17503_14_gram1512_run0.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_14_gram1512_run8 := by decide +kernel

private theorem box17503_14_gram1512_run : box17503_14_gram1511_left.bind (run row17503Orientation.signs 11 0x312032a921a993a89276918497a3a94384a1a3814381) = box17503_14_gram1512_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x312032a921a993a89276918497a3a94384a1a3814381 box17503_14_gram1512_run0_eq (box17503_14_gram1512_run8_eq)

def box17503_14_gram1512 : Tree 11 := .close 11 0x312032a921a993a89276918497a3a94384a1a3814381
private theorem box17503_14_gram1512_checked : box17503_14_gram1512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1511_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1512_run (by decide +kernel)

private def box17503_14_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1511_right.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a891a851a887a3a943a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram1513_run0 : Option (Grid 11) := box17503_14_gram1513_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1513_run0_eq : (box17503_14_gram1511_right.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a891a851a887a3a943a3814381a0818031)) = box17503_14_gram1513_run0 := by decide +kernel

private def box17503_14_gram1513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1513_run0.bind (run row17503Orientation.signs 6 0x927692a1a251725121a097a8))).map Grid.toRows)
private def box17503_14_gram1513_run8 : Option (Grid 11) := box17503_14_gram1513_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1513_run8_eq : (box17503_14_gram1513_run0.bind (run row17503Orientation.signs 6 0x927692a1a251725121a097a8)) = box17503_14_gram1513_run8 := by decide +kernel

private theorem box17503_14_gram1513_run : box17503_14_gram1511_right.bind (run row17503Orientation.signs 14 0x927692a1a251725121a097a891a851a887a3a943a3814381a0818031) = box17503_14_gram1513_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927692a1a251725121a097a891a851a887a3a943a3814381a0818031 box17503_14_gram1513_run0_eq (box17503_14_gram1513_run8_eq)

def box17503_14_gram1513 : Tree 11 := .close 14 0x927692a1a251725121a097a891a851a887a3a943a3814381a0818031
private theorem box17503_14_gram1513_checked : box17503_14_gram1513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1511_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1513_run (by decide +kernel)

def box17503_14_gram1511 : Tree 11 := .split 15 0xa251725121a0a25121a093a875a1a251a94121a091a851a884a1a381a081 1 8 (194676495040075) box17503_14_gram1512 box17503_14_gram1513
private theorem box17503_14_gram1511_checked : box17503_14_gram1511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1510_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1511_run box17503_14_gram1511_left_eq box17503_14_gram1511_right_eq box17503_14_gram1512_checked box17503_14_gram1513_checked

private def box17503_14_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1510_right.bind (run row17503Orientation.signs 8 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a887a175a154a14381a251a94121a091a851a8918487a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1514_run0 : Option (Grid 11) := box17503_14_gram1514_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1514_run0_eq : (box17503_14_gram1510_right.bind (run row17503Orientation.signs 8 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a887a175a154a14381a251a94121a091a851a8918487a384a1a381a081a25121a0)) = box17503_14_gram1514_run0 := by decide +kernel

private def box17503_14_gram1514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1514_run0.bind (run row17503Orientation.signs 8 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a887a175a154a14381a251a94121a091a8))).map Grid.toRows)
private def box17503_14_gram1514_run8 : Option (Grid 11) := box17503_14_gram1514_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1514_run8_eq : (box17503_14_gram1514_run0.bind (run row17503Orientation.signs 8 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a887a175a154a14381a251a94121a091a8)) = box17503_14_gram1514_run8 := by decide +kernel

private def box17503_14_gram1514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1514_run8.bind (run row17503Orientation.signs 8 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a8))).map Grid.toRows)
private def box17503_14_gram1514_run16 : Option (Grid 11) := box17503_14_gram1514_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1514_run16_eq : (box17503_14_gram1514_run8.bind (run row17503Orientation.signs 8 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a8)) = box17503_14_gram1514_run16 := by decide +kernel

private def box17503_14_gram1514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1514_run16.bind (run row17503Orientation.signs 8 0x321032942154429332104298927682a5))).map Grid.toRows)
private def box17503_14_gram1514_run24 : Option (Grid 11) := box17503_14_gram1514_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1514_run24_eq : (box17503_14_gram1514_run16.bind (run row17503Orientation.signs 8 0x321032942154429332104298927682a5)) = box17503_14_gram1514_run24 := by decide +kernel

private theorem box17503_14_gram1514_run : box17503_14_gram1510_right.bind (run row17503Orientation.signs 32 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a887a175a154a14381a251a94121a091a851a8918487a384a1a381a081a25121a0) = box17503_14_gram1514_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a887a175a154a14381a251a94121a091a851a8918487a384a1a381a081a25121a0 box17503_14_gram1514_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a887a175a154a14381a251a94121a091a8 box17503_14_gram1514_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a8 box17503_14_gram1514_run16_eq (box17503_14_gram1514_run24_eq)))

def box17503_14_gram1514 : Tree 11 := .close 32 0x321032942154429332104298927682a592a142a1a2517251425121a097a893a887a175a154a14381a251a94121a091a851a8918487a384a1a381a081a25121a0
private theorem box17503_14_gram1514_checked : box17503_14_gram1514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1510_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1514_run (by decide +kernel)

def box17503_14_gram1510 : Tree 11 := .split 5 0xa251215051a850a8a081 8 10 (-83546809029229) box17503_14_gram1511 box17503_14_gram1514
private theorem box17503_14_gram1510_checked : box17503_14_gram1510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1509_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1510_run box17503_14_gram1510_left_eq box17503_14_gram1510_right_eq box17503_14_gram1511_checked box17503_14_gram1514_checked

private def box17503_14_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1509_right.bind (run row17503Orientation.signs 8 0xa25121a0a251215051a850a891a474a1a081))).map Grid.toRows)
private def box17503_14_gram1515_run0 : Option (Grid 11) := box17503_14_gram1515_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1515_run0_eq : (box17503_14_gram1509_right.bind (run row17503Orientation.signs 8 0xa25121a0a251215051a850a891a474a1a081)) = box17503_14_gram1515_run0 := by decide +kernel

private def box17503_14_gram1515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1515_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_14_gram1515_run8 : Option (Grid 11) := box17503_14_gram1515_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1515_run8_eq : (box17503_14_gram1515_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_14_gram1515_run8 := by decide +kernel

private theorem box17503_14_gram1515_run : box17503_14_gram1509_right.bind (run row17503Orientation.signs 9 0xa25121a0a251215051a850a891a474a1a081) = box17503_14_gram1515_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25121a0a251215051a850a891a474a1a081 box17503_14_gram1515_run0_eq (box17503_14_gram1515_run8_eq)

private def box17503_14_gram1515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1515_run8 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1515_left : Option (Grid 11) := box17503_14_gram1515_leftRows.map Grid.ofRows
private theorem box17503_14_gram1515_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1515_run8 0 0 8 10 (-83546809029229) false = box17503_14_gram1515_left := by decide +kernel

private def box17503_14_gram1515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1515_run8 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1515_right : Option (Grid 11) := box17503_14_gram1515_rightRows.map Grid.ofRows
private theorem box17503_14_gram1515_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1515_run8 0 0 8 10 (-83546809029229) true = box17503_14_gram1515_right := by decide +kernel

private def box17503_14_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1515_left.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a25121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1516_run0 : Option (Grid 11) := box17503_14_gram1516_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run0_eq : (box17503_14_gram1515_left.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a25121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0)) = box17503_14_gram1516_run0 := by decide +kernel

private def box17503_14_gram1516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_run0.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a25121a064a993a875a154a1a251a94121a0))).map Grid.toRows)
private def box17503_14_gram1516_run8 : Option (Grid 11) := box17503_14_gram1516_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run8_eq : (box17503_14_gram1516_run0.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a25121a064a993a875a154a1a251a94121a0)) = box17503_14_gram1516_run8 := by decide +kernel

private def box17503_14_gram1516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_run8.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a251))).map Grid.toRows)
private def box17503_14_gram1516_run16 : Option (Grid 11) := box17503_14_gram1516_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run16_eq : (box17503_14_gram1516_run8.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a251)) = box17503_14_gram1516_run16 := by decide +kernel

private def box17503_14_gram1516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_run16.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210))).map Grid.toRows)
private def box17503_14_gram1516_run24 : Option (Grid 11) := box17503_14_gram1516_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run24_eq : (box17503_14_gram1516_run16.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210)) = box17503_14_gram1516_run24 := by decide +kernel

private def box17503_14_gram1516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_run24.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a2513251213032103251))).map Grid.toRows)
private def box17503_14_gram1516_run32 : Option (Grid 11) := box17503_14_gram1516_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run32_eq : (box17503_14_gram1516_run24.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a2513251213032103251)) = box17503_14_gram1516_run32 := by decide +kernel

private def box17503_14_gram1516_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_run32.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a251725142513251))).map Grid.toRows)
private def box17503_14_gram1516_run40 : Option (Grid 11) := box17503_14_gram1516_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run40_eq : (box17503_14_gram1516_run32.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a251725142513251)) = box17503_14_gram1516_run40 := by decide +kernel

private def box17503_14_gram1516_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_run40.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a25132518231213032104276725132512130))).map Grid.toRows)
private def box17503_14_gram1516_run48 : Option (Grid 11) := box17503_14_gram1516_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run48_eq : (box17503_14_gram1516_run40.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a25132518231213032104276725132512130)) = box17503_14_gram1516_run48 := by decide +kernel

private def box17503_14_gram1516_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_run48.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a251))).map Grid.toRows)
private def box17503_14_gram1516_run56 : Option (Grid 11) := box17503_14_gram1516_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run56_eq : (box17503_14_gram1516_run48.bind (run row17503Orientation.signs 8 0x82a9a28532544293924386926592605292a142a1a251)) = box17503_14_gram1516_run56 := by decide +kernel

private def box17503_14_gram1516_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_run56.bind (run row17503Orientation.signs 3 0x82a9a2853254))).map Grid.toRows)
private def box17503_14_gram1516_run64 : Option (Grid 11) := box17503_14_gram1516_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1516_run64_eq : (box17503_14_gram1516_run56.bind (run row17503Orientation.signs 3 0x82a9a2853254)) = box17503_14_gram1516_run64 := by decide +kernel

private theorem box17503_14_gram1516_run : box17503_14_gram1515_left.bind (run row17503Orientation.signs 67 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a25121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0) = box17503_14_gram1516_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a25121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0 box17503_14_gram1516_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a25121a064a993a875a154a1a251a94121a0 box17503_14_gram1516_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a251 box17503_14_gram1516_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210 box17503_14_gram1516_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a2513251213032103251 box17503_14_gram1516_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a251725142513251 box17503_14_gram1516_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x82a9a28532544293924386926592605292a142a1a25132518231213032104276725132512130 box17503_14_gram1516_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x82a9a28532544293924386926592605292a142a1a251 box17503_14_gram1516_run56_eq (box17503_14_gram1516_run64_eq))))))))

private def box17503_14_gram1516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1516_run64 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1516_left : Option (Grid 11) := box17503_14_gram1516_leftRows.map Grid.ofRows
private theorem box17503_14_gram1516_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1516_run64 0 0 1 8 (194676495040075) false = box17503_14_gram1516_left := by decide +kernel

private def box17503_14_gram1516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1516_run64 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1516_right : Option (Grid 11) := box17503_14_gram1516_rightRows.map Grid.ofRows
private theorem box17503_14_gram1516_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1516_run64 0 0 1 8 (194676495040075) true = box17503_14_gram1516_right := by decide +kernel

private def box17503_14_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_left.bind (run row17503Orientation.signs 8 0x429882a772969276a285829497a387a39243976284a192a142a1a3817251823121303210))).map Grid.toRows)
private def box17503_14_gram1517_run0 : Option (Grid 11) := box17503_14_gram1517_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1517_run0_eq : (box17503_14_gram1516_left.bind (run row17503Orientation.signs 8 0x429882a772969276a285829497a387a39243976284a192a142a1a3817251823121303210)) = box17503_14_gram1517_run0 := by decide +kernel

private def box17503_14_gram1517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1517_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a285829497a387a392439762))).map Grid.toRows)
private def box17503_14_gram1517_run8 : Option (Grid 11) := box17503_14_gram1517_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1517_run8_eq : (box17503_14_gram1517_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a285829497a387a392439762)) = box17503_14_gram1517_run8 := by decide +kernel

private def box17503_14_gram1517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1517_run8.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_14_gram1517_run16 : Option (Grid 11) := box17503_14_gram1517_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1517_run16_eq : (box17503_14_gram1517_run8.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_14_gram1517_run16 := by decide +kernel

private theorem box17503_14_gram1517_run : box17503_14_gram1516_left.bind (run row17503Orientation.signs 18 0x429882a772969276a285829497a387a39243976284a192a142a1a3817251823121303210) = box17503_14_gram1517_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x429882a772969276a285829497a387a39243976284a192a142a1a3817251823121303210 box17503_14_gram1517_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a772969276a285829497a387a392439762 box17503_14_gram1517_run8_eq (box17503_14_gram1517_run16_eq))

def box17503_14_gram1517 : Tree 11 := .close 18 0x429882a772969276a285829497a387a39243976284a192a142a1a3817251823121303210
private theorem box17503_14_gram1517_checked : box17503_14_gram1517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1516_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1517_run (by decide +kernel)

private def box17503_14_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1516_right.bind (run row17503Orientation.signs 8 0x321032a82176a285829461946482645284a142a182316521213061203210))).map Grid.toRows)
private def box17503_14_gram1518_run0 : Option (Grid 11) := box17503_14_gram1518_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1518_run0_eq : (box17503_14_gram1516_right.bind (run row17503Orientation.signs 8 0x321032a82176a285829461946482645284a142a182316521213061203210)) = box17503_14_gram1518_run0 := by decide +kernel

private def box17503_14_gram1518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1518_run0.bind (run row17503Orientation.signs 7 0x321032a82176a285829461946482))).map Grid.toRows)
private def box17503_14_gram1518_run8 : Option (Grid 11) := box17503_14_gram1518_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1518_run8_eq : (box17503_14_gram1518_run0.bind (run row17503Orientation.signs 7 0x321032a82176a285829461946482)) = box17503_14_gram1518_run8 := by decide +kernel

private theorem box17503_14_gram1518_run : box17503_14_gram1516_right.bind (run row17503Orientation.signs 15 0x321032a82176a285829461946482645284a142a182316521213061203210) = box17503_14_gram1518_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321032a82176a285829461946482645284a142a182316521213061203210 box17503_14_gram1518_run0_eq (box17503_14_gram1518_run8_eq)

def box17503_14_gram1518 : Tree 11 := .close 15 0x321032a82176a285829461946482645284a142a182316521213061203210
private theorem box17503_14_gram1518_checked : box17503_14_gram1518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1516_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1518_run (by decide +kernel)

def box17503_14_gram1516 : Tree 11 := .split 67 0x82a9a28532544293924386926592605292a142a1a2513251823121303210427672513251213032107296976292a1a2517251425132512130321082a5a251325121303210325121303210325121303210325121303210325121303210325121a061944351a25121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0 1 8 (194676495040075) box17503_14_gram1517 box17503_14_gram1518
private theorem box17503_14_gram1516_checked : box17503_14_gram1516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1515_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1516_run box17503_14_gram1516_left_eq box17503_14_gram1516_right_eq box17503_14_gram1517_checked box17503_14_gram1518_checked

private def box17503_14_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1515_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a887a575a1a251a94121a091a851a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1519_run0 : Option (Grid 11) := box17503_14_gram1519_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1519_run0_eq : (box17503_14_gram1515_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a887a575a1a251a94121a091a851a884a1a381a081)) = box17503_14_gram1519_run0 := by decide +kernel

private def box17503_14_gram1519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1519_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a093a887a575a1))).map Grid.toRows)
private def box17503_14_gram1519_run8 : Option (Grid 11) := box17503_14_gram1519_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1519_run8_eq : (box17503_14_gram1519_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a093a887a575a1)) = box17503_14_gram1519_run8 := by decide +kernel

private theorem box17503_14_gram1519_run : box17503_14_gram1515_right.bind (run row17503Orientation.signs 15 0xa25121a0a25121a093a887a575a1a251a94121a091a851a884a1a381a081) = box17503_14_gram1519_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a093a887a575a1a251a94121a091a851a884a1a381a081 box17503_14_gram1519_run0_eq (box17503_14_gram1519_run8_eq)

private def box17503_14_gram1519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1519_run8 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1519_left : Option (Grid 11) := box17503_14_gram1519_leftRows.map Grid.ofRows
private theorem box17503_14_gram1519_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1519_run8 0 0 1 8 (194676495040075) false = box17503_14_gram1519_left := by decide +kernel

private def box17503_14_gram1519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1519_run8 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1519_right : Option (Grid 11) := box17503_14_gram1519_rightRows.map Grid.ofRows
private theorem box17503_14_gram1519_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1519_run8 0 0 1 8 (194676495040075) true = box17503_14_gram1519_right := by decide +kernel

private def box17503_14_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1519_left.bind (run row17503Orientation.signs 8 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276918497a387a37083a943905287a184a192a1a3814381a081a2517251803121a0))).map Grid.toRows)
private def box17503_14_gram1520_run0 : Option (Grid 11) := box17503_14_gram1520_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1520_run0_eq : (box17503_14_gram1519_left.bind (run row17503Orientation.signs 8 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276918497a387a37083a943905287a184a192a1a3814381a081a2517251803121a0)) = box17503_14_gram1520_run0 := by decide +kernel

private def box17503_14_gram1520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1520_run0.bind (run row17503Orientation.signs 8 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276918497a387a37083a943905287a184a1))).map Grid.toRows)
private def box17503_14_gram1520_run8 : Option (Grid 11) := box17503_14_gram1520_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1520_run8_eq : (box17503_14_gram1520_run0.bind (run row17503Orientation.signs 8 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276918497a387a37083a943905287a184a1)) = box17503_14_gram1520_run8 := by decide +kernel

private def box17503_14_gram1520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1520_run8.bind (run row17503Orientation.signs 8 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276))).map Grid.toRows)
private def box17503_14_gram1520_run16 : Option (Grid 11) := box17503_14_gram1520_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1520_run16_eq : (box17503_14_gram1520_run8.bind (run row17503Orientation.signs 8 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276)) = box17503_14_gram1520_run16 := by decide +kernel

private def box17503_14_gram1520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1520_run16.bind (run row17503Orientation.signs 7 0x7092976292a190a1a25172512130))).map Grid.toRows)
private def box17503_14_gram1520_run24 : Option (Grid 11) := box17503_14_gram1520_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1520_run24_eq : (box17503_14_gram1520_run16.bind (run row17503Orientation.signs 7 0x7092976292a190a1a25172512130)) = box17503_14_gram1520_run24 := by decide +kernel

private theorem box17503_14_gram1520_run : box17503_14_gram1519_left.bind (run row17503Orientation.signs 31 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276918497a387a37083a943905287a184a192a1a3814381a081a2517251803121a0) = box17503_14_gram1520_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276918497a387a37083a943905287a184a192a1a3814381a081a2517251803121a0 box17503_14_gram1520_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276918497a387a37083a943905287a184a1 box17503_14_gram1520_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276 box17503_14_gram1520_run16_eq (box17503_14_gram1520_run24_eq)))

def box17503_14_gram1520 : Tree 11 := .close 31 0x7092976292a190a1a25172512130321032a997a875a893a851a872969276918497a387a37083a943905287a184a192a1a3814381a081a2517251803121a0
private theorem box17503_14_gram1520_checked : box17503_14_gram1520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1519_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1520_run (by decide +kernel)

private def box17503_14_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1519_right.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a1a2517251425121a0321097a893a853a891a851a887a3a943a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram1521_run0 : Option (Grid 11) := box17503_14_gram1521_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1521_run0_eq : (box17503_14_gram1519_right.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a1a2517251425121a0321097a893a853a891a851a887a3a943a3814381a0818031)) = box17503_14_gram1521_run0 := by decide +kernel

private def box17503_14_gram1521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1521_run0.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a1a2517251425121a0321097a893a853a8))).map Grid.toRows)
private def box17503_14_gram1521_run8 : Option (Grid 11) := box17503_14_gram1521_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1521_run8_eq : (box17503_14_gram1521_run0.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a1a2517251425121a0321097a893a853a8)) = box17503_14_gram1521_run8 := by decide +kernel

private def box17503_14_gram1521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1521_run8.bind (run row17503Orientation.signs 7 0x32a7729692763254429354a192a1))).map Grid.toRows)
private def box17503_14_gram1521_run16 : Option (Grid 11) := box17503_14_gram1521_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1521_run16_eq : (box17503_14_gram1521_run8.bind (run row17503Orientation.signs 7 0x32a7729692763254429354a192a1)) = box17503_14_gram1521_run16 := by decide +kernel

private theorem box17503_14_gram1521_run : box17503_14_gram1519_right.bind (run row17503Orientation.signs 23 0x32a7729692763254429354a192a1a2517251425121a0321097a893a853a891a851a887a3a943a3814381a0818031) = box17503_14_gram1521_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x32a7729692763254429354a192a1a2517251425121a0321097a893a853a891a851a887a3a943a3814381a0818031 box17503_14_gram1521_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x32a7729692763254429354a192a1a2517251425121a0321097a893a853a8 box17503_14_gram1521_run8_eq (box17503_14_gram1521_run16_eq))

def box17503_14_gram1521 : Tree 11 := .close 23 0x32a7729692763254429354a192a1a2517251425121a0321097a893a853a891a851a887a3a943a3814381a0818031
private theorem box17503_14_gram1521_checked : box17503_14_gram1521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1519_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1521_run (by decide +kernel)

def box17503_14_gram1519 : Tree 11 := .split 15 0xa25121a0a25121a093a887a575a1a251a94121a091a851a884a1a381a081 1 8 (194676495040075) box17503_14_gram1520 box17503_14_gram1521
private theorem box17503_14_gram1519_checked : box17503_14_gram1519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1515_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1519_run box17503_14_gram1519_left_eq box17503_14_gram1519_right_eq box17503_14_gram1520_checked box17503_14_gram1521_checked

def box17503_14_gram1515 : Tree 11 := .split 9 0xa25121a0a251215051a850a891a474a1a081 8 10 (-83546809029229) box17503_14_gram1516 box17503_14_gram1519
private theorem box17503_14_gram1515_checked : box17503_14_gram1515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1509_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1515_run box17503_14_gram1515_left_eq box17503_14_gram1515_right_eq box17503_14_gram1516_checked box17503_14_gram1519_checked

def box17503_14_gram1509 : Tree 11 := .split 10 0x7451a0414031954354a1438153a851a884a18031 1 10 (108203419743134) box17503_14_gram1510 box17503_14_gram1515
private theorem box17503_14_gram1509_checked : box17503_14_gram1509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1503_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1509_run box17503_14_gram1509_left_eq box17503_14_gram1509_right_eq box17503_14_gram1510_checked box17503_14_gram1515_checked

def box17503_14_gram1503 : Tree 11 := .split 1 0x91a8 1 8 (188687280159868) box17503_14_gram1504 box17503_14_gram1509
theorem box17503_14_gram1503_checked : box17503_14_gram1503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1483_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1503_run box17503_14_gram1503_left_eq box17503_14_gram1503_right_eq box17503_14_gram1504_checked box17503_14_gram1509_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
