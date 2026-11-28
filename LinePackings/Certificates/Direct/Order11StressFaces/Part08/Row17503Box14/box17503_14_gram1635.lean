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
private def box17503_14_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1611_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_14_gram1635_run0 : Option (Grid 11) := box17503_14_gram1635_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1635_run0_eq : (box17503_14_gram1611_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_14_gram1635_run0 := by decide +kernel

private theorem box17503_14_gram1635_run : box17503_14_gram1611_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_14_gram1635_run0 :=
  box17503_14_gram1635_run0_eq

private def box17503_14_gram1635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1635_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1635_left : Option (Grid 11) := box17503_14_gram1635_leftRows.map Grid.ofRows
private theorem box17503_14_gram1635_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1635_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1635_left := by decide +kernel

private def box17503_14_gram1635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1635_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1635_right : Option (Grid 11) := box17503_14_gram1635_rightRows.map Grid.ofRows
private theorem box17503_14_gram1635_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1635_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1635_right := by decide +kernel

private def box17503_14_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1635_left.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_14_gram1636_run0 : Option (Grid 11) := box17503_14_gram1636_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1636_run0_eq : (box17503_14_gram1635_left.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_14_gram1636_run0 := by decide +kernel

private theorem box17503_14_gram1636_run : box17503_14_gram1635_left.bind (run row17503Orientation.signs 2 0x93818031) = box17503_14_gram1636_run0 :=
  box17503_14_gram1636_run0_eq

private def box17503_14_gram1636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1636_run0 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1636_left : Option (Grid 11) := box17503_14_gram1636_leftRows.map Grid.ofRows
private theorem box17503_14_gram1636_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1636_run0 0 0 1 10 (120531725100087) false = box17503_14_gram1636_left := by decide +kernel

private def box17503_14_gram1636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1636_run0 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1636_right : Option (Grid 11) := box17503_14_gram1636_rightRows.map Grid.ofRows
private theorem box17503_14_gram1636_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1636_run0 0 0 1 10 (120531725100087) true = box17503_14_gram1636_right := by decide +kernel

private def box17503_14_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1636_left.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a94375a154a193814381a251a941215053a851a850a89184908484a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1637_run0 : Option (Grid 11) := box17503_14_gram1637_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1637_run0_eq : (box17503_14_gram1636_left.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a94375a154a193814381a251a941215053a851a850a89184908484a140a1a381a081)) = box17503_14_gram1637_run0 := by decide +kernel

private def box17503_14_gram1637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1637_run0.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a94375a154a193814381a251a941215053a8))).map Grid.toRows)
private def box17503_14_gram1637_run8 : Option (Grid 11) := box17503_14_gram1637_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1637_run8_eq : (box17503_14_gram1637_run0.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a94375a154a193814381a251a941215053a8)) = box17503_14_gram1637_run8 := by decide +kernel

private def box17503_14_gram1637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1637_run8.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a943))).map Grid.toRows)
private def box17503_14_gram1637_run16 : Option (Grid 11) := box17503_14_gram1637_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1637_run16_eq : (box17503_14_gram1637_run8.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a943)) = box17503_14_gram1637_run16 := by decide +kernel

private def box17503_14_gram1637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1637_run16.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943))).map Grid.toRows)
private def box17503_14_gram1637_run24 : Option (Grid 11) := box17503_14_gram1637_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1637_run24_eq : (box17503_14_gram1637_run16.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943)) = box17503_14_gram1637_run24 := by decide +kernel

private def box17503_14_gram1637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1637_run24.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285))).map Grid.toRows)
private def box17503_14_gram1637_run32 : Option (Grid 11) := box17503_14_gram1637_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1637_run32_eq : (box17503_14_gram1637_run24.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285)) = box17503_14_gram1637_run32 := by decide +kernel

private def box17503_14_gram1637_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1637_run32.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a28592859543))).map Grid.toRows)
private def box17503_14_gram1637_run40 : Option (Grid 11) := box17503_14_gram1637_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1637_run40_eq : (box17503_14_gram1637_run32.bind (run row17503Orientation.signs 8 0x809490a2905240a1a271a04121a08490a940409872969276a28592859543)) = box17503_14_gram1637_run40 := by decide +kernel

private def box17503_14_gram1637_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1637_run40.bind (run row17503Orientation.signs 7 0x809490a2905240a1a271a04121a0))).map Grid.toRows)
private def box17503_14_gram1637_run48 : Option (Grid 11) := box17503_14_gram1637_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1637_run48_eq : (box17503_14_gram1637_run40.bind (run row17503Orientation.signs 7 0x809490a2905240a1a271a04121a0)) = box17503_14_gram1637_run48 := by decide +kernel

private theorem box17503_14_gram1637_run : box17503_14_gram1636_left.bind (run row17503Orientation.signs 55 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a94375a154a193814381a251a941215053a851a850a89184908484a140a1a381a081) = box17503_14_gram1637_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a94375a154a193814381a251a941215053a851a850a89184908484a140a1a381a081 box17503_14_gram1637_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a94375a154a193814381a251a941215053a8 box17503_14_gram1637_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a943 box17503_14_gram1637_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943 box17503_14_gram1637_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285 box17503_14_gram1637_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905240a1a271a04121a08490a940409872969276a28592859543 box17503_14_gram1637_run40_eq (box17503_14_gram1637_run48_eq))))))

def box17503_14_gram1637 : Tree 11 := .close 55 0x809490a2905240a1a271a04121a08490a940409872969276a2859285954397629052725182a021a093a89276a285928597a1725182a021a0a2859183a943954382a093a8a285a94382a093a8a94375a154a193814381a251a941215053a851a850a89184908484a140a1a381a081
private theorem box17503_14_gram1637_checked : box17503_14_gram1637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1636_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1637_run (by decide +kernel)

private def box17503_14_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1636_right.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251215093a853a851a850a884a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1638_run0 : Option (Grid 11) := box17503_14_gram1638_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run0_eq : (box17503_14_gram1636_right.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251215093a853a851a850a884a140a1a381a081a941)) = box17503_14_gram1638_run0 := by decide +kernel

private def box17503_14_gram1638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_run0.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251215093a8))).map Grid.toRows)
private def box17503_14_gram1638_run8 : Option (Grid 11) := box17503_14_gram1638_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run8_eq : (box17503_14_gram1638_run0.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251215093a8)) = box17503_14_gram1638_run8 := by decide +kernel

private def box17503_14_gram1638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_run8.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_14_gram1638_run16 : Option (Grid 11) := box17503_14_gram1638_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run16_eq : (box17503_14_gram1638_run8.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a285)) = box17503_14_gram1638_run16 := by decide +kernel

private def box17503_14_gram1638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_run16.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1638_run24 : Option (Grid 11) := box17503_14_gram1638_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run24_eq : (box17503_14_gram1638_run16.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285)) = box17503_14_gram1638_run24 := by decide +kernel

private def box17503_14_gram1638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_run24.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a0))).map Grid.toRows)
private def box17503_14_gram1638_run32 : Option (Grid 11) := box17503_14_gram1638_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run32_eq : (box17503_14_gram1638_run24.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a0)) = box17503_14_gram1638_run32 := by decide +kernel

private def box17503_14_gram1638_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_run32.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a0))).map Grid.toRows)
private def box17503_14_gram1638_run40 : Option (Grid 11) := box17503_14_gram1638_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run40_eq : (box17503_14_gram1638_run32.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a0)) = box17503_14_gram1638_run40 := by decide +kernel

private def box17503_14_gram1638_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_run40.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a0))).map Grid.toRows)
private def box17503_14_gram1638_run48 : Option (Grid 11) := box17503_14_gram1638_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run48_eq : (box17503_14_gram1638_run40.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a0)) = box17503_14_gram1638_run48 := by decide +kernel

private def box17503_14_gram1638_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_run48.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0))).map Grid.toRows)
private def box17503_14_gram1638_run56 : Option (Grid 11) := box17503_14_gram1638_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run56_eq : (box17503_14_gram1638_run48.bind (run row17503Orientation.signs 8 0x93a850a84098a28591849084a94390524381a04182a0)) = box17503_14_gram1638_run56 := by decide +kernel

private def box17503_14_gram1638_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_run56.bind (run row17503Orientation.signs 3 0x93a850a84098))).map Grid.toRows)
private def box17503_14_gram1638_run64 : Option (Grid 11) := box17503_14_gram1638_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1638_run64_eq : (box17503_14_gram1638_run56.bind (run row17503Orientation.signs 3 0x93a850a84098)) = box17503_14_gram1638_run64 := by decide +kernel

private theorem box17503_14_gram1638_run : box17503_14_gram1636_right.bind (run row17503Orientation.signs 67 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251215093a853a851a850a884a140a1a381a081a941) = box17503_14_gram1638_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251215093a853a851a850a884a140a1a381a081a941 box17503_14_gram1638_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251215093a8 box17503_14_gram1638_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a285 box17503_14_gram1638_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285 box17503_14_gram1638_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a0 box17503_14_gram1638_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a0 box17503_14_gram1638_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a0 box17503_14_gram1638_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x93a850a84098a28591849084a94390524381a04182a0 box17503_14_gram1638_run56_eq (box17503_14_gram1638_run64_eq))))))))

private def box17503_14_gram1638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1638_run64 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1638_left : Option (Grid 11) := box17503_14_gram1638_leftRows.map Grid.ofRows
private theorem box17503_14_gram1638_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1638_run64 0 0 8 10 (-58890198315323) false = box17503_14_gram1638_left := by decide +kernel

private def box17503_14_gram1638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1638_run64 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1638_right : Option (Grid 11) := box17503_14_gram1638_rightRows.map Grid.ofRows
private theorem box17503_14_gram1638_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1638_run64 0 0 8 10 (-58890198315323) true = box17503_14_gram1638_right := by decide +kernel

private def box17503_14_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04121a0a980a940913051a850a84098a2859184905292a140a1a04121a084909130))).map Grid.toRows)
private def box17503_14_gram1639_run0 : Option (Grid 11) := box17503_14_gram1639_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1639_run0_eq : (box17503_14_gram1638_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04121a0a980a940913051a850a84098a2859184905292a140a1a04121a084909130)) = box17503_14_gram1639_run0 := by decide +kernel

private def box17503_14_gram1639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1639_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04121a0a980a940913051a850a84098a285))).map Grid.toRows)
private def box17503_14_gram1639_run8 : Option (Grid 11) := box17503_14_gram1639_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1639_run8_eq : (box17503_14_gram1639_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04121a0a980a940913051a850a84098a285)) = box17503_14_gram1639_run8 := by decide +kernel

private def box17503_14_gram1639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1639_run8.bind (run row17503Orientation.signs 6 0x905292a190a150a1a251a041))).map Grid.toRows)
private def box17503_14_gram1639_run16 : Option (Grid 11) := box17503_14_gram1639_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1639_run16_eq : (box17503_14_gram1639_run8.bind (run row17503Orientation.signs 6 0x905292a190a150a1a251a041)) = box17503_14_gram1639_run16 := by decide +kernel

private theorem box17503_14_gram1639_run : box17503_14_gram1638_left.bind (run row17503Orientation.signs 22 0x905292a190a150a1a251a04121a0a980a940913051a850a84098a2859184905292a140a1a04121a084909130) = box17503_14_gram1639_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a190a150a1a251a04121a0a980a940913051a850a84098a2859184905292a140a1a04121a084909130 box17503_14_gram1639_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a190a150a1a251a04121a0a980a940913051a850a84098a285 box17503_14_gram1639_run8_eq (box17503_14_gram1639_run16_eq))

def box17503_14_gram1639 : Tree 11 := .close 22 0x905292a190a150a1a251a04121a0a980a940913051a850a84098a2859184905292a140a1a04121a084909130
private theorem box17503_14_gram1639_checked : box17503_14_gram1639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1638_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1639_run (by decide +kernel)

private def box17503_14_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1638_right.bind (run row17503Orientation.signs 8 0xa941a92121a0a290914091304098a28591849084905284a192a140a1a081a04182a021a084909130))).map Grid.toRows)
private def box17503_14_gram1640_run0 : Option (Grid 11) := box17503_14_gram1640_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1640_run0_eq : (box17503_14_gram1638_right.bind (run row17503Orientation.signs 8 0xa941a92121a0a290914091304098a28591849084905284a192a140a1a081a04182a021a084909130)) = box17503_14_gram1640_run0 := by decide +kernel

private def box17503_14_gram1640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1640_run0.bind (run row17503Orientation.signs 8 0xa941a92121a0a290914091304098a28591849084905284a1))).map Grid.toRows)
private def box17503_14_gram1640_run8 : Option (Grid 11) := box17503_14_gram1640_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1640_run8_eq : (box17503_14_gram1640_run0.bind (run row17503Orientation.signs 8 0xa941a92121a0a290914091304098a28591849084905284a1)) = box17503_14_gram1640_run8 := by decide +kernel

private def box17503_14_gram1640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1640_run8.bind (run row17503Orientation.signs 4 0xa941a92121a0a290))).map Grid.toRows)
private def box17503_14_gram1640_run16 : Option (Grid 11) := box17503_14_gram1640_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1640_run16_eq : (box17503_14_gram1640_run8.bind (run row17503Orientation.signs 4 0xa941a92121a0a290)) = box17503_14_gram1640_run16 := by decide +kernel

private theorem box17503_14_gram1640_run : box17503_14_gram1638_right.bind (run row17503Orientation.signs 20 0xa941a92121a0a290914091304098a28591849084905284a192a140a1a081a04182a021a084909130) = box17503_14_gram1640_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa941a92121a0a290914091304098a28591849084905284a192a140a1a081a04182a021a084909130 box17503_14_gram1640_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa941a92121a0a290914091304098a28591849084905284a1 box17503_14_gram1640_run8_eq (box17503_14_gram1640_run16_eq))

def box17503_14_gram1640 : Tree 11 := .close 20 0xa941a92121a0a290914091304098a28591849084905284a192a140a1a081a04182a021a084909130
private theorem box17503_14_gram1640_checked : box17503_14_gram1640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1638_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1640_run (by decide +kernel)

def box17503_14_gram1638 : Tree 11 := .split 67 0x93a850a84098a28591849084a94390524381a04182a0849050a840989285905240a1a04182a095a84098a2859285a9439052438182a08490a2859285905282a0a285928582a095a8a285a94382a093a8a28582a0a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251215093a853a851a850a884a140a1a381a081a941 8 10 (-58890198315323) box17503_14_gram1639 box17503_14_gram1640
private theorem box17503_14_gram1638_checked : box17503_14_gram1638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1636_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1638_run box17503_14_gram1638_left_eq box17503_14_gram1638_right_eq box17503_14_gram1639_checked box17503_14_gram1640_checked

def box17503_14_gram1636 : Tree 11 := .split 2 0x93818031 1 10 (120531725100087) box17503_14_gram1637 box17503_14_gram1638
private theorem box17503_14_gram1636_checked : box17503_14_gram1636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1635_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1636_run box17503_14_gram1636_left_eq box17503_14_gram1636_right_eq box17503_14_gram1637_checked box17503_14_gram1638_checked

private def box17503_14_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1635_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_14_gram1641_run0 : Option (Grid 11) := box17503_14_gram1641_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1641_run0_eq : (box17503_14_gram1635_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a3818031)) = box17503_14_gram1641_run0 := by decide +kernel

private def box17503_14_gram1641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1641_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_14_gram1641_run8 : Option (Grid 11) := box17503_14_gram1641_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1641_run8_eq : (box17503_14_gram1641_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_14_gram1641_run8 := by decide +kernel

private theorem box17503_14_gram1641_run : box17503_14_gram1635_right.bind (run row17503Orientation.signs 10 0x954354a19381438153a891a851a884a1a3818031) = box17503_14_gram1641_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a19381438153a891a851a884a1a3818031 box17503_14_gram1641_run0_eq (box17503_14_gram1641_run8_eq)

private def box17503_14_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1641_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1641_left : Option (Grid 11) := box17503_14_gram1641_leftRows.map Grid.ofRows
private theorem box17503_14_gram1641_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1641_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1641_left := by decide +kernel

private def box17503_14_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1641_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1641_right : Option (Grid 11) := box17503_14_gram1641_rightRows.map Grid.ofRows
private theorem box17503_14_gram1641_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1641_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1641_right := by decide +kernel

private def box17503_14_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1641_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a087a5a94375a14381a251215093a851a850a884a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1642_run0 : Option (Grid 11) := box17503_14_gram1642_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1642_run0_eq : (box17503_14_gram1641_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a087a5a94375a14381a251215093a851a850a884a1a381a081a941)) = box17503_14_gram1642_run0 := by decide +kernel

private def box17503_14_gram1642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1642_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a087a5a94375a14381a251))).map Grid.toRows)
private def box17503_14_gram1642_run8 : Option (Grid 11) := box17503_14_gram1642_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1642_run8_eq : (box17503_14_gram1642_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a087a5a94375a14381a251)) = box17503_14_gram1642_run8 := by decide +kernel

private def box17503_14_gram1642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1642_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a251))).map Grid.toRows)
private def box17503_14_gram1642_run16 : Option (Grid 11) := box17503_14_gram1642_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1642_run16_eq : (box17503_14_gram1642_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a251)) = box17503_14_gram1642_run16 := by decide +kernel

private def box17503_14_gram1642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1642_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_14_gram1642_run24 : Option (Grid 11) := box17503_14_gram1642_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1642_run24_eq : (box17503_14_gram1642_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0)) = box17503_14_gram1642_run24 := by decide +kernel

private def box17503_14_gram1642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1642_run24.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_14_gram1642_run32 : Option (Grid 11) := box17503_14_gram1642_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1642_run32_eq : (box17503_14_gram1642_run24.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_14_gram1642_run32 := by decide +kernel

private theorem box17503_14_gram1642_run : box17503_14_gram1641_left.bind (run row17503Orientation.signs 34 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a087a5a94375a14381a251215093a851a850a884a1a381a081a941) = box17503_14_gram1642_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a087a5a94375a14381a251215093a851a850a884a1a381a081a941 box17503_14_gram1642_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a087a5a94375a14381a251 box17503_14_gram1642_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a251 box17503_14_gram1642_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a25121a0a25121a0a25121a0 box17503_14_gram1642_run24_eq (box17503_14_gram1642_run32_eq))))

private def box17503_14_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1642_run32 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1642_left : Option (Grid 11) := box17503_14_gram1642_leftRows.map Grid.ofRows
private theorem box17503_14_gram1642_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1642_run32 0 0 8 10 (-58890198315323) false = box17503_14_gram1642_left := by decide +kernel

private def box17503_14_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1642_run32 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1642_right : Option (Grid 11) := box17503_14_gram1642_rightRows.map Grid.ofRows
private theorem box17503_14_gram1642_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1642_run32 0 0 8 10 (-58890198315323) true = box17503_14_gram1642_right := by decide +kernel

private def box17503_14_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1642_left.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251503121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1643_run0 : Option (Grid 11) := box17503_14_gram1643_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run0_eq : (box17503_14_gram1642_left.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251503121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0)) = box17503_14_gram1643_run0 := by decide +kernel

private def box17503_14_gram1643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1643_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251503121a093a853a891a851a850a89184))).map Grid.toRows)
private def box17503_14_gram1643_run8 : Option (Grid 11) := box17503_14_gram1643_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run8_eq : (box17503_14_gram1643_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251503121a093a853a891a851a850a89184)) = box17503_14_gram1643_run8 := by decide +kernel

private def box17503_14_gram1643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1643_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251))).map Grid.toRows)
private def box17503_14_gram1643_run16 : Option (Grid 11) := box17503_14_gram1643_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run16_eq : (box17503_14_gram1643_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251)) = box17503_14_gram1643_run16 := by decide +kernel

private def box17503_14_gram1643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1643_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251))).map Grid.toRows)
private def box17503_14_gram1643_run24 : Option (Grid 11) := box17503_14_gram1643_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run24_eq : (box17503_14_gram1643_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251)) = box17503_14_gram1643_run24 := by decide +kernel

private def box17503_14_gram1643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1643_run24.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1))).map Grid.toRows)
private def box17503_14_gram1643_run32 : Option (Grid 11) := box17503_14_gram1643_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run32_eq : (box17503_14_gram1643_run24.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1)) = box17503_14_gram1643_run32 := by decide +kernel

private def box17503_14_gram1643_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1643_run32.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a251))).map Grid.toRows)
private def box17503_14_gram1643_run40 : Option (Grid 11) := box17503_14_gram1643_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run40_eq : (box17503_14_gram1643_run32.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a251)) = box17503_14_gram1643_run40 := by decide +kernel

private def box17503_14_gram1643_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1643_run40.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296))).map Grid.toRows)
private def box17503_14_gram1643_run48 : Option (Grid 11) := box17503_14_gram1643_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run48_eq : (box17503_14_gram1643_run40.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296)) = box17503_14_gram1643_run48 := by decide +kernel

private def box17503_14_gram1643_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1643_run48.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251))).map Grid.toRows)
private def box17503_14_gram1643_run56 : Option (Grid 11) := box17503_14_gram1643_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run56_eq : (box17503_14_gram1643_run48.bind (run row17503Orientation.signs 8 0x907370929762905292a190a170a1a2517251)) = box17503_14_gram1643_run56 := by decide +kernel

private def box17503_14_gram1643_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1643_run56.bind (run row17503Orientation.signs 1 0x9073))).map Grid.toRows)
private def box17503_14_gram1643_run64 : Option (Grid 11) := box17503_14_gram1643_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1643_run64_eq : (box17503_14_gram1643_run56.bind (run row17503Orientation.signs 1 0x9073)) = box17503_14_gram1643_run64 := by decide +kernel

private theorem box17503_14_gram1643_run : box17503_14_gram1642_left.bind (run row17503Orientation.signs 65 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251503121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0) = box17503_14_gram1643_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251503121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0 box17503_14_gram1643_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251503121a093a853a891a851a850a89184 box17503_14_gram1643_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251 box17503_14_gram1643_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251 box17503_14_gram1643_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1 box17503_14_gram1643_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a251 box17503_14_gram1643_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296 box17503_14_gram1643_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x907370929762905292a190a170a1a2517251 box17503_14_gram1643_run56_eq (box17503_14_gram1643_run64_eq))))))))

def box17503_14_gram1643 : Tree 11 := .close 65 0x907370929762905292a190a170a1a2517251a941502121a09180913093a850a87296927691849084a943905292a14381a2517251a04121a0849040989276905292a1a251725121a097a895a89276a943a251725121a097a893a8a94375a14381a251503121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0
private theorem box17503_14_gram1643_checked : box17503_14_gram1643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1642_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1643_run (by decide +kernel)

private def box17503_14_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1642_right.bind (run row17503Orientation.signs 8 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a192a14381a251503121a095a893a853a851a850a89184a94387a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram1644_run0 : Option (Grid 11) := box17503_14_gram1644_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1644_run0_eq : (box17503_14_gram1642_right.bind (run row17503Orientation.signs 8 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a192a14381a251503121a095a893a853a851a850a89184a94387a184a1a381a081)) = box17503_14_gram1644_run0 := by decide +kernel

private def box17503_14_gram1644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1644_run0.bind (run row17503Orientation.signs 8 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a192a14381a251503121a095a893a853a8))).map Grid.toRows)
private def box17503_14_gram1644_run8 : Option (Grid 11) := box17503_14_gram1644_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1644_run8_eq : (box17503_14_gram1644_run0.bind (run row17503Orientation.signs 8 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a192a14381a251503121a095a893a853a8)) = box17503_14_gram1644_run8 := by decide +kernel

private def box17503_14_gram1644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1644_run8.bind (run row17503Orientation.signs 8 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a1))).map Grid.toRows)
private def box17503_14_gram1644_run16 : Option (Grid 11) := box17503_14_gram1644_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1644_run16_eq : (box17503_14_gram1644_run8.bind (run row17503Orientation.signs 8 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a1)) = box17503_14_gram1644_run16 := by decide +kernel

private def box17503_14_gram1644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1644_run16.bind (run row17503Orientation.signs 8 0x8094409390529276928540a17251a041))).map Grid.toRows)
private def box17503_14_gram1644_run24 : Option (Grid 11) := box17503_14_gram1644_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1644_run24_eq : (box17503_14_gram1644_run16.bind (run row17503Orientation.signs 8 0x8094409390529276928540a17251a041)) = box17503_14_gram1644_run24 := by decide +kernel

private theorem box17503_14_gram1644_run : box17503_14_gram1642_right.bind (run row17503Orientation.signs 32 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a192a14381a251503121a095a893a853a851a850a89184a94387a184a1a381a081) = box17503_14_gram1644_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a192a14381a251503121a095a893a853a851a850a89184a94387a184a1a381a081 box17503_14_gram1644_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a192a14381a251503121a095a893a853a8 box17503_14_gram1644_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a1 box17503_14_gram1644_run16_eq (box17503_14_gram1644_run24_eq)))

def box17503_14_gram1644 : Tree 11 := .close 32 0x8094409390529276928540a17251a04182a021a097a895a84098a943905275a192a14381a251503121a095a893a853a851a850a89184a94387a184a1a381a081
private theorem box17503_14_gram1644_checked : box17503_14_gram1644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1642_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1644_run (by decide +kernel)

def box17503_14_gram1642 : Tree 11 := .split 34 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a087a5a94375a14381a251215093a851a850a884a1a381a081a941 8 10 (-58890198315323) box17503_14_gram1643 box17503_14_gram1644
private theorem box17503_14_gram1642_checked : box17503_14_gram1642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1641_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1642_run box17503_14_gram1642_left_eq box17503_14_gram1642_right_eq box17503_14_gram1643_checked box17503_14_gram1644_checked

private def box17503_14_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1641_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_14_gram1645_run0 : Option (Grid 11) := box17503_14_gram1645_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1645_run0_eq : (box17503_14_gram1641_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_14_gram1645_run0 := by decide +kernel

private theorem box17503_14_gram1645_run : box17503_14_gram1641_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_14_gram1645_run0 :=
  box17503_14_gram1645_run0_eq

private def box17503_14_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1645_run0 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1645_left : Option (Grid 11) := box17503_14_gram1645_leftRows.map Grid.ofRows
private theorem box17503_14_gram1645_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1645_run0 0 0 8 10 (-58890198315323) false = box17503_14_gram1645_left := by decide +kernel

private def box17503_14_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1645_run0 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1645_right : Option (Grid 11) := box17503_14_gram1645_rightRows.map Grid.ofRows
private theorem box17503_14_gram1645_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1645_run0 0 0 8 10 (-58890198315323) true = box17503_14_gram1645_right := by decide +kernel

private def box17503_14_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1645_left.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a093a8a943a25121a054a14381a2515031215051a850a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1646_run0 : Option (Grid 11) := box17503_14_gram1646_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1646_run0_eq : (box17503_14_gram1645_left.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a093a8a943a25121a054a14381a2515031215051a850a884a1a381a081)) = box17503_14_gram1646_run0 := by decide +kernel

private def box17503_14_gram1646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1646_run0.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a093a8a943a25121a054a14381))).map Grid.toRows)
private def box17503_14_gram1646_run8 : Option (Grid 11) := box17503_14_gram1646_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1646_run8_eq : (box17503_14_gram1646_run0.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943a25121a093a8a943a25121a054a14381)) = box17503_14_gram1646_run8 := by decide +kernel

private def box17503_14_gram1646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1646_run8.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943))).map Grid.toRows)
private def box17503_14_gram1646_run16 : Option (Grid 11) := box17503_14_gram1646_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1646_run16_eq : (box17503_14_gram1646_run8.bind (run row17503Orientation.signs 8 0x9243a251425121a0321095a893a8a943)) = box17503_14_gram1646_run16 := by decide +kernel

private theorem box17503_14_gram1646_run : box17503_14_gram1645_left.bind (run row17503Orientation.signs 24 0x9243a251425121a0321095a893a8a943a25121a093a8a943a25121a054a14381a2515031215051a850a884a1a381a081) = box17503_14_gram1646_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9243a251425121a0321095a893a8a943a25121a093a8a943a25121a054a14381a2515031215051a850a884a1a381a081 box17503_14_gram1646_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9243a251425121a0321095a893a8a943a25121a093a8a943a25121a054a14381 box17503_14_gram1646_run8_eq (box17503_14_gram1646_run16_eq))

private def box17503_14_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1646_run16 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1646_left : Option (Grid 11) := box17503_14_gram1646_leftRows.map Grid.ofRows
private theorem box17503_14_gram1646_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1646_run16 0 0 1 8 (194676495040075) false = box17503_14_gram1646_left := by decide +kernel

private def box17503_14_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1646_run16 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1646_right : Option (Grid 11) := box17503_14_gram1646_rightRows.map Grid.ofRows
private theorem box17503_14_gram1646_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1646_run16 0 0 1 8 (194676495040075) true = box17503_14_gram1646_right := by decide +kernel

private def box17503_14_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1646_left.bind (run row17503Orientation.signs 8 0x905292a1a251a94121a0918051a890a850a89184a943905284a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1647_run0 : Option (Grid 11) := box17503_14_gram1647_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1647_run0_eq : (box17503_14_gram1646_left.bind (run row17503Orientation.signs 8 0x905292a1a251a94121a0918051a890a850a89184a943905284a1a3814381a081a251803121a0)) = box17503_14_gram1647_run0 := by decide +kernel

private def box17503_14_gram1647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1647_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a94121a0918051a890a850a89184a943))).map Grid.toRows)
private def box17503_14_gram1647_run8 : Option (Grid 11) := box17503_14_gram1647_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1647_run8_eq : (box17503_14_gram1647_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a94121a0918051a890a850a89184a943)) = box17503_14_gram1647_run8 := by decide +kernel

private def box17503_14_gram1647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1647_run8.bind (run row17503Orientation.signs 3 0x905292a1a251))).map Grid.toRows)
private def box17503_14_gram1647_run16 : Option (Grid 11) := box17503_14_gram1647_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1647_run16_eq : (box17503_14_gram1647_run8.bind (run row17503Orientation.signs 3 0x905292a1a251)) = box17503_14_gram1647_run16 := by decide +kernel

private theorem box17503_14_gram1647_run : box17503_14_gram1646_left.bind (run row17503Orientation.signs 19 0x905292a1a251a94121a0918051a890a850a89184a943905284a1a3814381a081a251803121a0) = box17503_14_gram1647_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x905292a1a251a94121a0918051a890a850a89184a943905284a1a3814381a081a251803121a0 box17503_14_gram1647_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a251a94121a0918051a890a850a89184a943 box17503_14_gram1647_run8_eq (box17503_14_gram1647_run16_eq))

def box17503_14_gram1647 : Tree 11 := .close 19 0x905292a1a251a94121a0918051a890a850a89184a943905284a1a3814381a081a251803121a0
private theorem box17503_14_gram1647_checked : box17503_14_gram1647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1646_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1647_run (by decide +kernel)

private def box17503_14_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1646_right.bind (run row17503Orientation.signs 8 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a870a850a8729697a387a3a9439243905287a1a3814381a081a2514251803121a0))).map Grid.toRows)
private def box17503_14_gram1648_run0 : Option (Grid 11) := box17503_14_gram1648_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1648_run0_eq : (box17503_14_gram1646_right.bind (run row17503Orientation.signs 8 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a870a850a8729697a387a3a9439243905287a1a3814381a081a2514251803121a0)) = box17503_14_gram1648_run0 := by decide +kernel

private def box17503_14_gram1648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1648_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a870a850a8729697a387a3a94392439052))).map Grid.toRows)
private def box17503_14_gram1648_run8 : Option (Grid 11) := box17503_14_gram1648_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1648_run8_eq : (box17503_14_gram1648_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a870a850a8729697a387a3a94392439052)) = box17503_14_gram1648_run8 := by decide +kernel

private def box17503_14_gram1648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1648_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a8))).map Grid.toRows)
private def box17503_14_gram1648_run16 : Option (Grid 11) := box17503_14_gram1648_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1648_run16_eq : (box17503_14_gram1648_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a8)) = box17503_14_gram1648_run16 := by decide +kernel

private def box17503_14_gram1648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1648_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a1a2517251502191802130))).map Grid.toRows)
private def box17503_14_gram1648_run24 : Option (Grid 11) := box17503_14_gram1648_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1648_run24_eq : (box17503_14_gram1648_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a1a2517251502191802130)) = box17503_14_gram1648_run24 := by decide +kernel

private def box17503_14_gram1648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1648_run24.bind (run row17503Orientation.signs 2 0x90737092))).map Grid.toRows)
private def box17503_14_gram1648_run32 : Option (Grid 11) := box17503_14_gram1648_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1648_run32_eq : (box17503_14_gram1648_run24.bind (run row17503Orientation.signs 2 0x90737092)) = box17503_14_gram1648_run32 := by decide +kernel

private theorem box17503_14_gram1648_run : box17503_14_gram1646_right.bind (run row17503Orientation.signs 34 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a870a850a8729697a387a3a9439243905287a1a3814381a081a2514251803121a0) = box17503_14_gram1648_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a870a850a8729697a387a3a9439243905287a1a3814381a081a2514251803121a0 box17503_14_gram1648_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a870a850a8729697a387a3a94392439052 box17503_14_gram1648_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a8 box17503_14_gram1648_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x907370929762905292a1a2517251502191802130 box17503_14_gram1648_run24_eq (box17503_14_gram1648_run32_eq))))

def box17503_14_gram1648 : Tree 11 := .close 34 0x907370929762905292a1a2517251502191802130321032a997a875a893a891a851a890a870a850a8729697a387a3a9439243905287a1a3814381a081a2514251803121a0
private theorem box17503_14_gram1648_checked : box17503_14_gram1648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1646_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1648_run (by decide +kernel)

def box17503_14_gram1646 : Tree 11 := .split 24 0x9243a251425121a0321095a893a8a943a25121a093a8a943a25121a054a14381a2515031215051a850a884a1a381a081 1 8 (194676495040075) box17503_14_gram1647 box17503_14_gram1648
private theorem box17503_14_gram1646_checked : box17503_14_gram1646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1645_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1646_run box17503_14_gram1646_left_eq box17503_14_gram1646_right_eq box17503_14_gram1647_checked box17503_14_gram1648_checked

private def box17503_14_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1645_right.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a94354a14381a2515031215093a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1649_run0 : Option (Grid 11) := box17503_14_gram1649_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1649_run0_eq : (box17503_14_gram1645_right.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a94354a14381a2515031215093a853a891a851a850a89184a94384a140a1a381a081)) = box17503_14_gram1649_run0 := by decide +kernel

private def box17503_14_gram1649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1649_run0.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a94354a14381a2515031215093a853a891a8))).map Grid.toRows)
private def box17503_14_gram1649_run8 : Option (Grid 11) := box17503_14_gram1649_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1649_run8_eq : (box17503_14_gram1649_run0.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a94354a14381a2515031215093a853a891a8)) = box17503_14_gram1649_run8 := by decide +kernel

private def box17503_14_gram1649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1649_run8.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a943))).map Grid.toRows)
private def box17503_14_gram1649_run16 : Option (Grid 11) := box17503_14_gram1649_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1649_run16_eq : (box17503_14_gram1649_run8.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a943)) = box17503_14_gram1649_run16 := by decide +kernel

private def box17503_14_gram1649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1649_run16.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098))).map Grid.toRows)
private def box17503_14_gram1649_run24 : Option (Grid 11) := box17503_14_gram1649_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1649_run24_eq : (box17503_14_gram1649_run16.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098)) = box17503_14_gram1649_run24 := by decide +kernel

private def box17503_14_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1649_run24.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a1))).map Grid.toRows)
private def box17503_14_gram1649_run32 : Option (Grid 11) := box17503_14_gram1649_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1649_run32_eq : (box17503_14_gram1649_run24.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a1)) = box17503_14_gram1649_run32 := by decide +kernel

private def box17503_14_gram1649_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1649_run32.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130))).map Grid.toRows)
private def box17503_14_gram1649_run40 : Option (Grid 11) := box17503_14_gram1649_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1649_run40_eq : (box17503_14_gram1649_run32.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130)) = box17503_14_gram1649_run40 := by decide +kernel

private def box17503_14_gram1649_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1649_run40.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a1))).map Grid.toRows)
private def box17503_14_gram1649_run48 : Option (Grid 11) := box17503_14_gram1649_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1649_run48_eq : (box17503_14_gram1649_run40.bind (run row17503Orientation.signs 8 0x5420421050a8a098409821544293905292a1)) = box17503_14_gram1649_run48 := by decide +kernel

private def box17503_14_gram1649_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1649_run48.bind (run row17503Orientation.signs 1 0x5420))).map Grid.toRows)
private def box17503_14_gram1649_run56 : Option (Grid 11) := box17503_14_gram1649_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1649_run56_eq : (box17503_14_gram1649_run48.bind (run row17503Orientation.signs 1 0x5420)) = box17503_14_gram1649_run56 := by decide +kernel

private theorem box17503_14_gram1649_run : box17503_14_gram1645_right.bind (run row17503Orientation.signs 57 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a94354a14381a2515031215093a853a891a851a850a89184a94384a140a1a381a081) = box17503_14_gram1649_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a94354a14381a2515031215093a853a891a851a850a89184a94384a140a1a381a081 box17503_14_gram1649_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a94354a14381a2515031215093a853a891a8 box17503_14_gram1649_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a943 box17503_14_gram1649_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098 box17503_14_gram1649_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a1 box17503_14_gram1649_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130 box17503_14_gram1649_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x5420421050a8a098409821544293905292a1 box17503_14_gram1649_run48_eq (box17503_14_gram1649_run56_eq)))))))

def box17503_14_gram1649 : Tree 11 := .close 57 0x5420421050a8a098409821544293905292a14381a2514251a94121a0849091809130321093a850a89184a9439043905292a14381a251a04121a0849095a893a84098a943905292a1a25121a095a893a8a94354a14381a2515031215093a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram1649_checked : box17503_14_gram1649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1645_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1649_run (by decide +kernel)

def box17503_14_gram1645 : Tree 11 := .split 1 0xa941 8 10 (-58890198315323) box17503_14_gram1646 box17503_14_gram1649
private theorem box17503_14_gram1645_checked : box17503_14_gram1645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1641_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1645_run box17503_14_gram1645_left_eq box17503_14_gram1645_right_eq box17503_14_gram1646_checked box17503_14_gram1649_checked

def box17503_14_gram1641 : Tree 11 := .split 10 0x954354a19381438153a891a851a884a1a3818031 1 10 (120531725100087) box17503_14_gram1642 box17503_14_gram1645
private theorem box17503_14_gram1641_checked : box17503_14_gram1641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1635_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1641_run box17503_14_gram1641_left_eq box17503_14_gram1641_right_eq box17503_14_gram1642_checked box17503_14_gram1645_checked

def box17503_14_gram1635 : Tree 11 := .split 3 0x9031938191a8 1 8 (188687280159868) box17503_14_gram1636 box17503_14_gram1641
theorem box17503_14_gram1635_checked : box17503_14_gram1635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1611_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1635_run box17503_14_gram1635_left_eq box17503_14_gram1635_right_eq box17503_14_gram1636_checked box17503_14_gram1641_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
