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
private def box17503_14_gram2441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2440_left.bind (run row17503Orientation.signs 2 0x51a451a8))).map Grid.toRows)
private def box17503_14_gram2441_run0 : Option (Grid 11) := box17503_14_gram2441_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2441_run0_eq : (box17503_14_gram2440_left.bind (run row17503Orientation.signs 2 0x51a451a8)) = box17503_14_gram2441_run0 := by decide +kernel

private theorem box17503_14_gram2441_run : box17503_14_gram2440_left.bind (run row17503Orientation.signs 2 0x51a451a8) = box17503_14_gram2441_run0 :=
  box17503_14_gram2441_run0_eq

private def box17503_14_gram2441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2441_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2441_left : Option (Grid 11) := box17503_14_gram2441_leftRows.map Grid.ofRows
private theorem box17503_14_gram2441_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2441_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2441_left := by decide +kernel

private def box17503_14_gram2441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2441_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2441_right : Option (Grid 11) := box17503_14_gram2441_rightRows.map Grid.ofRows
private theorem box17503_14_gram2441_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2441_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2441_right := by decide +kernel

private def box17503_14_gram2442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2441_left.bind (run row17503Orientation.signs 2 0x84a554a1))).map Grid.toRows)
private def box17503_14_gram2442_run0 : Option (Grid 11) := box17503_14_gram2442_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2442_run0_eq : (box17503_14_gram2441_left.bind (run row17503Orientation.signs 2 0x84a554a1)) = box17503_14_gram2442_run0 := by decide +kernel

private theorem box17503_14_gram2442_run : box17503_14_gram2441_left.bind (run row17503Orientation.signs 2 0x84a554a1) = box17503_14_gram2442_run0 :=
  box17503_14_gram2442_run0_eq

private def box17503_14_gram2442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2442_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2442_left : Option (Grid 11) := box17503_14_gram2442_leftRows.map Grid.ofRows
private theorem box17503_14_gram2442_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2442_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2442_left := by decide +kernel

private def box17503_14_gram2442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2442_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2442_right : Option (Grid 11) := box17503_14_gram2442_rightRows.map Grid.ofRows
private theorem box17503_14_gram2442_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2442_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2442_right := by decide +kernel

private def box17503_14_gram2443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2442_left.bind (run row17503Orientation.signs 6 0x9031938191a4a94191a884a1))).map Grid.toRows)
private def box17503_14_gram2443_run0 : Option (Grid 11) := box17503_14_gram2443_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2443_run0_eq : (box17503_14_gram2442_left.bind (run row17503Orientation.signs 6 0x9031938191a4a94191a884a1)) = box17503_14_gram2443_run0 := by decide +kernel

private theorem box17503_14_gram2443_run : box17503_14_gram2442_left.bind (run row17503Orientation.signs 6 0x9031938191a4a94191a884a1) = box17503_14_gram2443_run0 :=
  box17503_14_gram2443_run0_eq

private def box17503_14_gram2443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2443_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2443_left : Option (Grid 11) := box17503_14_gram2443_leftRows.map Grid.ofRows
private theorem box17503_14_gram2443_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2443_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2443_left := by decide +kernel

private def box17503_14_gram2443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2443_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2443_right : Option (Grid 11) := box17503_14_gram2443_rightRows.map Grid.ofRows
private theorem box17503_14_gram2443_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2443_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2443_right := by decide +kernel

private def box17503_14_gram2444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2443_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0a28582a054a1a981938143814081a25153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2444_run0 : Option (Grid 11) := box17503_14_gram2444_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2444_run0_eq : (box17503_14_gram2443_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0a28582a054a1a981938143814081a25153a851a850a8918484a1a381a0818031)) = box17503_14_gram2444_run0 := by decide +kernel

private def box17503_14_gram2444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2444_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0a28582a054a1a981938143814081a251))).map Grid.toRows)
private def box17503_14_gram2444_run8 : Option (Grid 11) := box17503_14_gram2444_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2444_run8_eq : (box17503_14_gram2444_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0a28582a054a1a981938143814081a251)) = box17503_14_gram2444_run8 := by decide +kernel

private def box17503_14_gram2444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2444_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0))).map Grid.toRows)
private def box17503_14_gram2444_run16 : Option (Grid 11) := box17503_14_gram2444_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2444_run16_eq : (box17503_14_gram2444_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0)) = box17503_14_gram2444_run16 := by decide +kernel

private def box17503_14_gram2444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2444_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a0))).map Grid.toRows)
private def box17503_14_gram2444_run24 : Option (Grid 11) := box17503_14_gram2444_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2444_run24_eq : (box17503_14_gram2444_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a0)) = box17503_14_gram2444_run24 := by decide +kernel

private def box17503_14_gram2444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2444_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490))).map Grid.toRows)
private def box17503_14_gram2444_run32 : Option (Grid 11) := box17503_14_gram2444_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2444_run32_eq : (box17503_14_gram2444_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490)) = box17503_14_gram2444_run32 := by decide +kernel

private theorem box17503_14_gram2444_run : box17503_14_gram2443_left.bind (run row17503Orientation.signs 40 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0a28582a054a1a981938143814081a25153a851a850a8918484a1a381a0818031) = box17503_14_gram2444_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0a28582a054a1a981938143814081a25153a851a850a8918484a1a381a0818031 box17503_14_gram2444_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0a28582a054a1a981938143814081a251 box17503_14_gram2444_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0 box17503_14_gram2444_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a0 box17503_14_gram2444_run24_eq (box17503_14_gram2444_run32_eq))))

def box17503_14_gram2444 : Tree 11 := .close 40 0x312032a921a993a891a4a94343818490a980905292a8a2859285a943954382a093a8a285a94382a093a8a285a94382a0a28582a054a1a981938143814081a25153a851a850a8918484a1a381a0818031
private theorem box17503_14_gram2444_checked : box17503_14_gram2444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2443_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2444_run (by decide +kernel)

private def box17503_14_gram2445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2443_right.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2445_run0 : Option (Grid 11) := box17503_14_gram2445_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2445_run0_eq : (box17503_14_gram2443_right.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031)) = box17503_14_gram2445_run0 := by decide +kernel

private def box17503_14_gram2445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2445_run0.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a943))).map Grid.toRows)
private def box17503_14_gram2445_run8 : Option (Grid 11) := box17503_14_gram2445_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2445_run8_eq : (box17503_14_gram2445_run0.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a943)) = box17503_14_gram2445_run8 := by decide +kernel

private def box17503_14_gram2445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2445_run8.bind (run row17503Orientation.signs 2 0x93a851a4))).map Grid.toRows)
private def box17503_14_gram2445_run16 : Option (Grid 11) := box17503_14_gram2445_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2445_run16_eq : (box17503_14_gram2445_run8.bind (run row17503Orientation.signs 2 0x93a851a4)) = box17503_14_gram2445_run16 := by decide +kernel

private theorem box17503_14_gram2445_run : box17503_14_gram2443_right.bind (run row17503Orientation.signs 18 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031) = box17503_14_gram2445_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031 box17503_14_gram2445_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a851a4a943954354a1438193a853a851a8a943 box17503_14_gram2445_run8_eq (box17503_14_gram2445_run16_eq))

private def box17503_14_gram2445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2445_run16 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2445_left : Option (Grid 11) := box17503_14_gram2445_leftRows.map Grid.ofRows
private theorem box17503_14_gram2445_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2445_run16 0 0 1 10 (157516641170946) false = box17503_14_gram2445_left := by decide +kernel

private def box17503_14_gram2445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2445_run16 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2445_right : Option (Grid 11) := box17503_14_gram2445_rightRows.map Grid.ofRows
private theorem box17503_14_gram2445_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2445_run16 0 0 1 10 (157516641170946) true = box17503_14_gram2445_right := by decide +kernel

private def box17503_14_gram2446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2445_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a9439043905282a095a893a8a2859285a943438182a095a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2446_run0 : Option (Grid 11) := box17503_14_gram2446_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2446_run0_eq : (box17503_14_gram2445_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a9439043905282a095a893a8a2859285a943438182a095a850a8a94384a140a1a381a081a251)) = box17503_14_gram2446_run0 := by decide +kernel

private def box17503_14_gram2446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2446_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a9439043905282a095a893a8a2859285a943438182a0))).map Grid.toRows)
private def box17503_14_gram2446_run8 : Option (Grid 11) := box17503_14_gram2446_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2446_run8_eq : (box17503_14_gram2446_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a9439043905282a095a893a8a2859285a943438182a0)) = box17503_14_gram2446_run8 := by decide +kernel

private def box17503_14_gram2446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2446_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a94390439052))).map Grid.toRows)
private def box17503_14_gram2446_run16 : Option (Grid 11) := box17503_14_gram2446_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2446_run16_eq : (box17503_14_gram2446_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a94390439052)) = box17503_14_gram2446_run16 := by decide +kernel

private def box17503_14_gram2446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2446_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180))).map Grid.toRows)
private def box17503_14_gram2446_run24 : Option (Grid 11) := box17503_14_gram2446_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2446_run24_eq : (box17503_14_gram2446_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180)) = box17503_14_gram2446_run24 := by decide +kernel

private def box17503_14_gram2446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2446_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a28592859184))).map Grid.toRows)
private def box17503_14_gram2446_run32 : Option (Grid 11) := box17503_14_gram2446_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2446_run32_eq : (box17503_14_gram2446_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a28592859184)) = box17503_14_gram2446_run32 := by decide +kernel

private def box17503_14_gram2446_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2446_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290))).map Grid.toRows)
private def box17503_14_gram2446_run40 : Option (Grid 11) := box17503_14_gram2446_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2446_run40_eq : (box17503_14_gram2446_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a290)) = box17503_14_gram2446_run40 := by decide +kernel

private def box17503_14_gram2446_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2446_run40.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_14_gram2446_run48 : Option (Grid 11) := box17503_14_gram2446_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2446_run48_eq : (box17503_14_gram2446_run40.bind (run row17503Orientation.signs 1 0x9052)) = box17503_14_gram2446_run48 := by decide +kernel

private theorem box17503_14_gram2446_run : box17503_14_gram2445_left.bind (run row17503Orientation.signs 49 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a9439043905282a095a893a8a2859285a943438182a095a850a8a94384a140a1a381a081a251) = box17503_14_gram2446_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a9439043905282a095a893a8a2859285a943438182a095a850a8a94384a140a1a381a081a251 box17503_14_gram2446_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a9439043905282a095a893a8a2859285a943438182a0 box17503_14_gram2446_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a94390439052 box17503_14_gram2446_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180 box17503_14_gram2446_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a28592859184 box17503_14_gram2446_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a150a1a251a941a04121a0a290 box17503_14_gram2446_run40_eq (box17503_14_gram2446_run48_eq))))))

def box17503_14_gram2446 : Tree 11 := .close 49 0x905292a190a150a1a251a941a04121a0a290a98050a8a29840988295a285928591849084a94390524381a04182a084909180913095a84098a2859285a9439043905282a095a893a8a2859285a943438182a095a850a8a94384a140a1a381a081a251
private theorem box17503_14_gram2446_checked : box17503_14_gram2446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2445_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2446_run (by decide +kernel)

private def box17503_14_gram2447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2445_right.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a14381a25182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2447_run0 : Option (Grid 11) := box17503_14_gram2447_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2447_run0_eq : (box17503_14_gram2445_right.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a14381a25182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_14_gram2447_run0 := by decide +kernel

private def box17503_14_gram2447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2447_run0.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a14381a25182a095a893a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram2447_run8 : Option (Grid 11) := box17503_14_gram2447_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2447_run8_eq : (box17503_14_gram2447_run0.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a14381a25182a095a893a853a851a850a8)) = box17503_14_gram2447_run8 := by decide +kernel

private def box17503_14_gram2447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2447_run8.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a1))).map Grid.toRows)
private def box17503_14_gram2447_run16 : Option (Grid 11) := box17503_14_gram2447_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2447_run16_eq : (box17503_14_gram2447_run8.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a1)) = box17503_14_gram2447_run16 := by decide +kernel

private def box17503_14_gram2447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2447_run16.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052))).map Grid.toRows)
private def box17503_14_gram2447_run24 : Option (Grid 11) := box17503_14_gram2447_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2447_run24_eq : (box17503_14_gram2447_run16.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052)) = box17503_14_gram2447_run24 := by decide +kernel

private def box17503_14_gram2447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2447_run24.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4))).map Grid.toRows)
private def box17503_14_gram2447_run32 : Option (Grid 11) := box17503_14_gram2447_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2447_run32_eq : (box17503_14_gram2447_run24.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a041849095a893a84098928551a4)) = box17503_14_gram2447_run32 := by decide +kernel

private def box17503_14_gram2447_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2447_run32.bind (run row17503Orientation.signs 6 0x409880944093905250a140a1))).map Grid.toRows)
private def box17503_14_gram2447_run40 : Option (Grid 11) := box17503_14_gram2447_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2447_run40_eq : (box17503_14_gram2447_run32.bind (run row17503Orientation.signs 6 0x409880944093905250a140a1)) = box17503_14_gram2447_run40 := by decide +kernel

private theorem box17503_14_gram2447_run : box17503_14_gram2445_right.bind (run row17503Orientation.signs 46 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a14381a25182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251) = box17503_14_gram2447_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a14381a25182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251 box17503_14_gram2447_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a14381a25182a095a893a853a851a850a8 box17503_14_gram2447_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a1 box17503_14_gram2447_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052 box17503_14_gram2447_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x409880944093905250a140a14381a041849095a893a84098928551a4 box17503_14_gram2447_run32_eq (box17503_14_gram2447_run40_eq)))))

def box17503_14_gram2447 : Tree 11 := .close 46 0x409880944093905250a140a14381a041849095a893a84098928551a4a94350439052438182a0849092859052a25182a0215095a89285a943504354a14381a25182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_14_gram2447_checked : box17503_14_gram2447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2445_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2447_run (by decide +kernel)

def box17503_14_gram2445 : Tree 11 := .split 18 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031 1 10 (157516641170946) box17503_14_gram2446 box17503_14_gram2447
private theorem box17503_14_gram2445_checked : box17503_14_gram2445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2443_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2445_run box17503_14_gram2445_left_eq box17503_14_gram2445_right_eq box17503_14_gram2446_checked box17503_14_gram2447_checked

def box17503_14_gram2443 : Tree 11 := .split 6 0x9031938191a4a94191a884a1 1 8 (164730420639040) box17503_14_gram2444 box17503_14_gram2445
private theorem box17503_14_gram2443_checked : box17503_14_gram2443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2442_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2443_run box17503_14_gram2443_left_eq box17503_14_gram2443_right_eq box17503_14_gram2444_checked box17503_14_gram2445_checked

private def box17503_14_gram2448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2442_right.bind (run row17503Orientation.signs 4 0x51a4904195a840a1))).map Grid.toRows)
private def box17503_14_gram2448_run0 : Option (Grid 11) := box17503_14_gram2448_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2448_run0_eq : (box17503_14_gram2442_right.bind (run row17503Orientation.signs 4 0x51a4904195a840a1)) = box17503_14_gram2448_run0 := by decide +kernel

private theorem box17503_14_gram2448_run : box17503_14_gram2442_right.bind (run row17503Orientation.signs 4 0x51a4904195a840a1) = box17503_14_gram2448_run0 :=
  box17503_14_gram2448_run0_eq

private def box17503_14_gram2448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2448_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2448_left : Option (Grid 11) := box17503_14_gram2448_leftRows.map Grid.ofRows
private theorem box17503_14_gram2448_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2448_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2448_left := by decide +kernel

private def box17503_14_gram2448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2448_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2448_right : Option (Grid 11) := box17503_14_gram2448_rightRows.map Grid.ofRows
private theorem box17503_14_gram2448_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2448_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2448_right := by decide +kernel

private def box17503_14_gram2449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2448_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a98193814381a25153a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2449_run0 : Option (Grid 11) := box17503_14_gram2449_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2449_run0_eq : (box17503_14_gram2448_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a98193814381a25153a851a8918484a1a381a0818031)) = box17503_14_gram2449_run0 := by decide +kernel

private def box17503_14_gram2449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2449_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a98193814381))).map Grid.toRows)
private def box17503_14_gram2449_run8 : Option (Grid 11) := box17503_14_gram2449_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2449_run8_eq : (box17503_14_gram2449_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a98193814381)) = box17503_14_gram2449_run8 := by decide +kernel

private def box17503_14_gram2449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2449_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2449_run16 : Option (Grid 11) := box17503_14_gram2449_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2449_run16_eq : (box17503_14_gram2449_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2449_run16 := by decide +kernel

private theorem box17503_14_gram2449_run : box17503_14_gram2448_left.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a98193814381a25153a851a8918484a1a381a0818031) = box17503_14_gram2449_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a98193814381a25153a851a8918484a1a381a0818031 box17503_14_gram2449_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a98193814381 box17503_14_gram2449_run8_eq (box17503_14_gram2449_run16_eq))

private def box17503_14_gram2449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2449_run16 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2449_left : Option (Grid 11) := box17503_14_gram2449_leftRows.map Grid.ofRows
private theorem box17503_14_gram2449_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2449_run16 0 0 1 10 (157516641170946) false = box17503_14_gram2449_left := by decide +kernel

private def box17503_14_gram2449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2449_run16 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2449_right : Option (Grid 11) := box17503_14_gram2449_rightRows.map Grid.ofRows
private theorem box17503_14_gram2449_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2449_run16 0 0 1 10 (157516641170946) true = box17503_14_gram2449_right := by decide +kernel

private def box17503_14_gram2450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2449_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1438182a093a851a850a884a140a1a981a381a081))).map Grid.toRows)
private def box17503_14_gram2450_run0 : Option (Grid 11) := box17503_14_gram2450_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2450_run0_eq : (box17503_14_gram2449_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1438182a093a851a850a884a140a1a981a381a081)) = box17503_14_gram2450_run0 := by decide +kernel

private def box17503_14_gram2450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2450_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1438182a0))).map Grid.toRows)
private def box17503_14_gram2450_run8 : Option (Grid 11) := box17503_14_gram2450_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2450_run8_eq : (box17503_14_gram2450_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1438182a0)) = box17503_14_gram2450_run8 := by decide +kernel

private def box17503_14_gram2450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2450_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_14_gram2450_run16 : Option (Grid 11) := box17503_14_gram2450_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2450_run16_eq : (box17503_14_gram2450_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_14_gram2450_run16 := by decide +kernel

private theorem box17503_14_gram2450_run : box17503_14_gram2449_left.bind (run row17503Orientation.signs 19 0x84104098905292a8a2859285a943954354a1438182a093a851a850a884a140a1a981a381a081) = box17503_14_gram2450_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x84104098905292a8a2859285a943954354a1438182a093a851a850a884a140a1a981a381a081 box17503_14_gram2450_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098905292a8a2859285a943954354a1438182a0 box17503_14_gram2450_run8_eq (box17503_14_gram2450_run16_eq))

def box17503_14_gram2450 : Tree 11 := .close 19 0x84104098905292a8a2859285a943954354a1438182a093a851a850a884a140a1a981a381a081
private theorem box17503_14_gram2450_checked : box17503_14_gram2450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2449_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2450_run (by decide +kernel)

private def box17503_14_gram2451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2449_right.bind (run row17503Orientation.signs 8 0x80949052849092a890a8a285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2451_run0 : Option (Grid 11) := box17503_14_gram2451_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2451_run0_eq : (box17503_14_gram2449_right.bind (run row17503Orientation.signs 8 0x80949052849092a890a8a285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a381a08182a0)) = box17503_14_gram2451_run0 := by decide +kernel

private def box17503_14_gram2451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2451_run0.bind (run row17503Orientation.signs 8 0x80949052849092a890a8a285a9439543905254a1438182a093a853a892a851a850a8a2859285))).map Grid.toRows)
private def box17503_14_gram2451_run8 : Option (Grid 11) := box17503_14_gram2451_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2451_run8_eq : (box17503_14_gram2451_run0.bind (run row17503Orientation.signs 8 0x80949052849092a890a8a285a9439543905254a1438182a093a853a892a851a850a8a2859285)) = box17503_14_gram2451_run8 := by decide +kernel

private def box17503_14_gram2451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2451_run8.bind (run row17503Orientation.signs 8 0x80949052849092a890a8a285a9439543905254a14381))).map Grid.toRows)
private def box17503_14_gram2451_run16 : Option (Grid 11) := box17503_14_gram2451_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2451_run16_eq : (box17503_14_gram2451_run8.bind (run row17503Orientation.signs 8 0x80949052849092a890a8a285a9439543905254a14381)) = box17503_14_gram2451_run16 := by decide +kernel

private def box17503_14_gram2451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2451_run16.bind (run row17503Orientation.signs 3 0x809490528490))).map Grid.toRows)
private def box17503_14_gram2451_run24 : Option (Grid 11) := box17503_14_gram2451_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2451_run24_eq : (box17503_14_gram2451_run16.bind (run row17503Orientation.signs 3 0x809490528490)) = box17503_14_gram2451_run24 := by decide +kernel

private theorem box17503_14_gram2451_run : box17503_14_gram2449_right.bind (run row17503Orientation.signs 27 0x80949052849092a890a8a285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a381a08182a0) = box17503_14_gram2451_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80949052849092a890a8a285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a381a08182a0 box17503_14_gram2451_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80949052849092a890a8a285a9439543905254a1438182a093a853a892a851a850a8a2859285 box17503_14_gram2451_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052849092a890a8a285a9439543905254a14381 box17503_14_gram2451_run16_eq (box17503_14_gram2451_run24_eq)))

def box17503_14_gram2451 : Tree 11 := .close 27 0x80949052849092a890a8a285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a381a08182a0
private theorem box17503_14_gram2451_checked : box17503_14_gram2451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2449_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2451_run (by decide +kernel)

def box17503_14_gram2449 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a98193814381a25153a851a8918484a1a381a0818031 1 10 (157516641170946) box17503_14_gram2450 box17503_14_gram2451
private theorem box17503_14_gram2449_checked : box17503_14_gram2449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2448_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2449_run box17503_14_gram2449_left_eq box17503_14_gram2449_right_eq box17503_14_gram2450_checked box17503_14_gram2451_checked

private def box17503_14_gram2452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2448_right.bind (run row17503Orientation.signs 8 0x51a454a193814381a94191a851a891a484a150818031))).map Grid.toRows)
private def box17503_14_gram2452_run0 : Option (Grid 11) := box17503_14_gram2452_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2452_run0_eq : (box17503_14_gram2448_right.bind (run row17503Orientation.signs 8 0x51a454a193814381a94191a851a891a484a150818031)) = box17503_14_gram2452_run0 := by decide +kernel

private def box17503_14_gram2452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2452_run0.bind (run row17503Orientation.signs 3 0x51a454a19381))).map Grid.toRows)
private def box17503_14_gram2452_run8 : Option (Grid 11) := box17503_14_gram2452_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2452_run8_eq : (box17503_14_gram2452_run0.bind (run row17503Orientation.signs 3 0x51a454a19381)) = box17503_14_gram2452_run8 := by decide +kernel

private theorem box17503_14_gram2452_run : box17503_14_gram2448_right.bind (run row17503Orientation.signs 11 0x51a454a193814381a94191a851a891a484a150818031) = box17503_14_gram2452_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a454a193814381a94191a851a891a484a150818031 box17503_14_gram2452_run0_eq (box17503_14_gram2452_run8_eq)

private def box17503_14_gram2452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2452_run8 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2452_left : Option (Grid 11) := box17503_14_gram2452_leftRows.map Grid.ofRows
private theorem box17503_14_gram2452_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2452_run8 0 0 1 10 (157516641170946) false = box17503_14_gram2452_left := by decide +kernel

private def box17503_14_gram2452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2452_run8 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2452_right : Option (Grid 11) := box17503_14_gram2452_rightRows.map Grid.ofRows
private theorem box17503_14_gram2452_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2452_run8 0 0 1 10 (157516641170946) true = box17503_14_gram2452_right := by decide +kernel

private def box17503_14_gram2453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2452_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a093a890a8a94354a14381a251215053a851a850a851a484a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2453_run0 : Option (Grid 11) := box17503_14_gram2453_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2453_run0_eq : (box17503_14_gram2452_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a093a890a8a94354a14381a251215053a851a850a851a484a154a140a1a381a081)) = box17503_14_gram2453_run0 := by decide +kernel

private def box17503_14_gram2453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2453_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a093a890a8a94354a14381a251215053a8))).map Grid.toRows)
private def box17503_14_gram2453_run8 : Option (Grid 11) := box17503_14_gram2453_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2453_run8_eq : (box17503_14_gram2453_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a093a890a8a94354a14381a251215053a8)) = box17503_14_gram2453_run8 := by decide +kernel

private def box17503_14_gram2453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2453_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a0))).map Grid.toRows)
private def box17503_14_gram2453_run16 : Option (Grid 11) := box17503_14_gram2453_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2453_run16_eq : (box17503_14_gram2453_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a0)) = box17503_14_gram2453_run16 := by decide +kernel

private def box17503_14_gram2453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2453_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a1))).map Grid.toRows)
private def box17503_14_gram2453_run24 : Option (Grid 11) := box17503_14_gram2453_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2453_run24_eq : (box17503_14_gram2453_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a1)) = box17503_14_gram2453_run24 := by decide +kernel

private def box17503_14_gram2453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2453_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980))).map Grid.toRows)
private def box17503_14_gram2453_run32 : Option (Grid 11) := box17503_14_gram2453_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2453_run32_eq : (box17503_14_gram2453_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980)) = box17503_14_gram2453_run32 := by decide +kernel

private def box17503_14_gram2453_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2453_run32.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a09840989285))).map Grid.toRows)
private def box17503_14_gram2453_run40 : Option (Grid 11) := box17503_14_gram2453_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2453_run40_eq : (box17503_14_gram2453_run32.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180913095a893a850a8a09840989285)) = box17503_14_gram2453_run40 := by decide +kernel

private def box17503_14_gram2453_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2453_run40.bind (run row17503Orientation.signs 5 0x905290a150a1a041a980))).map Grid.toRows)
private def box17503_14_gram2453_run48 : Option (Grid 11) := box17503_14_gram2453_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2453_run48_eq : (box17503_14_gram2453_run40.bind (run row17503Orientation.signs 5 0x905290a150a1a041a980)) = box17503_14_gram2453_run48 := by decide +kernel

private theorem box17503_14_gram2453_run : box17503_14_gram2452_left.bind (run row17503Orientation.signs 53 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a093a890a8a94354a14381a251215053a851a850a851a484a154a140a1a381a081) = box17503_14_gram2453_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a093a890a8a94354a14381a251215053a851a850a851a484a154a140a1a381a081 box17503_14_gram2453_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a093a890a8a94354a14381a251215053a8 box17503_14_gram2453_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a0 box17503_14_gram2453_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a1 box17503_14_gram2453_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980 box17503_14_gram2453_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x905290a150a1a041a9809180913095a893a850a8a09840989285 box17503_14_gram2453_run40_eq (box17503_14_gram2453_run48_eq))))))

def box17503_14_gram2453 : Tree 11 := .close 53 0x905290a150a1a041a9809180913095a893a850a8a098409892859184a94395439052438182a08490a980a2859285905282a0a2859285954354a182a0a28551a454a182a0a28551a482a093a890a8a94354a14381a251215053a851a850a851a484a154a140a1a381a081
private theorem box17503_14_gram2453_checked : box17503_14_gram2453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2452_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2453_run (by decide +kernel)

private def box17503_14_gram2454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2452_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849040989285905295a890a89285a943954354a1438182a093a853a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2454_run0 : Option (Grid 11) := box17503_14_gram2454_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2454_run0_eq : (box17503_14_gram2452_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849040989285905295a890a89285a943954354a1438182a093a853a850a8a94384a140a1a381a081a251)) = box17503_14_gram2454_run0 := by decide +kernel

private def box17503_14_gram2454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2454_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849040989285905295a890a89285a943954354a1438182a093a8))).map Grid.toRows)
private def box17503_14_gram2454_run8 : Option (Grid 11) := box17503_14_gram2454_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2454_run8_eq : (box17503_14_gram2454_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849040989285905295a890a89285a943954354a1438182a093a8)) = box17503_14_gram2454_run8 := by decide +kernel

private def box17503_14_gram2454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2454_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849040989285905295a8))).map Grid.toRows)
private def box17503_14_gram2454_run16 : Option (Grid 11) := box17503_14_gram2454_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2454_run16_eq : (box17503_14_gram2454_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849040989285905295a8)) = box17503_14_gram2454_run16 := by decide +kernel

private def box17503_14_gram2454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2454_run16.bind (run row17503Orientation.signs 2 0x90849052))).map Grid.toRows)
private def box17503_14_gram2454_run24 : Option (Grid 11) := box17503_14_gram2454_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2454_run24_eq : (box17503_14_gram2454_run16.bind (run row17503Orientation.signs 2 0x90849052)) = box17503_14_gram2454_run24 := by decide +kernel

private theorem box17503_14_gram2454_run : box17503_14_gram2452_right.bind (run row17503Orientation.signs 26 0x9084905250a140a1a041849040989285905295a890a89285a943954354a1438182a093a853a850a8a94384a140a1a381a081a251) = box17503_14_gram2454_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9084905250a140a1a041849040989285905295a890a89285a943954354a1438182a093a853a850a8a94384a140a1a381a081a251 box17503_14_gram2454_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9084905250a140a1a041849040989285905295a890a89285a943954354a1438182a093a8 box17503_14_gram2454_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9084905250a140a1a041849040989285905295a8 box17503_14_gram2454_run16_eq (box17503_14_gram2454_run24_eq)))

def box17503_14_gram2454 : Tree 11 := .close 26 0x9084905250a140a1a041849040989285905295a890a89285a943954354a1438182a093a853a850a8a94384a140a1a381a081a251
private theorem box17503_14_gram2454_checked : box17503_14_gram2454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2452_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2454_run (by decide +kernel)

def box17503_14_gram2452 : Tree 11 := .split 11 0x51a454a193814381a94191a851a891a484a150818031 1 10 (157516641170946) box17503_14_gram2453 box17503_14_gram2454
private theorem box17503_14_gram2452_checked : box17503_14_gram2452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2448_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2452_run box17503_14_gram2452_left_eq box17503_14_gram2452_right_eq box17503_14_gram2453_checked box17503_14_gram2454_checked

def box17503_14_gram2448 : Tree 11 := .split 4 0x51a4904195a840a1 1 8 (164730420639040) box17503_14_gram2449 box17503_14_gram2452
private theorem box17503_14_gram2448_checked : box17503_14_gram2448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2442_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2448_run box17503_14_gram2448_left_eq box17503_14_gram2448_right_eq box17503_14_gram2449_checked box17503_14_gram2452_checked

def box17503_14_gram2442 : Tree 11 := .split 2 0x84a554a1 8 10 (-40397740279893) box17503_14_gram2443 box17503_14_gram2448
private theorem box17503_14_gram2442_checked : box17503_14_gram2442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2441_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2442_run box17503_14_gram2442_left_eq box17503_14_gram2442_right_eq box17503_14_gram2443_checked box17503_14_gram2448_checked

private def box17503_14_gram2455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2441_right.bind (run row17503Orientation.signs 8 0x84a591a454a1a94191a891a451a454a1))).map Grid.toRows)
private def box17503_14_gram2455_run0 : Option (Grid 11) := box17503_14_gram2455_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2455_run0_eq : (box17503_14_gram2441_right.bind (run row17503Orientation.signs 8 0x84a591a454a1a94191a891a451a454a1)) = box17503_14_gram2455_run0 := by decide +kernel

private theorem box17503_14_gram2455_run : box17503_14_gram2441_right.bind (run row17503Orientation.signs 8 0x84a591a454a1a94191a891a451a454a1) = box17503_14_gram2455_run0 :=
  box17503_14_gram2455_run0_eq

private def box17503_14_gram2455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2455_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2455_left : Option (Grid 11) := box17503_14_gram2455_leftRows.map Grid.ofRows
private theorem box17503_14_gram2455_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2455_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2455_left := by decide +kernel

private def box17503_14_gram2455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2455_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2455_right : Option (Grid 11) := box17503_14_gram2455_rightRows.map Grid.ofRows
private theorem box17503_14_gram2455_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2455_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2455_right := by decide +kernel

private def box17503_14_gram2456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2455_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a941903151a454a19381a37191a851a884a1))).map Grid.toRows)
private def box17503_14_gram2456_run0 : Option (Grid 11) := box17503_14_gram2456_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2456_run0_eq : (box17503_14_gram2455_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a941903151a454a19381a37191a851a884a1)) = box17503_14_gram2456_run0 := by decide +kernel

private def box17503_14_gram2456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2456_run0.bind (run row17503Orientation.signs 4 0x93a851a454a1a941))).map Grid.toRows)
private def box17503_14_gram2456_run8 : Option (Grid 11) := box17503_14_gram2456_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2456_run8_eq : (box17503_14_gram2456_run0.bind (run row17503Orientation.signs 4 0x93a851a454a1a941)) = box17503_14_gram2456_run8 := by decide +kernel

private theorem box17503_14_gram2456_run : box17503_14_gram2455_left.bind (run row17503Orientation.signs 12 0x93a851a454a1a941903151a454a19381a37191a851a884a1) = box17503_14_gram2456_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a851a454a1a941903151a454a19381a37191a851a884a1 box17503_14_gram2456_run0_eq (box17503_14_gram2456_run8_eq)

private def box17503_14_gram2456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2456_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2456_left : Option (Grid 11) := box17503_14_gram2456_leftRows.map Grid.ofRows
private theorem box17503_14_gram2456_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2456_run8 0 0 1 8 (164730420639040) false = box17503_14_gram2456_left := by decide +kernel

private def box17503_14_gram2456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2456_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2456_right : Option (Grid 11) := box17503_14_gram2456_rightRows.map Grid.ofRows
private theorem box17503_14_gram2456_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2456_run8 0 0 1 8 (164730420639040) true = box17503_14_gram2456_right := by decide +kernel

private def box17503_14_gram2457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2456_left.bind (run row17503Orientation.signs 8 0x928582a095a893a8a94395434381a25193a853a851a8a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2457_run0 : Option (Grid 11) := box17503_14_gram2457_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2457_run0_eq : (box17503_14_gram2456_left.bind (run row17503Orientation.signs 8 0x928582a095a893a8a94395434381a25193a853a851a8a94384a150a1a3814381a0818031)) = box17503_14_gram2457_run0 := by decide +kernel

private def box17503_14_gram2457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2457_run0.bind (run row17503Orientation.signs 8 0x928582a095a893a8a94395434381a25193a853a8))).map Grid.toRows)
private def box17503_14_gram2457_run8 : Option (Grid 11) := box17503_14_gram2457_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2457_run8_eq : (box17503_14_gram2457_run0.bind (run row17503Orientation.signs 8 0x928582a095a893a8a94395434381a25193a853a8)) = box17503_14_gram2457_run8 := by decide +kernel

private def box17503_14_gram2457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2457_run8.bind (run row17503Orientation.signs 2 0x928582a0))).map Grid.toRows)
private def box17503_14_gram2457_run16 : Option (Grid 11) := box17503_14_gram2457_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2457_run16_eq : (box17503_14_gram2457_run8.bind (run row17503Orientation.signs 2 0x928582a0)) = box17503_14_gram2457_run16 := by decide +kernel

private theorem box17503_14_gram2457_run : box17503_14_gram2456_left.bind (run row17503Orientation.signs 18 0x928582a095a893a8a94395434381a25193a853a851a8a94384a150a1a3814381a0818031) = box17503_14_gram2457_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x928582a095a893a8a94395434381a25193a853a851a8a94384a150a1a3814381a0818031 box17503_14_gram2457_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x928582a095a893a8a94395434381a25193a853a8 box17503_14_gram2457_run8_eq (box17503_14_gram2457_run16_eq))

private def box17503_14_gram2457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2457_run16 0 0 1 10 (169844946527899) false).map Grid.toRows)
private def box17503_14_gram2457_left : Option (Grid 11) := box17503_14_gram2457_leftRows.map Grid.ofRows
private theorem box17503_14_gram2457_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2457_run16 0 0 1 10 (169844946527899) false = box17503_14_gram2457_left := by decide +kernel

private def box17503_14_gram2457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2457_run16 0 0 1 10 (169844946527899) true).map Grid.toRows)
private def box17503_14_gram2457_right : Option (Grid 11) := box17503_14_gram2457_rightRows.map Grid.ofRows
private theorem box17503_14_gram2457_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2457_run16 0 0 1 10 (169844946527899) true = box17503_14_gram2457_right := by decide +kernel

private def box17503_14_gram2458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2457_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a28592859184a943438182a08490a285905282a095a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2458_run0 : Option (Grid 11) := box17503_14_gram2458_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2458_run0_eq : (box17503_14_gram2457_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a28592859184a943438182a08490a285905282a095a850a8a94384a140a1a381a081a251)) = box17503_14_gram2458_run0 := by decide +kernel

private def box17503_14_gram2458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2458_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a28592859184a943438182a08490a285905282a0))).map Grid.toRows)
private def box17503_14_gram2458_run8 : Option (Grid 11) := box17503_14_gram2458_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2458_run8_eq : (box17503_14_gram2458_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a28592859184a943438182a08490a285905282a0)) = box17503_14_gram2458_run8 := by decide +kernel

private def box17503_14_gram2458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2458_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a298a2859285))).map Grid.toRows)
private def box17503_14_gram2458_run16 : Option (Grid 11) := box17503_14_gram2458_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2458_run16_eq : (box17503_14_gram2458_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a298a2859285)) = box17503_14_gram2458_run16 := by decide +kernel

private theorem box17503_14_gram2458_run : box17503_14_gram2457_left.bind (run row17503Orientation.signs 23 0x312032a921a993a8a298a28592859184a943438182a08490a285905282a095a850a8a94384a140a1a381a081a251) = box17503_14_gram2458_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a993a8a298a28592859184a943438182a08490a285905282a095a850a8a94384a140a1a381a081a251 box17503_14_gram2458_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a8a298a28592859184a943438182a08490a285905282a0 box17503_14_gram2458_run8_eq (box17503_14_gram2458_run16_eq))

def box17503_14_gram2458 : Tree 11 := .close 23 0x312032a921a993a8a298a28592859184a943438182a08490a285905282a095a850a8a94384a140a1a381a081a251
private theorem box17503_14_gram2458_checked : box17503_14_gram2458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2457_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2458_run (by decide +kernel)

private def box17503_14_gram2459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2457_right.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381a251503182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2459_run0 : Option (Grid 11) := box17503_14_gram2459_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2459_run0_eq : (box17503_14_gram2457_right.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381a251503182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081)) = box17503_14_gram2459_run0 := by decide +kernel

private def box17503_14_gram2459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2459_run0.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381a251503182a0215095a893a853a851a8))).map Grid.toRows)
private def box17503_14_gram2459_run8 : Option (Grid 11) := box17503_14_gram2459_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2459_run8_eq : (box17503_14_gram2459_run0.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381a251503182a0215095a893a853a851a8)) = box17503_14_gram2459_run8 := by decide +kernel

private def box17503_14_gram2459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2459_run8.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381))).map Grid.toRows)
private def box17503_14_gram2459_run16 : Option (Grid 11) := box17503_14_gram2459_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2459_run16_eq : (box17503_14_gram2459_run8.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381)) = box17503_14_gram2459_run16 := by decide +kernel

private def box17503_14_gram2459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2459_run16.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a084909180))).map Grid.toRows)
private def box17503_14_gram2459_run24 : Option (Grid 11) := box17503_14_gram2459_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2459_run24_eq : (box17503_14_gram2459_run16.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a084909180)) = box17503_14_gram2459_run24 := by decide +kernel

private def box17503_14_gram2459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2459_run24.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285))).map Grid.toRows)
private def box17503_14_gram2459_run32 : Option (Grid 11) := box17503_14_gram2459_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2459_run32_eq : (box17503_14_gram2459_run24.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285)) = box17503_14_gram2459_run32 := by decide +kernel

private def box17503_14_gram2459_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2459_run32.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a28091803210))).map Grid.toRows)
private def box17503_14_gram2459_run40 : Option (Grid 11) := box17503_14_gram2459_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2459_run40_eq : (box17503_14_gram2459_run32.bind (run row17503Orientation.signs 8 0x953292a1a941a92192a021a0a2903290a28091803210)) = box17503_14_gram2459_run40 := by decide +kernel

private def box17503_14_gram2459_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2459_run40.bind (run row17503Orientation.signs 3 0x953292a1a941))).map Grid.toRows)
private def box17503_14_gram2459_run48 : Option (Grid 11) := box17503_14_gram2459_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2459_run48_eq : (box17503_14_gram2459_run40.bind (run row17503Orientation.signs 3 0x953292a1a941)) = box17503_14_gram2459_run48 := by decide +kernel

private theorem box17503_14_gram2459_run : box17503_14_gram2457_right.bind (run row17503Orientation.signs 51 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381a251503182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081) = box17503_14_gram2459_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381a251503182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081 box17503_14_gram2459_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381a251503182a0215095a893a853a851a8 box17503_14_gram2459_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381 box17503_14_gram2459_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a084909180 box17503_14_gram2459_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285 box17503_14_gram2459_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x953292a1a941a92192a021a0a2903290a28091803210 box17503_14_gram2459_run40_eq (box17503_14_gram2459_run48_eq))))))

def box17503_14_gram2459 : Tree 11 := .close 51 0x953292a1a941a92192a021a0a2903290a2809180321032a993a890a8a2982198a0988295a285928591a4a9439052438182a08490918095a89285a94390435043905254a14381a251503182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_14_gram2459_checked : box17503_14_gram2459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2457_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2459_run (by decide +kernel)

def box17503_14_gram2457 : Tree 11 := .split 18 0x928582a095a893a8a94395434381a25193a853a851a8a94384a150a1a3814381a0818031 1 10 (169844946527899) box17503_14_gram2458 box17503_14_gram2459
private theorem box17503_14_gram2457_checked : box17503_14_gram2457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2456_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2457_run box17503_14_gram2457_left_eq box17503_14_gram2457_right_eq box17503_14_gram2458_checked box17503_14_gram2459_checked

private def box17503_14_gram2460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2456_right.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a140a14381503193a853a891a851a850a8a083a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_14_gram2460_run0 : Option (Grid 11) := box17503_14_gram2460_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run0_eq : (box17503_14_gram2456_right.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a140a14381503193a853a891a851a850a8a083a94384a1a3814381a08150818031)) = box17503_14_gram2460_run0 := by decide +kernel

private def box17503_14_gram2460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run0.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a140a14381503193a853a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram2460_run8 : Option (Grid 11) := box17503_14_gram2460_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run8_eq : (box17503_14_gram2460_run0.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a140a14381503193a853a891a851a850a8)) = box17503_14_gram2460_run8 := by decide +kernel

private def box17503_14_gram2460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run8.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a1))).map Grid.toRows)
private def box17503_14_gram2460_run16 : Option (Grid 11) := box17503_14_gram2460_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run16_eq : (box17503_14_gram2460_run8.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a1)) = box17503_14_gram2460_run16 := by decide +kernel

private def box17503_14_gram2460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run16.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a251))).map Grid.toRows)
private def box17503_14_gram2460_run24 : Option (Grid 11) := box17503_14_gram2460_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run24_eq : (box17503_14_gram2460_run16.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a251)) = box17503_14_gram2460_run24 := by decide +kernel

private def box17503_14_gram2460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run24.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a8))).map Grid.toRows)
private def box17503_14_gram2460_run32 : Option (Grid 11) := box17503_14_gram2460_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run32_eq : (box17503_14_gram2460_run24.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a8)) = box17503_14_gram2460_run32 := by decide +kernel

private def box17503_14_gram2460_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run32.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4))).map Grid.toRows)
private def box17503_14_gram2460_run40 : Option (Grid 11) := box17503_14_gram2460_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run40_eq : (box17503_14_gram2460_run32.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4)) = box17503_14_gram2460_run40 := by decide +kernel

private def box17503_14_gram2460_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run40.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a0))).map Grid.toRows)
private def box17503_14_gram2460_run48 : Option (Grid 11) := box17503_14_gram2460_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run48_eq : (box17503_14_gram2460_run40.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a0)) = box17503_14_gram2460_run48 := by decide +kernel

private def box17503_14_gram2460_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run48.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a285))).map Grid.toRows)
private def box17503_14_gram2460_run56 : Option (Grid 11) := box17503_14_gram2460_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run56_eq : (box17503_14_gram2460_run48.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a285)) = box17503_14_gram2460_run56 := by decide +kernel

private def box17503_14_gram2460_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run56.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a9439052))).map Grid.toRows)
private def box17503_14_gram2460_run64 : Option (Grid 11) := box17503_14_gram2460_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run64_eq : (box17503_14_gram2460_run56.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a9439052)) = box17503_14_gram2460_run64 := by decide +kernel

private def box17503_14_gram2460_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run64.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a0))).map Grid.toRows)
private def box17503_14_gram2460_run72 : Option (Grid 11) := box17503_14_gram2460_run72Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run72_eq : (box17503_14_gram2460_run64.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a0)) = box17503_14_gram2460_run72 := by decide +kernel

private def box17503_14_gram2460_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run72.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285))).map Grid.toRows)
private def box17503_14_gram2460_run80 : Option (Grid 11) := box17503_14_gram2460_run80Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run80_eq : (box17503_14_gram2460_run72.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285)) = box17503_14_gram2460_run80 := by decide +kernel

private def box17503_14_gram2460_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run80.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310))).map Grid.toRows)
private def box17503_14_gram2460_run88 : Option (Grid 11) := box17503_14_gram2460_run88Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run88_eq : (box17503_14_gram2460_run80.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310)) = box17503_14_gram2460_run88 := by decide +kernel

private def box17503_14_gram2460_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run88.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381))).map Grid.toRows)
private def box17503_14_gram2460_run96 : Option (Grid 11) := box17503_14_gram2460_run96Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run96_eq : (box17503_14_gram2460_run88.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381)) = box17503_14_gram2460_run96 := by decide +kernel

private def box17503_14_gram2460_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run96.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8))).map Grid.toRows)
private def box17503_14_gram2460_run104 : Option (Grid 11) := box17503_14_gram2460_run104Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run104_eq : (box17503_14_gram2460_run96.bind (run row17503Orientation.signs 8 0xa94393a2a392a9323290a2803240a31093a832a8)) = box17503_14_gram2460_run104 := by decide +kernel

private def box17503_14_gram2460_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2460_run104.bind (run row17503Orientation.signs 2 0xa94393a2))).map Grid.toRows)
private def box17503_14_gram2460_run112 : Option (Grid 11) := box17503_14_gram2460_run112Rows.map Grid.ofRows
private theorem box17503_14_gram2460_run112_eq : (box17503_14_gram2460_run104.bind (run row17503Orientation.signs 2 0xa94393a2)) = box17503_14_gram2460_run112 := by decide +kernel

private theorem box17503_14_gram2460_run : box17503_14_gram2456_right.bind (run row17503Orientation.signs 114 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a140a14381503193a853a891a851a850a8a083a94384a1a3814381a08150818031) = box17503_14_gram2460_run112 :=
  run_from_eq row17503Orientation.signs 8 106 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a140a14381503193a853a891a851a850a8a083a94384a1a3814381a08150818031 box17503_14_gram2460_run0_eq (run_from_eq row17503Orientation.signs 8 98 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a140a14381503193a853a891a851a850a8 box17503_14_gram2460_run8_eq (run_from_eq row17503Orientation.signs 8 90 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a1 box17503_14_gram2460_run16_eq (run_from_eq row17503Orientation.signs 8 82 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a251 box17503_14_gram2460_run24_eq (run_from_eq row17503Orientation.signs 8 74 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a8 box17503_14_gram2460_run32_eq (run_from_eq row17503Orientation.signs 8 66 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4 box17503_14_gram2460_run40_eq (run_from_eq row17503Orientation.signs 8 58 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a0 box17503_14_gram2460_run48_eq (run_from_eq row17503Orientation.signs 8 50 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a285 box17503_14_gram2460_run56_eq (run_from_eq row17503Orientation.signs 8 42 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a9439052 box17503_14_gram2460_run64_eq (run_from_eq row17503Orientation.signs 8 34 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a0 box17503_14_gram2460_run72_eq (run_from_eq row17503Orientation.signs 8 26 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285 box17503_14_gram2460_run80_eq (run_from_eq row17503Orientation.signs 8 18 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310 box17503_14_gram2460_run88_eq (run_from_eq row17503Orientation.signs 8 10 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381 box17503_14_gram2460_run96_eq (run_from_eq row17503Orientation.signs 8 2 0xa94393a2a392a9323290a2803240a31093a832a8 box17503_14_gram2460_run104_eq (box17503_14_gram2460_run112_eq))))))))))))))

def box17503_14_gram2460 : Tree 11 := .close 114 0xa94393a2a392a9323290a2803240a31093a832a8a098429682959285a293a94390524381a2519031503182a0849091802150a310321064a995a893a85198a0985098a285928591a4a943504390524381903182a08490918095a8509882959285a94390524381a25182a08490215095a85098a2859285a94390524381a2519031503182a084909180215050988295a285928551a4905254a1a25190315031215095a892a882a5829591a451a492a3a94354a1a2515031215095a893a851a4a943954354a140a14381503193a853a891a851a850a8a083a94384a1a3814381a08150818031
private theorem box17503_14_gram2460_checked : box17503_14_gram2460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2456_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2460_run (by decide +kernel)

def box17503_14_gram2456 : Tree 11 := .split 12 0x93a851a454a1a941903151a454a19381a37191a851a884a1 1 8 (164730420639040) box17503_14_gram2457 box17503_14_gram2460
private theorem box17503_14_gram2456_checked : box17503_14_gram2456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2455_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2456_run box17503_14_gram2456_left_eq box17503_14_gram2456_right_eq box17503_14_gram2457_checked box17503_14_gram2460_checked

private def box17503_14_gram2461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2455_right.bind (run row17503Orientation.signs 8 0x903193a851a454a1a94191a451a454a1a94191a451a454a19381a94195a891a851a884a1a381))).map Grid.toRows)
private def box17503_14_gram2461_run0 : Option (Grid 11) := box17503_14_gram2461_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2461_run0_eq : (box17503_14_gram2455_right.bind (run row17503Orientation.signs 8 0x903193a851a454a1a94191a451a454a1a94191a451a454a19381a94195a891a851a884a1a381)) = box17503_14_gram2461_run0 := by decide +kernel

private def box17503_14_gram2461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2461_run0.bind (run row17503Orientation.signs 8 0x903193a851a454a1a94191a451a454a1a94191a451a4))).map Grid.toRows)
private def box17503_14_gram2461_run8 : Option (Grid 11) := box17503_14_gram2461_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2461_run8_eq : (box17503_14_gram2461_run0.bind (run row17503Orientation.signs 8 0x903193a851a454a1a94191a451a454a1a94191a451a4)) = box17503_14_gram2461_run8 := by decide +kernel

private def box17503_14_gram2461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2461_run8.bind (run row17503Orientation.signs 3 0x903193a851a4))).map Grid.toRows)
private def box17503_14_gram2461_run16 : Option (Grid 11) := box17503_14_gram2461_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2461_run16_eq : (box17503_14_gram2461_run8.bind (run row17503Orientation.signs 3 0x903193a851a4)) = box17503_14_gram2461_run16 := by decide +kernel

private theorem box17503_14_gram2461_run : box17503_14_gram2455_right.bind (run row17503Orientation.signs 19 0x903193a851a454a1a94191a451a454a1a94191a451a454a19381a94195a891a851a884a1a381) = box17503_14_gram2461_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x903193a851a454a1a94191a451a454a1a94191a451a454a19381a94195a891a851a884a1a381 box17503_14_gram2461_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x903193a851a454a1a94191a451a454a1a94191a451a4 box17503_14_gram2461_run8_eq (box17503_14_gram2461_run16_eq))

private def box17503_14_gram2461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2461_run16 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2461_left : Option (Grid 11) := box17503_14_gram2461_leftRows.map Grid.ofRows
private theorem box17503_14_gram2461_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2461_run16 0 0 1 8 (164730420639040) false = box17503_14_gram2461_left := by decide +kernel

private def box17503_14_gram2461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2461_run16 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2461_right : Option (Grid 11) := box17503_14_gram2461_rightRows.map Grid.ofRows
private theorem box17503_14_gram2461_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2461_run16 0 0 1 8 (164730420639040) true = box17503_14_gram2461_right := by decide +kernel

private def box17503_14_gram2462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2461_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a28582a0a28582a093a8a285a94382a093814381a25153a884a1a381a08150818031))).map Grid.toRows)
private def box17503_14_gram2462_run0 : Option (Grid 11) := box17503_14_gram2462_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2462_run0_eq : (box17503_14_gram2461_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a28582a0a28582a093a8a285a94382a093814381a25153a884a1a381a08150818031)) = box17503_14_gram2462_run0 := by decide +kernel

private def box17503_14_gram2462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2462_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a28582a0a28582a093a8a285a94382a09381))).map Grid.toRows)
private def box17503_14_gram2462_run8 : Option (Grid 11) := box17503_14_gram2462_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2462_run8_eq : (box17503_14_gram2462_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a28582a0a28582a093a8a285a94382a09381)) = box17503_14_gram2462_run8 := by decide +kernel

private def box17503_14_gram2462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2462_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2462_run16 : Option (Grid 11) := box17503_14_gram2462_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2462_run16_eq : (box17503_14_gram2462_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a285)) = box17503_14_gram2462_run16 := by decide +kernel

private def box17503_14_gram2462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2462_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0))).map Grid.toRows)
private def box17503_14_gram2462_run24 : Option (Grid 11) := box17503_14_gram2462_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2462_run24_eq : (box17503_14_gram2462_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0)) = box17503_14_gram2462_run24 := by decide +kernel

private def box17503_14_gram2462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2462_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2462_run32 : Option (Grid 11) := box17503_14_gram2462_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2462_run32_eq : (box17503_14_gram2462_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2462_run32 := by decide +kernel

private theorem box17503_14_gram2462_run : box17503_14_gram2461_left.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a28582a0a28582a093a8a285a94382a093814381a25153a884a1a381a08150818031) = box17503_14_gram2462_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a28582a0a28582a093a8a285a94382a093814381a25153a884a1a381a08150818031 box17503_14_gram2462_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a28582a0a28582a093a8a285a94382a09381 box17503_14_gram2462_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a285 box17503_14_gram2462_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a285928582a0 box17503_14_gram2462_run24_eq (box17503_14_gram2462_run32_eq))))

private def box17503_14_gram2462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2462_run32 0 0 1 10 (169844946527899) false).map Grid.toRows)
private def box17503_14_gram2462_left : Option (Grid 11) := box17503_14_gram2462_leftRows.map Grid.ofRows
private theorem box17503_14_gram2462_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2462_run32 0 0 1 10 (169844946527899) false = box17503_14_gram2462_left := by decide +kernel

private def box17503_14_gram2462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2462_run32 0 0 1 10 (169844946527899) true).map Grid.toRows)
private def box17503_14_gram2462_right : Option (Grid 11) := box17503_14_gram2462_rightRows.map Grid.ofRows
private theorem box17503_14_gram2462_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2462_run32 0 0 1 10 (169844946527899) true = box17503_14_gram2462_right := by decide +kernel

private def box17503_14_gram2463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2462_left.bind (run row17503Orientation.signs 8 0x80944093905293a89285a943954354a1438182a051a850a851a484a154a140a1a081))).map Grid.toRows)
private def box17503_14_gram2463_run0 : Option (Grid 11) := box17503_14_gram2463_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2463_run0_eq : (box17503_14_gram2462_left.bind (run row17503Orientation.signs 8 0x80944093905293a89285a943954354a1438182a051a850a851a484a154a140a1a081)) = box17503_14_gram2463_run0 := by decide +kernel

private def box17503_14_gram2463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2463_run0.bind (run row17503Orientation.signs 8 0x80944093905293a89285a943954354a14381))).map Grid.toRows)
private def box17503_14_gram2463_run8 : Option (Grid 11) := box17503_14_gram2463_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2463_run8_eq : (box17503_14_gram2463_run0.bind (run row17503Orientation.signs 8 0x80944093905293a89285a943954354a14381)) = box17503_14_gram2463_run8 := by decide +kernel

private def box17503_14_gram2463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2463_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram2463_run16 : Option (Grid 11) := box17503_14_gram2463_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2463_run16_eq : (box17503_14_gram2463_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram2463_run16 := by decide +kernel

private theorem box17503_14_gram2463_run : box17503_14_gram2462_left.bind (run row17503Orientation.signs 17 0x80944093905293a89285a943954354a1438182a051a850a851a484a154a140a1a081) = box17503_14_gram2463_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80944093905293a89285a943954354a1438182a051a850a851a484a154a140a1a081 box17503_14_gram2463_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905293a89285a943954354a14381 box17503_14_gram2463_run8_eq (box17503_14_gram2463_run16_eq))

def box17503_14_gram2463 : Tree 11 := .close 17 0x80944093905293a89285a943954354a1438182a051a850a851a484a154a140a1a081
private theorem box17503_14_gram2463_checked : box17503_14_gram2463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2462_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2463_run (by decide +kernel)

private def box17503_14_gram2464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2462_right.bind (run row17503Orientation.signs 8 0x9043905250a140a1a041431093a840989285a9439543905254a1438182a053a892a850a851a4a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2464_run0 : Option (Grid 11) := box17503_14_gram2464_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2464_run0_eq : (box17503_14_gram2462_right.bind (run row17503Orientation.signs 8 0x9043905250a140a1a041431093a840989285a9439543905254a1438182a053a892a850a851a4a943954384a154a140a1a381a081)) = box17503_14_gram2464_run0 := by decide +kernel

private def box17503_14_gram2464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2464_run0.bind (run row17503Orientation.signs 8 0x9043905250a140a1a041431093a840989285a9439543905254a1438182a053a892a850a8))).map Grid.toRows)
private def box17503_14_gram2464_run8 : Option (Grid 11) := box17503_14_gram2464_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2464_run8_eq : (box17503_14_gram2464_run0.bind (run row17503Orientation.signs 8 0x9043905250a140a1a041431093a840989285a9439543905254a1438182a053a892a850a8)) = box17503_14_gram2464_run8 := by decide +kernel

private def box17503_14_gram2464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2464_run8.bind (run row17503Orientation.signs 8 0x9043905250a140a1a041431093a840989285a943))).map Grid.toRows)
private def box17503_14_gram2464_run16 : Option (Grid 11) := box17503_14_gram2464_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2464_run16_eq : (box17503_14_gram2464_run8.bind (run row17503Orientation.signs 8 0x9043905250a140a1a041431093a840989285a943)) = box17503_14_gram2464_run16 := by decide +kernel

private def box17503_14_gram2464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2464_run16.bind (run row17503Orientation.signs 2 0x90439052))).map Grid.toRows)
private def box17503_14_gram2464_run24 : Option (Grid 11) := box17503_14_gram2464_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2464_run24_eq : (box17503_14_gram2464_run16.bind (run row17503Orientation.signs 2 0x90439052)) = box17503_14_gram2464_run24 := by decide +kernel

private theorem box17503_14_gram2464_run : box17503_14_gram2462_right.bind (run row17503Orientation.signs 26 0x9043905250a140a1a041431093a840989285a9439543905254a1438182a053a892a850a851a4a943954384a154a140a1a381a081) = box17503_14_gram2464_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9043905250a140a1a041431093a840989285a9439543905254a1438182a053a892a850a851a4a943954384a154a140a1a381a081 box17503_14_gram2464_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9043905250a140a1a041431093a840989285a9439543905254a1438182a053a892a850a8 box17503_14_gram2464_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9043905250a140a1a041431093a840989285a943 box17503_14_gram2464_run16_eq (box17503_14_gram2464_run24_eq)))

def box17503_14_gram2464 : Tree 11 := .close 26 0x9043905250a140a1a041431093a840989285a9439543905254a1438182a053a892a850a851a4a943954384a154a140a1a381a081
private theorem box17503_14_gram2464_checked : box17503_14_gram2464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2462_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2464_run (by decide +kernel)

def box17503_14_gram2462 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285954382a0a28582a0a28582a0a28582a093a8a285a94382a093814381a25153a884a1a381a08150818031 1 10 (169844946527899) box17503_14_gram2463 box17503_14_gram2464
private theorem box17503_14_gram2462_checked : box17503_14_gram2462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2461_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2462_run box17503_14_gram2462_left_eq box17503_14_gram2462_right_eq box17503_14_gram2463_checked box17503_14_gram2464_checked

private def box17503_14_gram2465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2461_right.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a943954354a14381a25193a853a851a850a8a94384a140a1a981a3814381a08150818031))).map Grid.toRows)
private def box17503_14_gram2465_run0 : Option (Grid 11) := box17503_14_gram2465_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run0_eq : (box17503_14_gram2461_right.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a943954354a14381a25193a853a851a850a8a94384a140a1a981a3814381a08150818031)) = box17503_14_gram2465_run0 := by decide +kernel

private def box17503_14_gram2465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a943954354a14381a25193a853a851a850a8a943))).map Grid.toRows)
private def box17503_14_gram2465_run8 : Option (Grid 11) := box17503_14_gram2465_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run8_eq : (box17503_14_gram2465_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a943954354a14381a25193a853a851a850a8a943)) = box17503_14_gram2465_run8 := by decide +kernel

private def box17503_14_gram2465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a9439543))).map Grid.toRows)
private def box17503_14_gram2465_run16 : Option (Grid 11) := box17503_14_gram2465_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run16_eq : (box17503_14_gram2465_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a9439543)) = box17503_14_gram2465_run16 := by decide +kernel

private def box17503_14_gram2465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a943))).map Grid.toRows)
private def box17503_14_gram2465_run24 : Option (Grid 11) := box17503_14_gram2465_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run24_eq : (box17503_14_gram2465_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a943)) = box17503_14_gram2465_run24 := by decide +kernel

private def box17503_14_gram2465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a490439052))).map Grid.toRows)
private def box17503_14_gram2465_run32 : Option (Grid 11) := box17503_14_gram2465_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run32_eq : (box17503_14_gram2465_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a490439052)) = box17503_14_gram2465_run32 := by decide +kernel

private def box17503_14_gram2465_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run32.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a943905243814081))).map Grid.toRows)
private def box17503_14_gram2465_run40 : Option (Grid 11) := box17503_14_gram2465_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run40_eq : (box17503_14_gram2465_run32.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a943905243814081)) = box17503_14_gram2465_run40 := by decide +kernel

private def box17503_14_gram2465_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run40.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a8))).map Grid.toRows)
private def box17503_14_gram2465_run48 : Option (Grid 11) := box17503_14_gram2465_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run48_eq : (box17503_14_gram2465_run40.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a8)) = box17503_14_gram2465_run48 := by decide +kernel

private def box17503_14_gram2465_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run48.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a0985098))).map Grid.toRows)
private def box17503_14_gram2465_run56 : Option (Grid 11) := box17503_14_gram2465_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run56_eq : (box17503_14_gram2465_run48.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a0985098)) = box17503_14_gram2465_run56 := by decide +kernel

private def box17503_14_gram2465_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run56.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490))).map Grid.toRows)
private def box17503_14_gram2465_run64 : Option (Grid 11) := box17503_14_gram2465_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run64_eq : (box17503_14_gram2465_run56.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490)) = box17503_14_gram2465_run64 := by decide +kernel

private def box17503_14_gram2465_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run64.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4))).map Grid.toRows)
private def box17503_14_gram2465_run72 : Option (Grid 11) := box17503_14_gram2465_run72Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run72_eq : (box17503_14_gram2465_run64.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4)) = box17503_14_gram2465_run72 := by decide +kernel

private def box17503_14_gram2465_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run72.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a8))).map Grid.toRows)
private def box17503_14_gram2465_run80 : Option (Grid 11) := box17503_14_gram2465_run80Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run80_eq : (box17503_14_gram2465_run72.bind (run row17503Orientation.signs 8 0x905292a150a1a251a04121a0a980952092a890a8)) = box17503_14_gram2465_run80 := by decide +kernel

private def box17503_14_gram2465_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2465_run80.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_14_gram2465_run88 : Option (Grid 11) := box17503_14_gram2465_run88Rows.map Grid.ofRows
private theorem box17503_14_gram2465_run88_eq : (box17503_14_gram2465_run80.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_14_gram2465_run88 := by decide +kernel

private theorem box17503_14_gram2465_run : box17503_14_gram2461_right.bind (run row17503Orientation.signs 90 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a943954354a14381a25193a853a851a850a8a94384a140a1a981a3814381a08150818031) = box17503_14_gram2465_run88 :=
  run_from_eq row17503Orientation.signs 8 82 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a943954354a14381a25193a853a851a850a8a94384a140a1a981a3814381a08150818031 box17503_14_gram2465_run0_eq (run_from_eq row17503Orientation.signs 8 74 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a943954354a14381a25193a853a851a850a8a943 box17503_14_gram2465_run8_eq (run_from_eq row17503Orientation.signs 8 66 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a9439543 box17503_14_gram2465_run16_eq (run_from_eq row17503Orientation.signs 8 58 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a943 box17503_14_gram2465_run24_eq (run_from_eq row17503Orientation.signs 8 50 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a490439052 box17503_14_gram2465_run32_eq (run_from_eq row17503Orientation.signs 8 42 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a943905243814081 box17503_14_gram2465_run40_eq (run_from_eq row17503Orientation.signs 8 34 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a8 box17503_14_gram2465_run48_eq (run_from_eq row17503Orientation.signs 8 26 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a0985098 box17503_14_gram2465_run56_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490 box17503_14_gram2465_run64_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4 box17503_14_gram2465_run72_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a150a1a251a04121a0a980952092a890a8 box17503_14_gram2465_run80_eq (box17503_14_gram2465_run88_eq)))))))))))

def box17503_14_gram2465 : Tree 11 := .close 90 0x905292a150a1a251a04121a0a980952092a890a850a8a298a098409882a58295928591a4a9435043905240a14381a25182a08490918021509130a31095a893a8a09850989285a94390524381408182a0849095a850a8a098a2859285a9439052438140815031849082a58295928551a49043905254a1a251503195a882a5928551a4a94354a1a25195a893a882a551a4a943954354a14381a25193a853a851a850a8a94384a140a1a981a3814381a08150818031
private theorem box17503_14_gram2465_checked : box17503_14_gram2465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2461_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2465_run (by decide +kernel)

def box17503_14_gram2461 : Tree 11 := .split 19 0x903193a851a454a1a94191a451a454a1a94191a451a454a19381a94195a891a851a884a1a381 1 8 (164730420639040) box17503_14_gram2462 box17503_14_gram2465
private theorem box17503_14_gram2461_checked : box17503_14_gram2461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2455_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2461_run box17503_14_gram2461_left_eq box17503_14_gram2461_right_eq box17503_14_gram2462_checked box17503_14_gram2465_checked

def box17503_14_gram2455 : Tree 11 := .split 8 0x84a591a454a1a94191a891a451a454a1 8 10 (-40397740279893) box17503_14_gram2456 box17503_14_gram2461
private theorem box17503_14_gram2455_checked : box17503_14_gram2455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2441_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2455_run box17503_14_gram2455_left_eq box17503_14_gram2455_right_eq box17503_14_gram2456_checked box17503_14_gram2461_checked

def box17503_14_gram2441 : Tree 11 := .split 2 0x51a451a8 1 10 (163680793849423) box17503_14_gram2442 box17503_14_gram2455
theorem box17503_14_gram2441_checked : box17503_14_gram2441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2440_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2441_run box17503_14_gram2441_left_eq box17503_14_gram2441_right_eq box17503_14_gram2442_checked box17503_14_gram2455_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
