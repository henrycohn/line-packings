module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1127_run : box17503_8_gram1126_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1126_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1126_left

private def box17503_8_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1126_left 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1127_left : Option (Grid 11) := box17503_8_gram1127_leftRows.map Grid.ofRows
private theorem box17503_8_gram1127_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1126_left 0 0 8 10 (-59235188271883) false = box17503_8_gram1127_left := by decide +kernel

private def box17503_8_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1126_left 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1127_right : Option (Grid 11) := box17503_8_gram1127_rightRows.map Grid.ofRows
private theorem box17503_8_gram1127_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1126_left 0 0 8 10 (-59235188271883) true = box17503_8_gram1127_right := by decide +kernel

private def box17503_8_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1127_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_8_gram1128_run0 : Option (Grid 11) := box17503_8_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1128_run0_eq : (box17503_8_gram1127_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_8_gram1128_run0 := by decide +kernel

private theorem box17503_8_gram1128_run : box17503_8_gram1127_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_8_gram1128_run0 :=
  box17503_8_gram1128_run0_eq

private def box17503_8_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1128_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1128_left : Option (Grid 11) := box17503_8_gram1128_leftRows.map Grid.ofRows
private theorem box17503_8_gram1128_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1128_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1128_left := by decide +kernel

private def box17503_8_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1128_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1128_right : Option (Grid 11) := box17503_8_gram1128_rightRows.map Grid.ofRows
private theorem box17503_8_gram1128_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1128_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1128_right := by decide +kernel

private def box17503_8_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1128_left.bind (run row17503Orientation.signs 8 0x928582a095a893a8a285a94382a093a8a285a94382a093a8954354a14381a25153a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1129_run0 : Option (Grid 11) := box17503_8_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1129_run0_eq : (box17503_8_gram1128_left.bind (run row17503Orientation.signs 8 0x928582a095a893a8a285a94382a093a8a285a94382a093a8954354a14381a25153a851a884a1a381a0818031)) = box17503_8_gram1129_run0 := by decide +kernel

private def box17503_8_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1129_run0.bind (run row17503Orientation.signs 8 0x928582a095a893a8a285a94382a093a8a285a94382a093a8954354a1))).map Grid.toRows)
private def box17503_8_gram1129_run8 : Option (Grid 11) := box17503_8_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1129_run8_eq : (box17503_8_gram1129_run0.bind (run row17503Orientation.signs 8 0x928582a095a893a8a285a94382a093a8a285a94382a093a8954354a1)) = box17503_8_gram1129_run8 := by decide +kernel

private def box17503_8_gram1129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1129_run8.bind (run row17503Orientation.signs 6 0x928582a095a893a8a285a943))).map Grid.toRows)
private def box17503_8_gram1129_run16 : Option (Grid 11) := box17503_8_gram1129_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1129_run16_eq : (box17503_8_gram1129_run8.bind (run row17503Orientation.signs 6 0x928582a095a893a8a285a943)) = box17503_8_gram1129_run16 := by decide +kernel

private theorem box17503_8_gram1129_run : box17503_8_gram1128_left.bind (run row17503Orientation.signs 22 0x928582a095a893a8a285a94382a093a8a285a94382a093a8954354a14381a25153a851a884a1a381a0818031) = box17503_8_gram1129_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x928582a095a893a8a285a94382a093a8a285a94382a093a8954354a14381a25153a851a884a1a381a0818031 box17503_8_gram1129_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x928582a095a893a8a285a94382a093a8a285a94382a093a8954354a1 box17503_8_gram1129_run8_eq (box17503_8_gram1129_run16_eq))

private def box17503_8_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1129_run16 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram1129_left : Option (Grid 11) := box17503_8_gram1129_leftRows.map Grid.ofRows
private theorem box17503_8_gram1129_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1129_run16 0 0 1 10 (128660853898095) false = box17503_8_gram1129_left := by decide +kernel

private def box17503_8_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1129_run16 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram1129_right : Option (Grid 11) := box17503_8_gram1129_rightRows.map Grid.ofRows
private theorem box17503_8_gram1129_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1129_run16 0 0 1 10 (128660853898095) true = box17503_8_gram1129_right := by decide +kernel

private def box17503_8_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1129_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859285a94397a14381725182a021a051a8918475a184a1a381a081))).map Grid.toRows)
private def box17503_8_gram1130_run0 : Option (Grid 11) := box17503_8_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1130_run0_eq : (box17503_8_gram1129_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859285a94397a14381725182a021a051a8918475a184a1a381a081)) = box17503_8_gram1130_run0 := by decide +kernel

private def box17503_8_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1130_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859285a94397a143817251))).map Grid.toRows)
private def box17503_8_gram1130_run8 : Option (Grid 11) := box17503_8_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1130_run8_eq : (box17503_8_gram1130_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859285a94397a143817251)) = box17503_8_gram1130_run8 := by decide +kernel

private def box17503_8_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1130_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_8_gram1130_run16 : Option (Grid 11) := box17503_8_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1130_run16_eq : (box17503_8_gram1130_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_8_gram1130_run16 := by decide +kernel

private theorem box17503_8_gram1130_run : box17503_8_gram1129_left.bind (run row17503Orientation.signs 20 0x321032a921a993a8a2989276a2859285a94397a14381725182a021a051a8918475a184a1a381a081) = box17503_8_gram1130_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a2989276a2859285a94397a14381725182a021a051a8918475a184a1a381a081 box17503_8_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a2989276a2859285a94397a143817251 box17503_8_gram1130_run8_eq (box17503_8_gram1130_run16_eq))

def box17503_8_gram1130 : Tree 11 := .close 20 0x321032a921a993a8a2989276a2859285a94397a14381725182a021a051a8918475a184a1a381a081
private theorem box17503_8_gram1130_checked : box17503_8_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1129_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1130_run (by decide +kernel)

private def box17503_8_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1129_right.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943905287a175a154a1438182a095a893a851a850a887a3a94384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1131_run0 : Option (Grid 11) := box17503_8_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1131_run0_eq : (box17503_8_gram1129_right.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943905287a175a154a1438182a095a893a851a850a887a3a94384a140a1a381a081)) = box17503_8_gram1131_run0 := by decide +kernel

private def box17503_8_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1131_run0.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943905287a175a154a1438182a095a893a8))).map Grid.toRows)
private def box17503_8_gram1131_run8 : Option (Grid 11) := box17503_8_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1131_run8_eq : (box17503_8_gram1131_run0.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943905287a175a154a1438182a095a893a8)) = box17503_8_gram1131_run8 := by decide +kernel

private def box17503_8_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1131_run8.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943))).map Grid.toRows)
private def box17503_8_gram1131_run16 : Option (Grid 11) := box17503_8_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1131_run16_eq : (box17503_8_gram1131_run8.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943)) = box17503_8_gram1131_run16 := by decide +kernel

private def box17503_8_gram1131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1131_run16.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0))).map Grid.toRows)
private def box17503_8_gram1131_run24 : Option (Grid 11) := box17503_8_gram1131_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1131_run24_eq : (box17503_8_gram1131_run16.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0)) = box17503_8_gram1131_run24 := by decide +kernel

private def box17503_8_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1131_run24.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a84298409872969276829592859184))).map Grid.toRows)
private def box17503_8_gram1131_run32 : Option (Grid 11) := box17503_8_gram1131_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1131_run32_eq : (box17503_8_gram1131_run24.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a993a84298409872969276829592859184)) = box17503_8_gram1131_run32 := by decide +kernel

private def box17503_8_gram1131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1131_run32.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a9))).map Grid.toRows)
private def box17503_8_gram1131_run40 : Option (Grid 11) := box17503_8_gram1131_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1131_run40_eq : (box17503_8_gram1131_run32.bind (run row17503Orientation.signs 8 0xa291a271a280918021808240423091302130842082a932a9)) = box17503_8_gram1131_run40 := by decide +kernel

private def box17503_8_gram1131_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1131_run40.bind (run row17503Orientation.signs 4 0xa291a271a2809180))).map Grid.toRows)
private def box17503_8_gram1131_run48 : Option (Grid 11) := box17503_8_gram1131_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1131_run48_eq : (box17503_8_gram1131_run40.bind (run row17503Orientation.signs 4 0xa291a271a2809180)) = box17503_8_gram1131_run48 := by decide +kernel

private theorem box17503_8_gram1131_run : box17503_8_gram1129_right.bind (run row17503Orientation.signs 52 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943905287a175a154a1438182a095a893a851a850a887a3a94384a140a1a381a081) = box17503_8_gram1131_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943905287a175a154a1438182a095a893a851a850a887a3a94384a140a1a381a081 box17503_8_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943905287a175a154a1438182a095a893a8 box17503_8_gram1131_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943 box17503_8_gram1131_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0 box17503_8_gram1131_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a271a280918021808240423091302130842082a932a993a84298409872969276829592859184 box17503_8_gram1131_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a271a280918021808240423091302130842082a932a9 box17503_8_gram1131_run40_eq (box17503_8_gram1131_run48_eq))))))

def box17503_8_gram1131 : Tree 11 := .close 52 0xa291a271a280918021808240423091302130842082a932a993a842984098729692768295928591849084a9439762905243817251425121a0849097a895a893a87296a2859285a943905287a175a154a1438182a095a893a851a850a887a3a94384a140a1a381a081
private theorem box17503_8_gram1131_checked : box17503_8_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1129_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1131_run (by decide +kernel)

def box17503_8_gram1129 : Tree 11 := .split 22 0x928582a095a893a8a285a94382a093a8a285a94382a093a8954354a14381a25153a851a884a1a381a0818031 1 10 (128660853898095) box17503_8_gram1130 box17503_8_gram1131
private theorem box17503_8_gram1129_checked : box17503_8_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1128_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1129_run box17503_8_gram1129_left_eq box17503_8_gram1129_right_eq box17503_8_gram1130_checked box17503_8_gram1131_checked

private def box17503_8_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1128_right.bind (run row17503Orientation.signs 8 0x954354a19381503153a851a8a38143818031))).map Grid.toRows)
private def box17503_8_gram1132_run0 : Option (Grid 11) := box17503_8_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1132_run0_eq : (box17503_8_gram1128_right.bind (run row17503Orientation.signs 8 0x954354a19381503153a851a8a38143818031)) = box17503_8_gram1132_run0 := by decide +kernel

private def box17503_8_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1132_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_8_gram1132_run8 : Option (Grid 11) := box17503_8_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1132_run8_eq : (box17503_8_gram1132_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_8_gram1132_run8 := by decide +kernel

private theorem box17503_8_gram1132_run : box17503_8_gram1128_right.bind (run row17503Orientation.signs 9 0x954354a19381503153a851a8a38143818031) = box17503_8_gram1132_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a19381503153a851a8a38143818031 box17503_8_gram1132_run0_eq (box17503_8_gram1132_run8_eq)

private def box17503_8_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1132_run8 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram1132_left : Option (Grid 11) := box17503_8_gram1132_leftRows.map Grid.ofRows
private theorem box17503_8_gram1132_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1132_run8 0 0 1 10 (128660853898095) false = box17503_8_gram1132_left := by decide +kernel

private def box17503_8_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1132_run8 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram1132_right : Option (Grid 11) := box17503_8_gram1132_rightRows.map Grid.ofRows
private theorem box17503_8_gram1132_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1132_run8 0 0 1 10 (128660853898095) true = box17503_8_gram1132_right := by decide +kernel

private def box17503_8_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1132_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a25121a095a893a8a94393a8a94375a14381a251215093a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_8_gram1133_run0 : Option (Grid 11) := box17503_8_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1133_run0_eq : (box17503_8_gram1132_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a25121a095a893a8a94393a8a94375a14381a251215093a851a850a884a1a381a081)) = box17503_8_gram1133_run0 := by decide +kernel

private def box17503_8_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1133_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a25121a095a893a8a94393a8a94375a14381))).map Grid.toRows)
private def box17503_8_gram1133_run8 : Option (Grid 11) := box17503_8_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1133_run8_eq : (box17503_8_gram1133_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a25121a095a893a8a94393a8a94375a14381)) = box17503_8_gram1133_run8 := by decide +kernel

private def box17503_8_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1133_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a251))).map Grid.toRows)
private def box17503_8_gram1133_run16 : Option (Grid 11) := box17503_8_gram1133_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1133_run16_eq : (box17503_8_gram1133_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a251)) = box17503_8_gram1133_run16 := by decide +kernel

private def box17503_8_gram1133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1133_run16.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a285a25121a0))).map Grid.toRows)
private def box17503_8_gram1133_run24 : Option (Grid 11) := box17503_8_gram1133_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1133_run24_eq : (box17503_8_gram1133_run16.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a285a25121a0)) = box17503_8_gram1133_run24 := by decide +kernel

private theorem box17503_8_gram1133_run : box17503_8_gram1132_left.bind (run row17503Orientation.signs 31 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a25121a095a893a8a94393a8a94375a14381a251215093a851a850a884a1a381a081) = box17503_8_gram1133_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a25121a095a893a8a94393a8a94375a14381a251215093a851a850a884a1a381a081 box17503_8_gram1133_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a25121a095a893a8a94393a8a94375a14381 box17503_8_gram1133_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a251 box17503_8_gram1133_run16_eq (box17503_8_gram1133_run24_eq)))

private def box17503_8_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1133_run24 0 0 8 10 (-65546612419721) false).map Grid.toRows)
private def box17503_8_gram1133_left : Option (Grid 11) := box17503_8_gram1133_leftRows.map Grid.ofRows
private theorem box17503_8_gram1133_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1133_run24 0 0 8 10 (-65546612419721) false = box17503_8_gram1133_left := by decide +kernel

private def box17503_8_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1133_run24 0 0 8 10 (-65546612419721) true).map Grid.toRows)
private def box17503_8_gram1133_right : Option (Grid 11) := box17503_8_gram1133_rightRows.map Grid.ofRows
private theorem box17503_8_gram1133_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1133_run24 0 0 8 10 (-65546612419721) true = box17503_8_gram1133_right := by decide +kernel

private def box17503_8_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1133_left.bind (run row17503Orientation.signs 8 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a192a14381a251502121a0321095a893a851a8a985a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1134_run0 : Option (Grid 11) := box17503_8_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1134_run0_eq : (box17503_8_gram1133_left.bind (run row17503Orientation.signs 8 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a192a14381a251502121a0321095a893a851a8a985a285a94384a140a1a381a081)) = box17503_8_gram1134_run0 := by decide +kernel

private def box17503_8_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1134_run0.bind (run row17503Orientation.signs 8 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a192a14381a251502121a0321095a893a8))).map Grid.toRows)
private def box17503_8_gram1134_run8 : Option (Grid 11) := box17503_8_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1134_run8_eq : (box17503_8_gram1134_run0.bind (run row17503Orientation.signs 8 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a192a14381a251502121a0321095a893a8)) = box17503_8_gram1134_run8 := by decide +kernel

private def box17503_8_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1134_run8.bind (run row17503Orientation.signs 8 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a1))).map Grid.toRows)
private def box17503_8_gram1134_run16 : Option (Grid 11) := box17503_8_gram1134_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1134_run16_eq : (box17503_8_gram1134_run8.bind (run row17503Orientation.signs 8 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a1)) = box17503_8_gram1134_run16 := by decide +kernel

private def box17503_8_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1134_run16.bind (run row17503Orientation.signs 8 0x20544293509292a190a1a2514251a941a04150219130213093a832a8))).map Grid.toRows)
private def box17503_8_gram1134_run24 : Option (Grid 11) := box17503_8_gram1134_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1134_run24_eq : (box17503_8_gram1134_run16.bind (run row17503Orientation.signs 8 0x20544293509292a190a1a2514251a941a04150219130213093a832a8)) = box17503_8_gram1134_run24 := by decide +kernel

private def box17503_8_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1134_run24.bind (run row17503Orientation.signs 6 0x20544293509292a190a1a251))).map Grid.toRows)
private def box17503_8_gram1134_run32 : Option (Grid 11) := box17503_8_gram1134_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1134_run32_eq : (box17503_8_gram1134_run24.bind (run row17503Orientation.signs 6 0x20544293509292a190a1a251)) = box17503_8_gram1134_run32 := by decide +kernel

private theorem box17503_8_gram1134_run : box17503_8_gram1133_left.bind (run row17503Orientation.signs 38 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a192a14381a251502121a0321095a893a851a8a985a285a94384a140a1a381a081) = box17503_8_gram1134_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a192a14381a251502121a0321095a893a851a8a985a285a94384a140a1a381a081 box17503_8_gram1134_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a192a14381a251502121a0321095a893a8 box17503_8_gram1134_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a1 box17503_8_gram1134_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x20544293509292a190a1a2514251a941a04150219130213093a832a8 box17503_8_gram1134_run24_eq (box17503_8_gram1134_run32_eq))))

def box17503_8_gram1134 : Tree 11 := .close 38 0x20544293509292a190a1a2514251a941a04150219130213093a832a8409882a5829591a4a9439043905254a192a14381a251502121a0321095a893a851a8a985a285a94384a140a1a381a081
private theorem box17503_8_gram1134_checked : box17503_8_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1133_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1134_run (by decide +kernel)

private def box17503_8_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1133_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276928591a4a9434381a251725182a021a097a893a851a8a985a28587a3a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_8_gram1135_run0 : Option (Grid 11) := box17503_8_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1135_run0_eq : (box17503_8_gram1133_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276928591a4a9434381a251725182a021a097a893a851a8a985a28587a3a94384a1a381a081a25121a0)) = box17503_8_gram1135_run0 := by decide +kernel

private def box17503_8_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1135_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276928591a4a9434381a251725182a021a097a893a851a8a985))).map Grid.toRows)
private def box17503_8_gram1135_run8 : Option (Grid 11) := box17503_8_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1135_run8_eq : (box17503_8_gram1135_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276928591a4a9434381a251725182a021a097a893a851a8a985)) = box17503_8_gram1135_run8 := by decide +kernel

private def box17503_8_gram1135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1135_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276928591a4a9434381))).map Grid.toRows)
private def box17503_8_gram1135_run16 : Option (Grid 11) := box17503_8_gram1135_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1135_run16_eq : (box17503_8_gram1135_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276928591a4a9434381)) = box17503_8_gram1135_run16 := by decide +kernel

private def box17503_8_gram1135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1135_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_8_gram1135_run24 : Option (Grid 11) := box17503_8_gram1135_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1135_run24_eq : (box17503_8_gram1135_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_8_gram1135_run24 := by decide +kernel

private theorem box17503_8_gram1135_run : box17503_8_gram1133_right.bind (run row17503Orientation.signs 26 0x321032a921a993a8a2989276928591a4a9434381a251725182a021a097a893a851a8a985a28587a3a94384a1a381a081a25121a0) = box17503_8_gram1135_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a2989276928591a4a9434381a251725182a021a097a893a851a8a985a28587a3a94384a1a381a081a25121a0 box17503_8_gram1135_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a2989276928591a4a9434381a251725182a021a097a893a851a8a985 box17503_8_gram1135_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a2989276928591a4a9434381 box17503_8_gram1135_run16_eq (box17503_8_gram1135_run24_eq)))

def box17503_8_gram1135 : Tree 11 := .close 26 0x321032a921a993a8a2989276928591a4a9434381a251725182a021a097a893a851a8a985a28587a3a94384a1a381a081a25121a0
private theorem box17503_8_gram1135_checked : box17503_8_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1133_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1135_run (by decide +kernel)

def box17503_8_gram1133 : Tree 11 := .split 31 0xa25121a0a25121a0a285a25121a08295a28595a893a88295a94392a1a25121a095a893a8a94393a8a94375a14381a251215093a851a850a884a1a381a081 8 10 (-65546612419721) box17503_8_gram1134 box17503_8_gram1135
private theorem box17503_8_gram1133_checked : box17503_8_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1132_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1133_run box17503_8_gram1133_left_eq box17503_8_gram1133_right_eq box17503_8_gram1134_checked box17503_8_gram1135_checked

private def box17503_8_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1132_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a195a8a285a94393a88295a94395a893a892a14381a251a941215091a851a850a891a451a484a1a381a081))).map Grid.toRows)
private def box17503_8_gram1136_run0 : Option (Grid 11) := box17503_8_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1136_run0_eq : (box17503_8_gram1132_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a195a8a285a94393a88295a94395a893a892a14381a251a941215091a851a850a891a451a484a1a381a081)) = box17503_8_gram1136_run0 := by decide +kernel

private def box17503_8_gram1136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1136_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a195a8a285a94393a88295a94395a893a892a14381a251a9412150))).map Grid.toRows)
private def box17503_8_gram1136_run8 : Option (Grid 11) := box17503_8_gram1136_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1136_run8_eq : (box17503_8_gram1136_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a195a8a285a94393a88295a94395a893a892a14381a251a9412150)) = box17503_8_gram1136_run8 := by decide +kernel

private def box17503_8_gram1136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1136_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a195a8a285a94393a88295))).map Grid.toRows)
private def box17503_8_gram1136_run16 : Option (Grid 11) := box17503_8_gram1136_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1136_run16_eq : (box17503_8_gram1136_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a195a8a285a94393a88295)) = box17503_8_gram1136_run16 := by decide +kernel

private def box17503_8_gram1136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1136_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_8_gram1136_run24 : Option (Grid 11) := box17503_8_gram1136_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1136_run24_eq : (box17503_8_gram1136_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_8_gram1136_run24 := by decide +kernel

private theorem box17503_8_gram1136_run : box17503_8_gram1132_right.bind (run row17503Orientation.signs 28 0xa25121a0a25121a0a285829592a195a8a285a94393a88295a94395a893a892a14381a251a941215091a851a850a891a451a484a1a381a081) = box17503_8_gram1136_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a285829592a195a8a285a94393a88295a94395a893a892a14381a251a941215091a851a850a891a451a484a1a381a081 box17503_8_gram1136_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a285829592a195a8a285a94393a88295a94395a893a892a14381a251a9412150 box17503_8_gram1136_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a285829592a195a8a285a94393a88295 box17503_8_gram1136_run16_eq (box17503_8_gram1136_run24_eq)))

private def box17503_8_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1136_run24 0 0 8 10 (-65546612419721) false).map Grid.toRows)
private def box17503_8_gram1136_left : Option (Grid 11) := box17503_8_gram1136_leftRows.map Grid.ofRows
private theorem box17503_8_gram1136_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1136_run24 0 0 8 10 (-65546612419721) false = box17503_8_gram1136_left := by decide +kernel

private def box17503_8_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1136_run24 0 0 8 10 (-65546612419721) true).map Grid.toRows)
private def box17503_8_gram1136_right : Option (Grid 11) := box17503_8_gram1136_rightRows.map Grid.ofRows
private theorem box17503_8_gram1136_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1136_run24 0 0 8 10 (-65546612419721) true = box17503_8_gram1136_right := by decide +kernel

private def box17503_8_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1136_left.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a5829591a4905292a19081a251903150212130321095a832a891a851a882a5a985a943a381a25121a0))).map Grid.toRows)
private def box17503_8_gram1137_run0 : Option (Grid 11) := box17503_8_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1137_run0_eq : (box17503_8_gram1136_left.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a5829591a4905292a19081a251903150212130321095a832a891a851a882a5a985a943a381a25121a0)) = box17503_8_gram1137_run0 := by decide +kernel

private def box17503_8_gram1137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1137_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a5829591a4905292a19081a251903150212130321095a832a8))).map Grid.toRows)
private def box17503_8_gram1137_run8 : Option (Grid 11) := box17503_8_gram1137_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1137_run8_eq : (box17503_8_gram1137_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a5829591a4905292a19081a251903150212130321095a832a8)) = box17503_8_gram1137_run8 := by decide +kernel

private def box17503_8_gram1137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1137_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a5829591a4905292a1))).map Grid.toRows)
private def box17503_8_gram1137_run16 : Option (Grid 11) := box17503_8_gram1137_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1137_run16_eq : (box17503_8_gram1137_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a5829591a4905292a1)) = box17503_8_gram1137_run16 := by decide +kernel

private def box17503_8_gram1137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1137_run16.bind (run row17503Orientation.signs 5 0xa291a2519251a9419180))).map Grid.toRows)
private def box17503_8_gram1137_run24 : Option (Grid 11) := box17503_8_gram1137_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1137_run24_eq : (box17503_8_gram1137_run16.bind (run row17503Orientation.signs 5 0xa291a2519251a9419180)) = box17503_8_gram1137_run24 := by decide +kernel

private theorem box17503_8_gram1137_run : box17503_8_gram1136_left.bind (run row17503Orientation.signs 29 0xa291a2519251a94191802130321032a882a5829591a4905292a19081a251903150212130321095a832a891a851a882a5a985a943a381a25121a0) = box17503_8_gram1137_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa291a2519251a94191802130321032a882a5829591a4905292a19081a251903150212130321095a832a891a851a882a5a985a943a381a25121a0 box17503_8_gram1137_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a2519251a94191802130321032a882a5829591a4905292a19081a251903150212130321095a832a8 box17503_8_gram1137_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a2519251a94191802130321032a882a5829591a4905292a1 box17503_8_gram1137_run16_eq (box17503_8_gram1137_run24_eq)))

def box17503_8_gram1137 : Tree 11 := .close 29 0xa291a2519251a94191802130321032a882a5829591a4905292a19081a251903150212130321095a832a891a851a882a5a985a943a381a25121a0
private theorem box17503_8_gram1137_checked : box17503_8_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1136_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1137_run (by decide +kernel)

private def box17503_8_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1136_right.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502191302130321032a882959043905254a192a1a251502182a021a095a893a851a8a285a94340a1a381a081))).map Grid.toRows)
private def box17503_8_gram1138_run0 : Option (Grid 11) := box17503_8_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1138_run0_eq : (box17503_8_gram1136_right.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502191302130321032a882959043905254a192a1a251502182a021a095a893a851a8a285a94340a1a381a081)) = box17503_8_gram1138_run0 := by decide +kernel

private def box17503_8_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1138_run0.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502191302130321032a882959043905254a192a1a251502182a021a0))).map Grid.toRows)
private def box17503_8_gram1138_run8 : Option (Grid 11) := box17503_8_gram1138_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1138_run8_eq : (box17503_8_gram1138_run0.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502191302130321032a882959043905254a192a1a251502182a021a0)) = box17503_8_gram1138_run8 := by decide +kernel

private def box17503_8_gram1138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1138_run8.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502191302130321032a88295))).map Grid.toRows)
private def box17503_8_gram1138_run16 : Option (Grid 11) := box17503_8_gram1138_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1138_run16_eq : (box17503_8_gram1138_run8.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502191302130321032a88295)) = box17503_8_gram1138_run16 := by decide +kernel

private def box17503_8_gram1138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1138_run16.bind (run row17503Orientation.signs 5 0x20544293509292a1a251))).map Grid.toRows)
private def box17503_8_gram1138_run24 : Option (Grid 11) := box17503_8_gram1138_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1138_run24_eq : (box17503_8_gram1138_run16.bind (run row17503Orientation.signs 5 0x20544293509292a1a251)) = box17503_8_gram1138_run24 := by decide +kernel

private theorem box17503_8_gram1138_run : box17503_8_gram1136_right.bind (run row17503Orientation.signs 29 0x20544293509292a1a2514251a941502191302130321032a882959043905254a192a1a251502182a021a095a893a851a8a285a94340a1a381a081) = box17503_8_gram1138_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x20544293509292a1a2514251a941502191302130321032a882959043905254a192a1a251502182a021a095a893a851a8a285a94340a1a381a081 box17503_8_gram1138_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x20544293509292a1a2514251a941502191302130321032a882959043905254a192a1a251502182a021a0 box17503_8_gram1138_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x20544293509292a1a2514251a941502191302130321032a88295 box17503_8_gram1138_run16_eq (box17503_8_gram1138_run24_eq)))

def box17503_8_gram1138 : Tree 11 := .close 29 0x20544293509292a1a2514251a941502191302130321032a882959043905254a192a1a251502182a021a095a893a851a8a285a94340a1a381a081
private theorem box17503_8_gram1138_checked : box17503_8_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1136_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1138_run (by decide +kernel)

def box17503_8_gram1136 : Tree 11 := .split 28 0xa25121a0a25121a0a285829592a195a8a285a94393a88295a94395a893a892a14381a251a941215091a851a850a891a451a484a1a381a081 8 10 (-65546612419721) box17503_8_gram1137 box17503_8_gram1138
private theorem box17503_8_gram1136_checked : box17503_8_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1132_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1136_run box17503_8_gram1136_left_eq box17503_8_gram1136_right_eq box17503_8_gram1137_checked box17503_8_gram1138_checked

def box17503_8_gram1132 : Tree 11 := .split 9 0x954354a19381503153a851a8a38143818031 1 10 (128660853898095) box17503_8_gram1133 box17503_8_gram1136
private theorem box17503_8_gram1132_checked : box17503_8_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1128_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1132_run box17503_8_gram1132_left_eq box17503_8_gram1132_right_eq box17503_8_gram1133_checked box17503_8_gram1136_checked

def box17503_8_gram1128 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (185849149819938) box17503_8_gram1129 box17503_8_gram1132
private theorem box17503_8_gram1128_checked : box17503_8_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1127_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1128_run box17503_8_gram1128_left_eq box17503_8_gram1128_right_eq box17503_8_gram1129_checked box17503_8_gram1132_checked

private def box17503_8_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1127_right.bind (run row17503Orientation.signs 6 0x903154a19381a94191a851a8))).map Grid.toRows)
private def box17503_8_gram1139_run0 : Option (Grid 11) := box17503_8_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1139_run0_eq : (box17503_8_gram1127_right.bind (run row17503Orientation.signs 6 0x903154a19381a94191a851a8)) = box17503_8_gram1139_run0 := by decide +kernel

private theorem box17503_8_gram1139_run : box17503_8_gram1127_right.bind (run row17503Orientation.signs 6 0x903154a19381a94191a851a8) = box17503_8_gram1139_run0 :=
  box17503_8_gram1139_run0_eq

private def box17503_8_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1139_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1139_left : Option (Grid 11) := box17503_8_gram1139_leftRows.map Grid.ofRows
private theorem box17503_8_gram1139_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1139_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1139_left := by decide +kernel

private def box17503_8_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1139_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1139_right : Option (Grid 11) := box17503_8_gram1139_rightRows.map Grid.ofRows
private theorem box17503_8_gram1139_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1139_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1139_right := by decide +kernel

private def box17503_8_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1139_left.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a143817451a251a94175a893a853a851a850a8918487a384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1140_run0 : Option (Grid 11) := box17503_8_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1140_run0_eq : (box17503_8_gram1139_left.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a143817451a251a94175a893a853a851a850a8918487a384a140a1a3819381a0818031)) = box17503_8_gram1140_run0 := by decide +kernel

private def box17503_8_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1140_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a143817451a251a94175a893a853a851a850a8))).map Grid.toRows)
private def box17503_8_gram1140_run8 : Option (Grid 11) := box17503_8_gram1140_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1140_run8_eq : (box17503_8_gram1140_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a143817451a251a94175a893a853a851a850a8)) = box17503_8_gram1140_run8 := by decide +kernel

private def box17503_8_gram1140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1140_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a14381))).map Grid.toRows)
private def box17503_8_gram1140_run16 : Option (Grid 11) := box17503_8_gram1140_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1140_run16_eq : (box17503_8_gram1140_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a14381)) = box17503_8_gram1140_run16 := by decide +kernel

private def box17503_8_gram1140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1140_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a943))).map Grid.toRows)
private def box17503_8_gram1140_run24 : Option (Grid 11) := box17503_8_gram1140_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1140_run24_eq : (box17503_8_gram1140_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a943)) = box17503_8_gram1140_run24 := by decide +kernel

private def box17503_8_gram1140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1140_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a0))).map Grid.toRows)
private def box17503_8_gram1140_run32 : Option (Grid 11) := box17503_8_gram1140_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1140_run32_eq : (box17503_8_gram1140_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a0)) = box17503_8_gram1140_run32 := by decide +kernel

private def box17503_8_gram1140_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1140_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296))).map Grid.toRows)
private def box17503_8_gram1140_run40 : Option (Grid 11) := box17503_8_gram1140_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1140_run40_eq : (box17503_8_gram1140_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276928597a491a4954397624381725121a08490a9807296)) = box17503_8_gram1140_run40 := by decide +kernel

private def box17503_8_gram1140_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1140_run40.bind (run row17503Orientation.signs 7 0x21a7219772969276928597a491a4))).map Grid.toRows)
private def box17503_8_gram1140_run48 : Option (Grid 11) := box17503_8_gram1140_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1140_run48_eq : (box17503_8_gram1140_run40.bind (run row17503Orientation.signs 7 0x21a7219772969276928597a491a4)) = box17503_8_gram1140_run48 := by decide +kernel

private theorem box17503_8_gram1140_run : box17503_8_gram1139_left.bind (run row17503Orientation.signs 55 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a143817451a251a94175a893a853a851a850a8918487a384a140a1a3819381a0818031) = box17503_8_gram1140_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a143817451a251a94175a893a853a851a850a8918487a384a140a1a3819381a0818031 box17503_8_gram1140_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a143817451a251a94175a893a853a851a850a8 box17503_8_gram1140_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a14381 box17503_8_gram1140_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a943 box17503_8_gram1140_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a0 box17503_8_gram1140_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276928597a491a4954397624381725121a08490a9807296 box17503_8_gram1140_run40_eq (box17503_8_gram1140_run48_eq))))))

def box17503_8_gram1140 : Tree 11 := .close 55 0x21a7219772969276928597a491a4954397624381725121a08490a9807296a2859285904397629052725182a021a07296a285928582a095a893a8a285a94382a093a8a943954375a174a154a143817451a251a94175a893a853a851a850a8918487a384a140a1a3819381a0818031
private theorem box17503_8_gram1140_checked : box17503_8_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1139_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1140_run (by decide +kernel)

private def box17503_8_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1139_right.bind (run row17503Orientation.signs 8 0x93a8954393814381a251a941215053a891a851a850a884a140a1a381a08150818031))).map Grid.toRows)
private def box17503_8_gram1141_run0 : Option (Grid 11) := box17503_8_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1141_run0_eq : (box17503_8_gram1139_right.bind (run row17503Orientation.signs 8 0x93a8954393814381a251a941215053a891a851a850a884a140a1a381a08150818031)) = box17503_8_gram1141_run0 := by decide +kernel

private def box17503_8_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1141_run0.bind (run row17503Orientation.signs 8 0x93a8954393814381a251a941215053a891a8))).map Grid.toRows)
private def box17503_8_gram1141_run8 : Option (Grid 11) := box17503_8_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1141_run8_eq : (box17503_8_gram1141_run0.bind (run row17503Orientation.signs 8 0x93a8954393814381a251a941215053a891a8)) = box17503_8_gram1141_run8 := by decide +kernel

private def box17503_8_gram1141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1141_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_8_gram1141_run16 : Option (Grid 11) := box17503_8_gram1141_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1141_run16_eq : (box17503_8_gram1141_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_8_gram1141_run16 := by decide +kernel

private theorem box17503_8_gram1141_run : box17503_8_gram1139_right.bind (run row17503Orientation.signs 17 0x93a8954393814381a251a941215053a891a851a850a884a140a1a381a08150818031) = box17503_8_gram1141_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8954393814381a251a941215053a891a851a850a884a140a1a381a08150818031 box17503_8_gram1141_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8954393814381a251a941215053a891a8 box17503_8_gram1141_run8_eq (box17503_8_gram1141_run16_eq))

private def box17503_8_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1141_run16 0 0 8 10 (-52923764124045) false).map Grid.toRows)
private def box17503_8_gram1141_left : Option (Grid 11) := box17503_8_gram1141_leftRows.map Grid.ofRows
private theorem box17503_8_gram1141_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1141_run16 0 0 8 10 (-52923764124045) false = box17503_8_gram1141_left := by decide +kernel

private def box17503_8_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1141_run16 0 0 8 10 (-52923764124045) true).map Grid.toRows)
private def box17503_8_gram1141_right : Option (Grid 11) := box17503_8_gram1141_rightRows.map Grid.ofRows
private theorem box17503_8_gram1141_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1141_run16 0 0 8 10 (-52923764124045) true = box17503_8_gram1141_right := by decide +kernel

private def box17503_8_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1141_left.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285a94354a14381a251503182a0215095a893a853a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_8_gram1142_run0 : Option (Grid 11) := box17503_8_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1142_run0_eq : (box17503_8_gram1141_left.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285a94354a14381a251503182a0215095a893a853a851a850a8a94384a1a381a081)) = box17503_8_gram1142_run0 := by decide +kernel

private def box17503_8_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1142_run0.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285a94354a14381a251503182a0215095a8))).map Grid.toRows)
private def box17503_8_gram1142_run8 : Option (Grid 11) := box17503_8_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1142_run8_eq : (box17503_8_gram1142_run0.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285a94354a14381a251503182a0215095a8)) = box17503_8_gram1142_run8 := by decide +kernel

private def box17503_8_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1142_run8.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285))).map Grid.toRows)
private def box17503_8_gram1142_run16 : Option (Grid 11) := box17503_8_gram1142_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1142_run16_eq : (box17503_8_gram1142_run8.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285)) = box17503_8_gram1142_run16 := by decide +kernel

private def box17503_8_gram1142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1142_run16.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285))).map Grid.toRows)
private def box17503_8_gram1142_run24 : Option (Grid 11) := box17503_8_gram1142_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1142_run24_eq : (box17503_8_gram1142_run16.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285)) = box17503_8_gram1142_run24 := by decide +kernel

private def box17503_8_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1142_run24.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295))).map Grid.toRows)
private def box17503_8_gram1142_run32 : Option (Grid 11) := box17503_8_gram1142_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1142_run32_eq : (box17503_8_gram1142_run24.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295)) = box17503_8_gram1142_run32 := by decide +kernel

private def box17503_8_gram1142_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1142_run32.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943))).map Grid.toRows)
private def box17503_8_gram1142_run40 : Option (Grid 11) := box17503_8_gram1142_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1142_run40_eq : (box17503_8_gram1142_run32.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943)) = box17503_8_gram1142_run40 := by decide +kernel

private def box17503_8_gram1142_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1142_run40.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a0))).map Grid.toRows)
private def box17503_8_gram1142_run48 : Option (Grid 11) := box17503_8_gram1142_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1142_run48_eq : (box17503_8_gram1142_run40.bind (run row17503Orientation.signs 8 0x843084204310421082a94098a943905292a14381a2514251502182a021a0)) = box17503_8_gram1142_run48 := by decide +kernel

private def box17503_8_gram1142_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1142_run48.bind (run row17503Orientation.signs 7 0x843084204310421082a94098a943))).map Grid.toRows)
private def box17503_8_gram1142_run56 : Option (Grid 11) := box17503_8_gram1142_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1142_run56_eq : (box17503_8_gram1142_run48.bind (run row17503Orientation.signs 7 0x843084204310421082a94098a943)) = box17503_8_gram1142_run56 := by decide +kernel

private theorem box17503_8_gram1142_run : box17503_8_gram1141_left.bind (run row17503Orientation.signs 63 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285a94354a14381a251503182a0215095a893a853a851a850a8a94384a1a381a081) = box17503_8_gram1142_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285a94354a14381a251503182a0215095a893a853a851a850a8a94384a1a381a081 box17503_8_gram1142_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285a94354a14381a251503182a0215095a8 box17503_8_gram1142_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285 box17503_8_gram1142_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285 box17503_8_gram1142_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295 box17503_8_gram1142_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943 box17503_8_gram1142_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x843084204310421082a94098a943905292a14381a2514251502182a021a0 box17503_8_gram1142_run48_eq (box17503_8_gram1142_run56_eq)))))))

def box17503_8_gram1142 : Tree 11 := .close 63 0x843084204310421082a94098a943905292a14381a2514251502182a021a08490a2809130a31095a850a8a285a943904390524381a04182a0849040988295a2859285905282a095a88295a2859285a943a25182a021a095a893a882959285a94354a14381a251503182a0215095a893a853a851a850a8a94384a1a381a081
private theorem box17503_8_gram1142_checked : box17503_8_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1141_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1142_run (by decide +kernel)

private def box17503_8_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1141_right.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943904354a1a251503182a0215095a893a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1143_run0 : Option (Grid 11) := box17503_8_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1143_run0_eq : (box17503_8_gram1141_right.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943904354a1a251503182a0215095a893a853a851a850a8a94384a140a1a381a081)) = box17503_8_gram1143_run0 := by decide +kernel

private def box17503_8_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1143_run0.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943904354a1a251503182a0215095a893a8))).map Grid.toRows)
private def box17503_8_gram1143_run8 : Option (Grid 11) := box17503_8_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1143_run8_eq : (box17503_8_gram1143_run0.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943904354a1a251503182a0215095a893a8)) = box17503_8_gram1143_run8 := by decide +kernel

private def box17503_8_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1143_run8.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943))).map Grid.toRows)
private def box17503_8_gram1143_run16 : Option (Grid 11) := box17503_8_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1143_run16_eq : (box17503_8_gram1143_run8.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943)) = box17503_8_gram1143_run16 := by decide +kernel

private def box17503_8_gram1143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1143_run16.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295))).map Grid.toRows)
private def box17503_8_gram1143_run24 : Option (Grid 11) := box17503_8_gram1143_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1143_run24_eq : (box17503_8_gram1143_run16.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295)) = box17503_8_gram1143_run24 := by decide +kernel

private def box17503_8_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1143_run24.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184))).map Grid.toRows)
private def box17503_8_gram1143_run32 : Option (Grid 11) := box17503_8_gram1143_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1143_run32_eq : (box17503_8_gram1143_run24.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184)) = box17503_8_gram1143_run32 := by decide +kernel

private def box17503_8_gram1143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1143_run32.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a032409130))).map Grid.toRows)
private def box17503_8_gram1143_run40 : Option (Grid 11) := box17503_8_gram1143_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1143_run40_eq : (box17503_8_gram1143_run32.bind (run row17503Orientation.signs 8 0x20544293509292a1a2514251a941502121a032409130)) = box17503_8_gram1143_run40 := by decide +kernel

private def box17503_8_gram1143_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1143_run40.bind (run row17503Orientation.signs 3 0x205442935092))).map Grid.toRows)
private def box17503_8_gram1143_run48 : Option (Grid 11) := box17503_8_gram1143_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1143_run48_eq : (box17503_8_gram1143_run40.bind (run row17503Orientation.signs 3 0x205442935092)) = box17503_8_gram1143_run48 := by decide +kernel

private theorem box17503_8_gram1143_run : box17503_8_gram1141_right.bind (run row17503Orientation.signs 51 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943904354a1a251503182a0215095a893a853a851a850a8a94384a140a1a381a081) = box17503_8_gram1143_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943904354a1a251503182a0215095a893a853a851a850a8a94384a140a1a381a081 box17503_8_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943904354a1a251503182a0215095a893a8 box17503_8_gram1143_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943 box17503_8_gram1143_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295 box17503_8_gram1143_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184 box17503_8_gram1143_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x20544293509292a1a2514251a941502121a032409130 box17503_8_gram1143_run40_eq (box17503_8_gram1143_run48_eq))))))

def box17503_8_gram1143 : Tree 11 := .close 51 0x20544293509292a1a2514251a941502121a03240913093a890a850a8a2984298a28592859184a94390524381a04182a0849040988295a2859285905282a095a882959285a943904354a1a251503182a0215095a893a853a851a850a8a94384a140a1a381a081
private theorem box17503_8_gram1143_checked : box17503_8_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1141_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1143_run (by decide +kernel)

def box17503_8_gram1141 : Tree 11 := .split 17 0x93a8954393814381a251a941215053a891a851a850a884a140a1a381a08150818031 8 10 (-52923764124045) box17503_8_gram1142 box17503_8_gram1143
private theorem box17503_8_gram1141_checked : box17503_8_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1139_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1141_run box17503_8_gram1141_left_eq box17503_8_gram1141_right_eq box17503_8_gram1142_checked box17503_8_gram1143_checked

def box17503_8_gram1139 : Tree 11 := .split 6 0x903154a19381a94191a851a8 1 8 (185849149819938) box17503_8_gram1140 box17503_8_gram1141
private theorem box17503_8_gram1139_checked : box17503_8_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1127_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1139_run box17503_8_gram1139_left_eq box17503_8_gram1139_right_eq box17503_8_gram1140_checked box17503_8_gram1141_checked

def box17503_8_gram1127 : Tree 11 := .split 0 0x0 8 10 (-59235188271883) box17503_8_gram1128 box17503_8_gram1139
theorem box17503_8_gram1127_checked : box17503_8_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1126_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1127_run box17503_8_gram1127_left_eq box17503_8_gram1127_right_eq box17503_8_gram1128_checked box17503_8_gram1139_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
