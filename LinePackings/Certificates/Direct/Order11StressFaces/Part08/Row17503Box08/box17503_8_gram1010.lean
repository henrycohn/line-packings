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
private def box17503_8_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram996_right.bind (run row17503Orientation.signs 4 0x938191a891a451a4))).map Grid.toRows)
private def box17503_8_gram1010_run0 : Option (Grid 11) := box17503_8_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1010_run0_eq : (box17503_8_gram996_right.bind (run row17503Orientation.signs 4 0x938191a891a451a4)) = box17503_8_gram1010_run0 := by decide +kernel

private theorem box17503_8_gram1010_run : box17503_8_gram996_right.bind (run row17503Orientation.signs 4 0x938191a891a451a4) = box17503_8_gram1010_run0 :=
  box17503_8_gram1010_run0_eq

private def box17503_8_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1010_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1010_left : Option (Grid 11) := box17503_8_gram1010_leftRows.map Grid.ofRows
private theorem box17503_8_gram1010_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1010_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram1010_left := by decide +kernel

private def box17503_8_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1010_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1010_right : Option (Grid 11) := box17503_8_gram1010_rightRows.map Grid.ofRows
private theorem box17503_8_gram1010_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1010_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram1010_right := by decide +kernel

private def box17503_8_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1010_left.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_8_gram1011_run0 : Option (Grid 11) := box17503_8_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1011_run0_eq : (box17503_8_gram1010_left.bind (run row17503Orientation.signs 1 0x9031)) = box17503_8_gram1011_run0 := by decide +kernel

private theorem box17503_8_gram1011_run : box17503_8_gram1010_left.bind (run row17503Orientation.signs 1 0x9031) = box17503_8_gram1011_run0 :=
  box17503_8_gram1011_run0_eq

private def box17503_8_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1011_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1011_left : Option (Grid 11) := box17503_8_gram1011_leftRows.map Grid.ofRows
private theorem box17503_8_gram1011_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1011_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1011_left := by decide +kernel

private def box17503_8_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1011_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1011_right : Option (Grid 11) := box17503_8_gram1011_rightRows.map Grid.ofRows
private theorem box17503_8_gram1011_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1011_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1011_right := by decide +kernel

private def box17503_8_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1011_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a091a8a985954354a14381a081a251a03153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_8_gram1012_run0 : Option (Grid 11) := box17503_8_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1012_run0_eq : (box17503_8_gram1011_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a091a8a985954354a14381a081a251a03153a851a884a1a38193818031)) = box17503_8_gram1012_run0 := by decide +kernel

private def box17503_8_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1012_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a091a8a985954354a14381a081))).map Grid.toRows)
private def box17503_8_gram1012_run8 : Option (Grid 11) := box17503_8_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1012_run8_eq : (box17503_8_gram1012_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a091a8a985954354a14381a081)) = box17503_8_gram1012_run8 := by decide +kernel

private def box17503_8_gram1012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1012_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_8_gram1012_run16 : Option (Grid 11) := box17503_8_gram1012_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1012_run16_eq : (box17503_8_gram1012_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_8_gram1012_run16 := by decide +kernel

private theorem box17503_8_gram1012_run : box17503_8_gram1011_left.bind (run row17503Orientation.signs 20 0xa25121a0a25121a0a25121a091a8a985954354a14381a081a251a03153a851a884a1a38193818031) = box17503_8_gram1012_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a091a8a985954354a14381a081a251a03153a851a884a1a38193818031 box17503_8_gram1012_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a091a8a985954354a14381a081 box17503_8_gram1012_run8_eq (box17503_8_gram1012_run16_eq))

private def box17503_8_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1012_run16 0 0 1 10 (116038005602420) false).map Grid.toRows)
private def box17503_8_gram1012_left : Option (Grid 11) := box17503_8_gram1012_leftRows.map Grid.ofRows
private theorem box17503_8_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1012_run16 0 0 1 10 (116038005602420) false = box17503_8_gram1012_left := by decide +kernel

private def box17503_8_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1012_run16 0 0 1 10 (116038005602420) true).map Grid.toRows)
private def box17503_8_gram1012_right : Option (Grid 11) := box17503_8_gram1012_rightRows.map Grid.ofRows
private theorem box17503_8_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1012_run16 0 0 1 10 (116038005602420) true = box17503_8_gram1012_right := by decide +kernel

private def box17503_8_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1012_left.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251725121a093a851a850a8908487a397a175a184a140a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_8_gram1013_run0 : Option (Grid 11) := box17503_8_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1013_run0_eq : (box17503_8_gram1012_left.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251725121a093a851a850a8908487a397a175a184a140a1a381a081a251a94121a0)) = box17503_8_gram1013_run0 := by decide +kernel

private def box17503_8_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1013_run0.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251725121a093a851a850a8908487a397a1))).map Grid.toRows)
private def box17503_8_gram1013_run8 : Option (Grid 11) := box17503_8_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1013_run8_eq : (box17503_8_gram1013_run0.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251725121a093a851a850a8908487a397a1)) = box17503_8_gram1013_run8 := by decide +kernel

private def box17503_8_gram1013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1013_run8.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251))).map Grid.toRows)
private def box17503_8_gram1013_run16 : Option (Grid 11) := box17503_8_gram1013_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1013_run16_eq : (box17503_8_gram1013_run8.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251)) = box17503_8_gram1013_run16 := by decide +kernel

private def box17503_8_gram1013_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1013_run16.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a87296))).map Grid.toRows)
private def box17503_8_gram1013_run24 : Option (Grid 11) := box17503_8_gram1013_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1013_run24_eq : (box17503_8_gram1013_run16.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a87296)) = box17503_8_gram1013_run24 := by decide +kernel

private def box17503_8_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1013_run24.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1))).map Grid.toRows)
private def box17503_8_gram1013_run32 : Option (Grid 11) := box17503_8_gram1013_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1013_run32_eq : (box17503_8_gram1013_run24.bind (run row17503Orientation.signs 8 0x907390a2a092709297629052a932973292a1)) = box17503_8_gram1013_run32 := by decide +kernel

private def box17503_8_gram1013_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1013_run32.bind (run row17503Orientation.signs 1 0x9073))).map Grid.toRows)
private def box17503_8_gram1013_run40 : Option (Grid 11) := box17503_8_gram1013_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1013_run40_eq : (box17503_8_gram1013_run32.bind (run row17503Orientation.signs 1 0x9073)) = box17503_8_gram1013_run40 := by decide +kernel

private theorem box17503_8_gram1013_run : box17503_8_gram1012_left.bind (run row17503Orientation.signs 41 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251725121a093a851a850a8908487a397a175a184a140a1a381a081a251a94121a0) = box17503_8_gram1013_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251725121a093a851a850a8908487a397a175a184a140a1a381a081a251a94121a0 box17503_8_gram1013_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251725121a093a851a850a8908487a397a1 box17503_8_gram1013_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251 box17503_8_gram1013_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a87296 box17503_8_gram1013_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x907390a2a092709297629052a932973292a1 box17503_8_gram1013_run32_eq (box17503_8_gram1013_run40_eq)))))

def box17503_8_gram1013 : Tree 11 := .close 41 0x907390a2a092709297629052a932973292a1a271a251725121a0321021a993a8729692767083a94387a175a192a14381a251725121a093a851a850a8908487a397a175a184a140a1a381a081a251a94121a0
private theorem box17503_8_gram1013_checked : box17503_8_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1012_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1013_run (by decide +kernel)

private def box17503_8_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1012_right.bind (run row17503Orientation.signs 8 0x95a893a89276a943a251725121a093a8a25121a0a94397a175a193814381a251a94121a091a851a850a891a487a184a1a381a081))).map Grid.toRows)
private def box17503_8_gram1014_run0 : Option (Grid 11) := box17503_8_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1014_run0_eq : (box17503_8_gram1012_right.bind (run row17503Orientation.signs 8 0x95a893a89276a943a251725121a093a8a25121a0a94397a175a193814381a251a94121a091a851a850a891a487a184a1a381a081)) = box17503_8_gram1014_run0 := by decide +kernel

private def box17503_8_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1014_run0.bind (run row17503Orientation.signs 8 0x95a893a89276a943a251725121a093a8a25121a0a94397a175a193814381a251a94121a0))).map Grid.toRows)
private def box17503_8_gram1014_run8 : Option (Grid 11) := box17503_8_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1014_run8_eq : (box17503_8_gram1014_run0.bind (run row17503Orientation.signs 8 0x95a893a89276a943a251725121a093a8a25121a0a94397a175a193814381a251a94121a0)) = box17503_8_gram1014_run8 := by decide +kernel

private def box17503_8_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1014_run8.bind (run row17503Orientation.signs 8 0x95a893a89276a943a251725121a093a8a25121a0))).map Grid.toRows)
private def box17503_8_gram1014_run16 : Option (Grid 11) := box17503_8_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1014_run16_eq : (box17503_8_gram1014_run8.bind (run row17503Orientation.signs 8 0x95a893a89276a943a251725121a093a8a25121a0)) = box17503_8_gram1014_run16 := by decide +kernel

private def box17503_8_gram1014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1014_run16.bind (run row17503Orientation.signs 2 0x95a893a8))).map Grid.toRows)
private def box17503_8_gram1014_run24 : Option (Grid 11) := box17503_8_gram1014_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1014_run24_eq : (box17503_8_gram1014_run16.bind (run row17503Orientation.signs 2 0x95a893a8)) = box17503_8_gram1014_run24 := by decide +kernel

private theorem box17503_8_gram1014_run : box17503_8_gram1012_right.bind (run row17503Orientation.signs 26 0x95a893a89276a943a251725121a093a8a25121a0a94397a175a193814381a251a94121a091a851a850a891a487a184a1a381a081) = box17503_8_gram1014_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x95a893a89276a943a251725121a093a8a25121a0a94397a175a193814381a251a94121a091a851a850a891a487a184a1a381a081 box17503_8_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x95a893a89276a943a251725121a093a8a25121a0a94397a175a193814381a251a94121a0 box17503_8_gram1014_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x95a893a89276a943a251725121a093a8a25121a0 box17503_8_gram1014_run16_eq (box17503_8_gram1014_run24_eq)))

private def box17503_8_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1014_run24 0 0 8 10 (-90792309011071) false).map Grid.toRows)
private def box17503_8_gram1014_left : Option (Grid 11) := box17503_8_gram1014_leftRows.map Grid.ofRows
private theorem box17503_8_gram1014_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1014_run24 0 0 8 10 (-90792309011071) false = box17503_8_gram1014_left := by decide +kernel

private def box17503_8_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1014_run24 0 0 8 10 (-90792309011071) true).map Grid.toRows)
private def box17503_8_gram1014_right : Option (Grid 11) := box17503_8_gram1014_rightRows.map Grid.ofRows
private theorem box17503_8_gram1014_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1014_run24 0 0 8 10 (-90792309011071) true = box17503_8_gram1014_right := by decide +kernel

private def box17503_8_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1014_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5829591a4a943954397a154a192a14381a251725193a853a851a8a985a94384a1a381))).map Grid.toRows)
private def box17503_8_gram1015_run0 : Option (Grid 11) := box17503_8_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1015_run0_eq : (box17503_8_gram1014_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5829591a4a943954397a154a192a14381a251725193a853a851a8a985a94384a1a381)) = box17503_8_gram1015_run0 := by decide +kernel

private def box17503_8_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1015_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5829591a4a943954397a154a192a14381a251))).map Grid.toRows)
private def box17503_8_gram1015_run8 : Option (Grid 11) := box17503_8_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1015_run8_eq : (box17503_8_gram1015_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5829591a4a943954397a154a192a14381a251)) = box17503_8_gram1015_run8 := by decide +kernel

private def box17503_8_gram1015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1015_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a58295))).map Grid.toRows)
private def box17503_8_gram1015_run16 : Option (Grid 11) := box17503_8_gram1015_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1015_run16_eq : (box17503_8_gram1015_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a58295)) = box17503_8_gram1015_run16 := by decide +kernel

private theorem box17503_8_gram1015_run : box17503_8_gram1014_left.bind (run row17503Orientation.signs 22 0x312021a932a8927682a5829591a4a943954397a154a192a14381a251725193a853a851a8a985a94384a1a381) = box17503_8_gram1015_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a932a8927682a5829591a4a943954397a154a192a14381a251725193a853a851a8a985a94384a1a381 box17503_8_gram1015_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a5829591a4a943954397a154a192a14381a251 box17503_8_gram1015_run8_eq (box17503_8_gram1015_run16_eq))

def box17503_8_gram1015 : Tree 11 := .close 22 0x312021a932a8927682a5829591a4a943954397a154a192a14381a251725193a853a851a8a985a94384a1a381
private theorem box17503_8_gram1015_checked : box17503_8_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1014_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1015_run (by decide +kernel)

private def box17503_8_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1014_right.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a853a891a851a8a9859184908487a3a943905284a192a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_8_gram1016_run0 : Option (Grid 11) := box17503_8_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1016_run0_eq : (box17503_8_gram1014_right.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a853a891a851a8a9859184908487a3a943905284a192a140a1a381a081a25121a0)) = box17503_8_gram1016_run0 := by decide +kernel

private def box17503_8_gram1016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1016_run0.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a853a891a851a8a9859184908487a3a943))).map Grid.toRows)
private def box17503_8_gram1016_run8 : Option (Grid 11) := box17503_8_gram1016_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1016_run8_eq : (box17503_8_gram1016_run0.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a853a891a851a8a9859184908487a3a943)) = box17503_8_gram1016_run8 := by decide +kernel

private def box17503_8_gram1016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1016_run8.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a8))).map Grid.toRows)
private def box17503_8_gram1016_run16 : Option (Grid 11) := box17503_8_gram1016_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1016_run16_eq : (box17503_8_gram1016_run8.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a8)) = box17503_8_gram1016_run16 := by decide +kernel

private def box17503_8_gram1016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1016_run16.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381))).map Grid.toRows)
private def box17503_8_gram1016_run24 : Option (Grid 11) := box17503_8_gram1016_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1016_run24_eq : (box17503_8_gram1016_run16.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381)) = box17503_8_gram1016_run24 := by decide +kernel

private def box17503_8_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1016_run24.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_8_gram1016_run32 : Option (Grid 11) := box17503_8_gram1016_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1016_run32_eq : (box17503_8_gram1016_run24.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_8_gram1016_run32 := by decide +kernel

private theorem box17503_8_gram1016_run : box17503_8_gram1014_right.bind (run row17503Orientation.signs 34 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a853a891a851a8a9859184908487a3a943905284a192a140a1a381a081a25121a0) = box17503_8_gram1016_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a853a891a851a8a9859184908487a3a943905284a192a140a1a381a081a25121a0 box17503_8_gram1016_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a853a891a851a8a9859184908487a3a943 box17503_8_gram1016_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a8 box17503_8_gram1016_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a7729692768295954354a192a142a14381 box17503_8_gram1016_run24_eq (box17503_8_gram1016_run32_eq))))

def box17503_8_gram1016 : Tree 11 := .close 34 0x429882a7729692768295954354a192a142a14381a25172514251a94121a0918097a893a853a891a851a8a9859184908487a3a943905284a192a140a1a381a081a25121a0
private theorem box17503_8_gram1016_checked : box17503_8_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1014_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1016_run (by decide +kernel)

def box17503_8_gram1014 : Tree 11 := .split 26 0x95a893a89276a943a251725121a093a8a25121a0a94397a175a193814381a251a94121a091a851a850a891a487a184a1a381a081 8 10 (-90792309011071) box17503_8_gram1015 box17503_8_gram1016
private theorem box17503_8_gram1014_checked : box17503_8_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1012_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1014_run box17503_8_gram1014_left_eq box17503_8_gram1014_right_eq box17503_8_gram1015_checked box17503_8_gram1016_checked

def box17503_8_gram1012 : Tree 11 := .split 20 0xa25121a0a25121a0a25121a091a8a985954354a14381a081a251a03153a851a884a1a38193818031 1 10 (116038005602420) box17503_8_gram1013 box17503_8_gram1014
private theorem box17503_8_gram1012_checked : box17503_8_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1011_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1012_run box17503_8_gram1012_left_eq box17503_8_gram1012_right_eq box17503_8_gram1013_checked box17503_8_gram1014_checked

private def box17503_8_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1011_right.bind (run row17503Orientation.signs 8 0x519895a8954354a190a19381a94153a891a851a84381a08184318031))).map Grid.toRows)
private def box17503_8_gram1017_run0 : Option (Grid 11) := box17503_8_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1017_run0_eq : (box17503_8_gram1011_right.bind (run row17503Orientation.signs 8 0x519895a8954354a190a19381a94153a891a851a84381a08184318031)) = box17503_8_gram1017_run0 := by decide +kernel

private def box17503_8_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1017_run0.bind (run row17503Orientation.signs 6 0x519895a8954354a190a19381))).map Grid.toRows)
private def box17503_8_gram1017_run8 : Option (Grid 11) := box17503_8_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1017_run8_eq : (box17503_8_gram1017_run0.bind (run row17503Orientation.signs 6 0x519895a8954354a190a19381)) = box17503_8_gram1017_run8 := by decide +kernel

private theorem box17503_8_gram1017_run : box17503_8_gram1011_right.bind (run row17503Orientation.signs 14 0x519895a8954354a190a19381a94153a891a851a84381a08184318031) = box17503_8_gram1017_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x519895a8954354a190a19381a94153a891a851a84381a08184318031 box17503_8_gram1017_run0_eq (box17503_8_gram1017_run8_eq)

private def box17503_8_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1017_run8 0 0 1 10 (116038005602420) false).map Grid.toRows)
private def box17503_8_gram1017_left : Option (Grid 11) := box17503_8_gram1017_leftRows.map Grid.ofRows
private theorem box17503_8_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1017_run8 0 0 1 10 (116038005602420) false = box17503_8_gram1017_left := by decide +kernel

private def box17503_8_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1017_run8 0 0 1 10 (116038005602420) true).map Grid.toRows)
private def box17503_8_gram1017_right : Option (Grid 11) := box17503_8_gram1017_rightRows.map Grid.ofRows
private theorem box17503_8_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1017_run8 0 0 1 10 (116038005602420) true = box17503_8_gram1017_right := by decide +kernel

private def box17503_8_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1017_left.bind (run row17503Orientation.signs 8 0x829592a1a251215050a85043a0414031438195a851a884a1a941))).map Grid.toRows)
private def box17503_8_gram1018_run0 : Option (Grid 11) := box17503_8_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1018_run0_eq : (box17503_8_gram1017_left.bind (run row17503Orientation.signs 8 0x829592a1a251215050a85043a0414031438195a851a884a1a941)) = box17503_8_gram1018_run0 := by decide +kernel

private def box17503_8_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1018_run0.bind (run row17503Orientation.signs 5 0x829592a1a251215050a8))).map Grid.toRows)
private def box17503_8_gram1018_run8 : Option (Grid 11) := box17503_8_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1018_run8_eq : (box17503_8_gram1018_run0.bind (run row17503Orientation.signs 5 0x829592a1a251215050a8)) = box17503_8_gram1018_run8 := by decide +kernel

private theorem box17503_8_gram1018_run : box17503_8_gram1017_left.bind (run row17503Orientation.signs 13 0x829592a1a251215050a85043a0414031438195a851a884a1a941) = box17503_8_gram1018_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x829592a1a251215050a85043a0414031438195a851a884a1a941 box17503_8_gram1018_run0_eq (box17503_8_gram1018_run8_eq)

private def box17503_8_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1018_run8 0 0 8 10 (-90792309011071) false).map Grid.toRows)
private def box17503_8_gram1018_left : Option (Grid 11) := box17503_8_gram1018_leftRows.map Grid.ofRows
private theorem box17503_8_gram1018_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1018_run8 0 0 8 10 (-90792309011071) false = box17503_8_gram1018_left := by decide +kernel

private def box17503_8_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1018_run8 0 0 8 10 (-90792309011071) true).map Grid.toRows)
private def box17503_8_gram1018_right : Option (Grid 11) := box17503_8_gram1018_rightRows.map Grid.ofRows
private theorem box17503_8_gram1018_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1018_run8 0 0 8 10 (-90792309011071) true = box17503_8_gram1018_right := by decide +kernel

private def box17503_8_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1018_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121305198329591a475a192a19381a251215095a853a891a851a850a8a985a381))).map Grid.toRows)
private def box17503_8_gram1019_run0 : Option (Grid 11) := box17503_8_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1019_run0_eq : (box17503_8_gram1018_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121305198329591a475a192a19381a251215095a853a891a851a850a8a985a381)) = box17503_8_gram1019_run0 := by decide +kernel

private def box17503_8_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1019_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121305198329591a475a192a19381a251))).map Grid.toRows)
private def box17503_8_gram1019_run8 : Option (Grid 11) := box17503_8_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1019_run8_eq : (box17503_8_gram1019_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121305198329591a475a192a19381a251)) = box17503_8_gram1019_run8 := by decide +kernel

private def box17503_8_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1019_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941))).map Grid.toRows)
private def box17503_8_gram1019_run16 : Option (Grid 11) := box17503_8_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1019_run16_eq : (box17503_8_gram1019_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941)) = box17503_8_gram1019_run16 := by decide +kernel

private theorem box17503_8_gram1019_run : box17503_8_gram1018_left.bind (run row17503Orientation.signs 24 0x321032a921a9927697a1a2517251a94121305198329591a475a192a19381a251215095a853a891a851a850a8a985a381) = box17503_8_gram1019_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a9927697a1a2517251a94121305198329591a475a192a19381a251215095a853a891a851a850a8a985a381 box17503_8_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927697a1a2517251a94121305198329591a475a192a19381a251 box17503_8_gram1019_run8_eq (box17503_8_gram1019_run16_eq))

def box17503_8_gram1019 : Tree 11 := .close 24 0x321032a921a9927697a1a2517251a94121305198329591a475a192a19381a251215095a853a891a851a850a8a985a381
private theorem box17503_8_gram1019_checked : box17503_8_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1018_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1019_run (by decide +kernel)

private def box17503_8_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1018_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a25172513251a9412130321032a86598729682a5829591a497a175a154a192a1a25121a095a853a851a8a985a285a381a081))).map Grid.toRows)
private def box17503_8_gram1020_run0 : Option (Grid 11) := box17503_8_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1020_run0_eq : (box17503_8_gram1018_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a25172513251a9412130321032a86598729682a5829591a497a175a154a192a1a25121a095a853a851a8a985a285a381a081)) = box17503_8_gram1020_run0 := by decide +kernel

private def box17503_8_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1020_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a25172513251a9412130321032a86598729682a5829591a497a175a154a192a1a251))).map Grid.toRows)
private def box17503_8_gram1020_run8 : Option (Grid 11) := box17503_8_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1020_run8_eq : (box17503_8_gram1020_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a25172513251a9412130321032a86598729682a5829591a497a175a154a192a1a251)) = box17503_8_gram1020_run8 := by decide +kernel

private def box17503_8_gram1020_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1020_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a25172513251a9412130321032a865987296))).map Grid.toRows)
private def box17503_8_gram1020_run16 : Option (Grid 11) := box17503_8_gram1020_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1020_run16_eq : (box17503_8_gram1020_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a25172513251a9412130321032a865987296)) = box17503_8_gram1020_run16 := by decide +kernel

private def box17503_8_gram1020_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1020_run16.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a251))).map Grid.toRows)
private def box17503_8_gram1020_run24 : Option (Grid 11) := box17503_8_gram1020_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1020_run24_eq : (box17503_8_gram1020_run16.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a251)) = box17503_8_gram1020_run24 := by decide +kernel

private def box17503_8_gram1020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1020_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_8_gram1020_run32 : Option (Grid 11) := box17503_8_gram1020_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1020_run32_eq : (box17503_8_gram1020_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_8_gram1020_run32 := by decide +kernel

private theorem box17503_8_gram1020_run : box17503_8_gram1018_right.bind (run row17503Orientation.signs 33 0x21766194645365926372615292a14351a25172513251a9412130321032a86598729682a5829591a497a175a154a192a1a25121a095a853a851a8a985a285a381a081) = box17503_8_gram1020_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21766194645365926372615292a14351a25172513251a9412130321032a86598729682a5829591a497a175a154a192a1a25121a095a853a851a8a985a285a381a081 box17503_8_gram1020_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194645365926372615292a14351a25172513251a9412130321032a86598729682a5829591a497a175a154a192a1a251 box17503_8_gram1020_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194645365926372615292a14351a25172513251a9412130321032a865987296 box17503_8_gram1020_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194645365926372615292a14351a251 box17503_8_gram1020_run24_eq (box17503_8_gram1020_run32_eq))))

def box17503_8_gram1020 : Tree 11 := .close 33 0x21766194645365926372615292a14351a25172513251a9412130321032a86598729682a5829591a497a175a154a192a1a25121a095a853a851a8a985a285a381a081
private theorem box17503_8_gram1020_checked : box17503_8_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1018_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1020_run (by decide +kernel)

def box17503_8_gram1018 : Tree 11 := .split 13 0x829592a1a251215050a85043a0414031438195a851a884a1a941 8 10 (-90792309011071) box17503_8_gram1019 box17503_8_gram1020
private theorem box17503_8_gram1018_checked : box17503_8_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1017_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1018_run box17503_8_gram1018_left_eq box17503_8_gram1018_right_eq box17503_8_gram1019_checked box17503_8_gram1020_checked

private def box17503_8_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1017_right.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1938190814351a94153a891a861a851a8519891a484a154a170a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1021_run0 : Option (Grid 11) := box17503_8_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run0_eq : (box17503_8_gram1017_right.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1938190814351a94153a891a861a851a8519891a484a154a170a140a1a381a081)) = box17503_8_gram1021_run0 := by decide +kernel

private def box17503_8_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run0.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1938190814351a94153a891a861a851a8))).map Grid.toRows)
private def box17503_8_gram1021_run8 : Option (Grid 11) := box17503_8_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run8_eq : (box17503_8_gram1021_run0.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1938190814351a94153a891a861a851a8)) = box17503_8_gram1021_run8 := by decide +kernel

private def box17503_8_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run8.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1))).map Grid.toRows)
private def box17503_8_gram1021_run16 : Option (Grid 11) := box17503_8_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run16_eq : (box17503_8_gram1021_run8.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1)) = box17503_8_gram1021_run16 := by decide +kernel

private def box17503_8_gram1021_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run16.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a251))).map Grid.toRows)
private def box17503_8_gram1021_run24 : Option (Grid 11) := box17503_8_gram1021_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run24_eq : (box17503_8_gram1021_run16.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a251)) = box17503_8_gram1021_run24 := by decide +kernel

private def box17503_8_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run24.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a28550436052657143514031))).map Grid.toRows)
private def box17503_8_gram1021_run32 : Option (Grid 11) := box17503_8_gram1021_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run32_eq : (box17503_8_gram1021_run24.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a28550436052657143514031)) = box17503_8_gram1021_run32 := by decide +kernel

private def box17503_8_gram1021_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run32.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a251403164802150))).map Grid.toRows)
private def box17503_8_gram1021_run40 : Option (Grid 11) := box17503_8_gram1021_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run40_eq : (box17503_8_gram1021_run32.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a251403164802150)) = box17503_8_gram1021_run40 := by decide +kernel

private def box17503_8_gram1021_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run40.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a25142516480213032958694))).map Grid.toRows)
private def box17503_8_gram1021_run48 : Option (Grid 11) := box17503_8_gram1021_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run48_eq : (box17503_8_gram1021_run40.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a25142516480213032958694)) = box17503_8_gram1021_run48 := by decide +kernel

private def box17503_8_gram1021_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run48.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a5829561946052))).map Grid.toRows)
private def box17503_8_gram1021_run56 : Option (Grid 11) := box17503_8_gram1021_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run56_eq : (box17503_8_gram1021_run48.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120321032a84296907682a5829561946052)) = box17503_8_gram1021_run56 := by decide +kernel

private def box17503_8_gram1021_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run56.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120))).map Grid.toRows)
private def box17503_8_gram1021_run64 : Option (Grid 11) := box17503_8_gram1021_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run64_eq : (box17503_8_gram1021_run56.bind (run row17503Orientation.signs 8 0x605250426081657150616521869021306120)) = box17503_8_gram1021_run64 := by decide +kernel

private def box17503_8_gram1021_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1021_run64.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_8_gram1021_run72 : Option (Grid 11) := box17503_8_gram1021_run72Rows.map Grid.ofRows
private theorem box17503_8_gram1021_run72_eq : (box17503_8_gram1021_run64.bind (run row17503Orientation.signs 1 0x6052)) = box17503_8_gram1021_run72 := by decide +kernel

private theorem box17503_8_gram1021_run : box17503_8_gram1017_right.bind (run row17503Orientation.signs 73 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1938190814351a94153a891a861a851a8519891a484a154a170a140a1a381a081) = box17503_8_gram1021_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1938190814351a94153a891a861a851a8519891a484a154a170a140a1a381a081 box17503_8_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1938190814351a94153a891a861a851a8 box17503_8_gram1021_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1 box17503_8_gram1021_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a251 box17503_8_gram1021_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a28550436052657143514031 box17503_8_gram1021_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a251403164802150 box17503_8_gram1021_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a25142516480213032958694 box17503_8_gram1021_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x605250426081657150616521869021306120321032a84296907682a5829561946052 box17503_8_gram1021_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x605250426081657150616521869021306120 box17503_8_gram1021_run64_eq (box17503_8_gram1021_run72_eq)))))))))

def box17503_8_gram1021 : Tree 11 := .close 73 0x605250426081657150616521869021306120321032a84296907682a582956194605292a16571a251425164802130329586946194605292a16571a25140316480215061203210a2855043605265714351403182956194504375a154a192a14351a2514031215064a995a85198504397a154a1938190814351a94153a891a861a851a8519891a484a154a170a140a1a381a081
private theorem box17503_8_gram1021_checked : box17503_8_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1017_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1021_run (by decide +kernel)

def box17503_8_gram1017 : Tree 11 := .split 14 0x519895a8954354a190a19381a94153a891a851a84381a08184318031 1 10 (116038005602420) box17503_8_gram1018 box17503_8_gram1021
private theorem box17503_8_gram1017_checked : box17503_8_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1011_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1017_run box17503_8_gram1017_left_eq box17503_8_gram1017_right_eq box17503_8_gram1018_checked box17503_8_gram1021_checked

def box17503_8_gram1011 : Tree 11 := .split 1 0x9031 1 8 (185849149819938) box17503_8_gram1012 box17503_8_gram1017
private theorem box17503_8_gram1011_checked : box17503_8_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1010_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1011_run box17503_8_gram1011_left_eq box17503_8_gram1011_right_eq box17503_8_gram1012_checked box17503_8_gram1017_checked

private def box17503_8_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1010_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_8_gram1022_run0 : Option (Grid 11) := box17503_8_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1022_run0_eq : (box17503_8_gram1010_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_8_gram1022_run0 := by decide +kernel

private theorem box17503_8_gram1022_run : box17503_8_gram1010_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_8_gram1022_run0 :=
  box17503_8_gram1022_run0_eq

private def box17503_8_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1022_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1022_left : Option (Grid 11) := box17503_8_gram1022_leftRows.map Grid.ofRows
private theorem box17503_8_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1022_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1022_left := by decide +kernel

private def box17503_8_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1022_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1022_right : Option (Grid 11) := box17503_8_gram1022_rightRows.map Grid.ofRows
private theorem box17503_8_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1022_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1022_right := by decide +kernel

private def box17503_8_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1022_left.bind (run row17503Orientation.signs 8 0xa285a94382a093a8a285a94382a075a14381a081a25151a8a08384a1a38193818031))).map Grid.toRows)
private def box17503_8_gram1023_run0 : Option (Grid 11) := box17503_8_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1023_run0_eq : (box17503_8_gram1022_left.bind (run row17503Orientation.signs 8 0xa285a94382a093a8a285a94382a075a14381a081a25151a8a08384a1a38193818031)) = box17503_8_gram1023_run0 := by decide +kernel

private def box17503_8_gram1023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1023_run0.bind (run row17503Orientation.signs 8 0xa285a94382a093a8a285a94382a075a14381))).map Grid.toRows)
private def box17503_8_gram1023_run8 : Option (Grid 11) := box17503_8_gram1023_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1023_run8_eq : (box17503_8_gram1023_run0.bind (run row17503Orientation.signs 8 0xa285a94382a093a8a285a94382a075a14381)) = box17503_8_gram1023_run8 := by decide +kernel

private def box17503_8_gram1023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1023_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_8_gram1023_run16 : Option (Grid 11) := box17503_8_gram1023_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1023_run16_eq : (box17503_8_gram1023_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_8_gram1023_run16 := by decide +kernel

private theorem box17503_8_gram1023_run : box17503_8_gram1022_left.bind (run row17503Orientation.signs 17 0xa285a94382a093a8a285a94382a075a14381a081a25151a8a08384a1a38193818031) = box17503_8_gram1023_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285a94382a093a8a285a94382a075a14381a081a25151a8a08384a1a38193818031 box17503_8_gram1023_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285a94382a093a8a285a94382a075a14381 box17503_8_gram1023_run8_eq (box17503_8_gram1023_run16_eq))

private def box17503_8_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1023_run16 0 0 1 10 (116038005602420) false).map Grid.toRows)
private def box17503_8_gram1023_left : Option (Grid 11) := box17503_8_gram1023_leftRows.map Grid.ofRows
private theorem box17503_8_gram1023_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1023_run16 0 0 1 10 (116038005602420) false = box17503_8_gram1023_left := by decide +kernel

private def box17503_8_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1023_run16 0 0 1 10 (116038005602420) true).map Grid.toRows)
private def box17503_8_gram1023_right : Option (Grid 11) := box17503_8_gram1023_rightRows.map Grid.ofRows
private theorem box17503_8_gram1023_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1023_run16 0 0 1 10 (116038005602420) true = box17503_8_gram1023_right := by decide +kernel

private def box17503_8_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1023_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a993a892769184a94397a184a154a1a381a081725121a0))).map Grid.toRows)
private def box17503_8_gram1024_run0 : Option (Grid 11) := box17503_8_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1024_run0_eq : (box17503_8_gram1023_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a993a892769184a94397a184a154a1a381a081725121a0)) = box17503_8_gram1024_run0 := by decide +kernel

private def box17503_8_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1024_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a993a892769184))).map Grid.toRows)
private def box17503_8_gram1024_run8 : Option (Grid 11) := box17503_8_gram1024_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1024_run8_eq : (box17503_8_gram1024_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a993a892769184)) = box17503_8_gram1024_run8 := by decide +kernel

private def box17503_8_gram1024_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1024_run8.bind (run row17503Orientation.signs 3 0x439292a142a1))).map Grid.toRows)
private def box17503_8_gram1024_run16 : Option (Grid 11) := box17503_8_gram1024_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1024_run16_eq : (box17503_8_gram1024_run8.bind (run row17503Orientation.signs 3 0x439292a142a1)) = box17503_8_gram1024_run16 := by decide +kernel

private theorem box17503_8_gram1024_run : box17503_8_gram1023_left.bind (run row17503Orientation.signs 19 0x439292a142a1a251425121a0321021a993a892769184a94397a184a154a1a381a081725121a0) = box17503_8_gram1024_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x439292a142a1a251425121a0321021a993a892769184a94397a184a154a1a381a081725121a0 box17503_8_gram1024_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x439292a142a1a251425121a0321021a993a892769184 box17503_8_gram1024_run8_eq (box17503_8_gram1024_run16_eq))

def box17503_8_gram1024 : Tree 11 := .close 19 0x439292a142a1a251425121a0321021a993a892769184a94397a184a154a1a381a081725121a0
private theorem box17503_8_gram1024_checked : box17503_8_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1023_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1024_run (by decide +kernel)

private def box17503_8_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1023_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a14381725121a093a89184a94384a1a381a081))).map Grid.toRows)
private def box17503_8_gram1025_run0 : Option (Grid 11) := box17503_8_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1025_run0_eq : (box17503_8_gram1023_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a14381725121a093a89184a94384a1a381a081)) = box17503_8_gram1025_run0 := by decide +kernel

private def box17503_8_gram1025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1025_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a14381))).map Grid.toRows)
private def box17503_8_gram1025_run8 : Option (Grid 11) := box17503_8_gram1025_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1025_run8_eq : (box17503_8_gram1025_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a94397a14381)) = box17503_8_gram1025_run8 := by decide +kernel

private theorem box17503_8_gram1025_run : box17503_8_gram1023_right.bind (run row17503Orientation.signs 16 0x321032a921a993a89276a94397a14381725121a093a89184a94384a1a381a081) = box17503_8_gram1025_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a89276a94397a14381725121a093a89184a94384a1a381a081 box17503_8_gram1025_run0_eq (box17503_8_gram1025_run8_eq)

def box17503_8_gram1025 : Tree 11 := .close 16 0x321032a921a993a89276a94397a14381725121a093a89184a94384a1a381a081
private theorem box17503_8_gram1025_checked : box17503_8_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1023_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1025_run (by decide +kernel)

def box17503_8_gram1023 : Tree 11 := .split 17 0xa285a94382a093a8a285a94382a075a14381a081a25151a8a08384a1a38193818031 1 10 (116038005602420) box17503_8_gram1024 box17503_8_gram1025
private theorem box17503_8_gram1023_checked : box17503_8_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1022_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1023_run box17503_8_gram1023_left_eq box17503_8_gram1023_right_eq box17503_8_gram1024_checked box17503_8_gram1025_checked

private def box17503_8_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1022_right.bind (run row17503Orientation.signs 8 0x954354a1903153a891a851a8a381938143818031))).map Grid.toRows)
private def box17503_8_gram1026_run0 : Option (Grid 11) := box17503_8_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1026_run0_eq : (box17503_8_gram1022_right.bind (run row17503Orientation.signs 8 0x954354a1903153a891a851a8a381938143818031)) = box17503_8_gram1026_run0 := by decide +kernel

private def box17503_8_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1026_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_8_gram1026_run8 : Option (Grid 11) := box17503_8_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1026_run8_eq : (box17503_8_gram1026_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_8_gram1026_run8 := by decide +kernel

private theorem box17503_8_gram1026_run : box17503_8_gram1022_right.bind (run row17503Orientation.signs 10 0x954354a1903153a891a851a8a381938143818031) = box17503_8_gram1026_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a1903153a891a851a8a381938143818031 box17503_8_gram1026_run0_eq (box17503_8_gram1026_run8_eq)

private def box17503_8_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1026_run8 0 0 1 10 (116038005602420) false).map Grid.toRows)
private def box17503_8_gram1026_left : Option (Grid 11) := box17503_8_gram1026_leftRows.map Grid.ofRows
private theorem box17503_8_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1026_run8 0 0 1 10 (116038005602420) false = box17503_8_gram1026_left := by decide +kernel

private def box17503_8_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1026_run8 0 0 1 10 (116038005602420) true).map Grid.toRows)
private def box17503_8_gram1026_right : Option (Grid 11) := box17503_8_gram1026_rightRows.map Grid.ofRows
private theorem box17503_8_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1026_run8 0 0 1 10 (116038005602420) true = box17503_8_gram1026_right := by decide +kernel

private def box17503_8_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1026_left.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a0954375a154a14381a25121a093a851a850a897a184a140a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_8_gram1027_run0 : Option (Grid 11) := box17503_8_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1027_run0_eq : (box17503_8_gram1026_left.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a0954375a154a14381a25121a093a851a850a897a184a140a1a381a081a251a941a031)) = box17503_8_gram1027_run0 := by decide +kernel

private def box17503_8_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1027_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a0954375a154a14381a25121a093a851a850a8))).map Grid.toRows)
private def box17503_8_gram1027_run8 : Option (Grid 11) := box17503_8_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1027_run8_eq : (box17503_8_gram1027_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a0954375a154a14381a25121a093a851a850a8)) = box17503_8_gram1027_run8 := by decide +kernel

private def box17503_8_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1027_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a09543))).map Grid.toRows)
private def box17503_8_gram1027_run16 : Option (Grid 11) := box17503_8_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1027_run16_eq : (box17503_8_gram1027_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a09543)) = box17503_8_gram1027_run16 := by decide +kernel

private def box17503_8_gram1027_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1027_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a25172514251))).map Grid.toRows)
private def box17503_8_gram1027_run24 : Option (Grid 11) := box17503_8_gram1027_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1027_run24_eq : (box17503_8_gram1027_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a25172514251)) = box17503_8_gram1027_run24 := by decide +kernel

private def box17503_8_gram1027_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1027_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0))).map Grid.toRows)
private def box17503_8_gram1027_run32 : Option (Grid 11) := box17503_8_gram1027_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1027_run32_eq : (box17503_8_gram1027_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0)) = box17503_8_gram1027_run32 := by decide +kernel

private def box17503_8_gram1027_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1027_run32.bind (run row17503Orientation.signs 8 0x3210325421544293924393a842989276))).map Grid.toRows)
private def box17503_8_gram1027_run40 : Option (Grid 11) := box17503_8_gram1027_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1027_run40_eq : (box17503_8_gram1027_run32.bind (run row17503Orientation.signs 8 0x3210325421544293924393a842989276)) = box17503_8_gram1027_run40 := by decide +kernel

private theorem box17503_8_gram1027_run : box17503_8_gram1026_left.bind (run row17503Orientation.signs 48 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a0954375a154a14381a25121a093a851a850a897a184a140a1a381a081a251a941a031) = box17503_8_gram1027_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a0954375a154a14381a25121a093a851a850a897a184a140a1a381a081a251a941a031 box17503_8_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a0954375a154a14381a25121a093a851a850a8 box17503_8_gram1027_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a09543 box17503_8_gram1027_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a25172514251 box17503_8_gram1027_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0 box17503_8_gram1027_run32_eq (box17503_8_gram1027_run40_eq)))))

def box17503_8_gram1027 : Tree 11 := .close 48 0x3210325421544293924393a84298927682a58295a94342a14381a251725121a0849032109276905292a1a2517251425121a095a89276a943a251725121a0954375a154a14381a25121a093a851a850a897a184a140a1a381a081a251a941a031
private theorem box17503_8_gram1027_checked : box17503_8_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1026_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1027_run (by decide +kernel)

private def box17503_8_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1026_right.bind (run row17503Orientation.signs 8 0x829592a1a25121a095a893a84381a251a94191a851a891a484a1a381a081a031))).map Grid.toRows)
private def box17503_8_gram1028_run0 : Option (Grid 11) := box17503_8_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1028_run0_eq : (box17503_8_gram1026_right.bind (run row17503Orientation.signs 8 0x829592a1a25121a095a893a84381a251a94191a851a891a484a1a381a081a031)) = box17503_8_gram1028_run0 := by decide +kernel

private def box17503_8_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1028_run0.bind (run row17503Orientation.signs 8 0x829592a1a25121a095a893a84381a251))).map Grid.toRows)
private def box17503_8_gram1028_run8 : Option (Grid 11) := box17503_8_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1028_run8_eq : (box17503_8_gram1028_run0.bind (run row17503Orientation.signs 8 0x829592a1a25121a095a893a84381a251)) = box17503_8_gram1028_run8 := by decide +kernel

private theorem box17503_8_gram1028_run : box17503_8_gram1026_right.bind (run row17503Orientation.signs 16 0x829592a1a25121a095a893a84381a251a94191a851a891a484a1a381a081a031) = box17503_8_gram1028_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x829592a1a25121a095a893a84381a251a94191a851a891a484a1a381a081a031 box17503_8_gram1028_run0_eq (box17503_8_gram1028_run8_eq)

private def box17503_8_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1028_run8 0 0 8 10 (-78169460715396) false).map Grid.toRows)
private def box17503_8_gram1028_left : Option (Grid 11) := box17503_8_gram1028_leftRows.map Grid.ofRows
private theorem box17503_8_gram1028_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1028_run8 0 0 8 10 (-78169460715396) false = box17503_8_gram1028_left := by decide +kernel

private def box17503_8_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1028_run8 0 0 8 10 (-78169460715396) true).map Grid.toRows)
private def box17503_8_gram1028_right : Option (Grid 11) := box17503_8_gram1028_rightRows.map Grid.ofRows
private theorem box17503_8_gram1028_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1028_run8 0 0 8 10 (-78169460715396) true = box17503_8_gram1028_right := by decide +kernel

private def box17503_8_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1028_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a5829591a497a175a192a1a25121a095a891a851a8a985a285a943a381a081a25121a0))).map Grid.toRows)
private def box17503_8_gram1029_run0 : Option (Grid 11) := box17503_8_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1029_run0_eq : (box17503_8_gram1028_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a5829591a497a175a192a1a25121a095a891a851a8a985a285a943a381a081a25121a0)) = box17503_8_gram1029_run0 := by decide +kernel

private def box17503_8_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1029_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a5829591a497a175a192a1a25121a095a891a8))).map Grid.toRows)
private def box17503_8_gram1029_run8 : Option (Grid 11) := box17503_8_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1029_run8_eq : (box17503_8_gram1029_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a5829591a497a175a192a1a25121a095a891a8)) = box17503_8_gram1029_run8 := by decide +kernel

private def box17503_8_gram1029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1029_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a58295))).map Grid.toRows)
private def box17503_8_gram1029_run16 : Option (Grid 11) := box17503_8_gram1029_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1029_run16_eq : (box17503_8_gram1029_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a58295)) = box17503_8_gram1029_run16 := by decide +kernel

private def box17503_8_gram1029_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1029_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251))).map Grid.toRows)
private def box17503_8_gram1029_run24 : Option (Grid 11) := box17503_8_gram1029_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1029_run24_eq : (box17503_8_gram1029_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251)) = box17503_8_gram1029_run24 := by decide +kernel

private theorem box17503_8_gram1029_run : box17503_8_gram1028_left.bind (run row17503Orientation.signs 32 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a5829591a497a175a192a1a25121a095a891a851a8a985a285a943a381a081a25121a0) = box17503_8_gram1029_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a5829591a497a175a192a1a25121a095a891a851a8a985a285a943a381a081a25121a0 box17503_8_gram1029_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a5829591a497a175a192a1a25121a095a891a8 box17503_8_gram1029_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a58295 box17503_8_gram1029_run16_eq (box17503_8_gram1029_run24_eq)))

def box17503_8_gram1029 : Tree 11 := .close 32 0x21a7219772969276976297a192a1a2517251a9412130321032a8729682a5829591a497a175a192a1a25121a095a891a851a8a985a285a943a381a081a25121a0
private theorem box17503_8_gram1029_checked : box17503_8_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1028_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1029_run (by decide +kernel)

private def box17503_8_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1028_right.bind (run row17503Orientation.signs 8 0x927697a192a1a25172512130321032a882a5829591a475a192a1a25121a095a851a8a985a381a081))).map Grid.toRows)
private def box17503_8_gram1030_run0 : Option (Grid 11) := box17503_8_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1030_run0_eq : (box17503_8_gram1028_right.bind (run row17503Orientation.signs 8 0x927697a192a1a25172512130321032a882a5829591a475a192a1a25121a095a851a8a985a381a081)) = box17503_8_gram1030_run0 := by decide +kernel

private def box17503_8_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1030_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a25172512130321032a882a5829591a475a1))).map Grid.toRows)
private def box17503_8_gram1030_run8 : Option (Grid 11) := box17503_8_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1030_run8_eq : (box17503_8_gram1030_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a25172512130321032a882a5829591a475a1)) = box17503_8_gram1030_run8 := by decide +kernel

private def box17503_8_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1030_run8.bind (run row17503Orientation.signs 4 0x927697a192a1a251))).map Grid.toRows)
private def box17503_8_gram1030_run16 : Option (Grid 11) := box17503_8_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1030_run16_eq : (box17503_8_gram1030_run8.bind (run row17503Orientation.signs 4 0x927697a192a1a251)) = box17503_8_gram1030_run16 := by decide +kernel

private theorem box17503_8_gram1030_run : box17503_8_gram1028_right.bind (run row17503Orientation.signs 20 0x927697a192a1a25172512130321032a882a5829591a475a192a1a25121a095a851a8a985a381a081) = box17503_8_gram1030_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927697a192a1a25172512130321032a882a5829591a475a192a1a25121a095a851a8a985a381a081 box17503_8_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a25172512130321032a882a5829591a475a1 box17503_8_gram1030_run8_eq (box17503_8_gram1030_run16_eq))

def box17503_8_gram1030 : Tree 11 := .close 20 0x927697a192a1a25172512130321032a882a5829591a475a192a1a25121a095a851a8a985a381a081
private theorem box17503_8_gram1030_checked : box17503_8_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1028_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1030_run (by decide +kernel)

def box17503_8_gram1028 : Tree 11 := .split 16 0x829592a1a25121a095a893a84381a251a94191a851a891a484a1a381a081a031 8 10 (-78169460715396) box17503_8_gram1029 box17503_8_gram1030
private theorem box17503_8_gram1028_checked : box17503_8_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1026_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1028_run box17503_8_gram1028_left_eq box17503_8_gram1028_right_eq box17503_8_gram1029_checked box17503_8_gram1030_checked

def box17503_8_gram1026 : Tree 11 := .split 10 0x954354a1903153a891a851a8a381938143818031 1 10 (116038005602420) box17503_8_gram1027 box17503_8_gram1028
private theorem box17503_8_gram1026_checked : box17503_8_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1022_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1026_run box17503_8_gram1026_left_eq box17503_8_gram1026_right_eq box17503_8_gram1027_checked box17503_8_gram1028_checked

def box17503_8_gram1022 : Tree 11 := .split 1 0xa941 1 8 (185849149819938) box17503_8_gram1023 box17503_8_gram1026
private theorem box17503_8_gram1022_checked : box17503_8_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1010_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1022_run box17503_8_gram1022_left_eq box17503_8_gram1022_right_eq box17503_8_gram1023_checked box17503_8_gram1026_checked

def box17503_8_gram1010 : Tree 11 := .split 4 0x938191a891a451a4 8 10 (-84480884863233) box17503_8_gram1011 box17503_8_gram1022
theorem box17503_8_gram1010_checked : box17503_8_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram996_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1010_run box17503_8_gram1010_left_eq box17503_8_gram1010_right_eq box17503_8_gram1011_checked box17503_8_gram1022_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
