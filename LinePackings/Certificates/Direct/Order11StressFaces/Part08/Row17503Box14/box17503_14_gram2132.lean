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
private def box17503_14_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2131_left.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_14_gram2132_run0 : Option (Grid 11) := box17503_14_gram2132_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2132_run0_eq : (box17503_14_gram2131_left.bind (run row17503Orientation.signs 1 0x9041)) = box17503_14_gram2132_run0 := by decide +kernel

private theorem box17503_14_gram2132_run : box17503_14_gram2131_left.bind (run row17503Orientation.signs 1 0x9041) = box17503_14_gram2132_run0 :=
  box17503_14_gram2132_run0_eq

private def box17503_14_gram2132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2132_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2132_left : Option (Grid 11) := box17503_14_gram2132_leftRows.map Grid.ofRows
private theorem box17503_14_gram2132_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2132_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2132_left := by decide +kernel

private def box17503_14_gram2132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2132_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2132_right : Option (Grid 11) := box17503_14_gram2132_rightRows.map Grid.ofRows
private theorem box17503_14_gram2132_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2132_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2132_right := by decide +kernel

private theorem box17503_14_gram2133_run : box17503_14_gram2132_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2132_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2132_left

private def box17503_14_gram2133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2132_left 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2133_left : Option (Grid 11) := box17503_14_gram2133_leftRows.map Grid.ofRows
private theorem box17503_14_gram2133_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2132_left 0 0 1 8 (188687280159868) false = box17503_14_gram2133_left := by decide +kernel

private def box17503_14_gram2133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2132_left 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2133_right : Option (Grid 11) := box17503_14_gram2133_rightRows.map Grid.ofRows
private theorem box17503_14_gram2133_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2132_left 0 0 1 8 (188687280159868) true = box17503_14_gram2133_right := by decide +kernel

private def box17503_14_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2133_left.bind (run row17503Orientation.signs 5 0x938187a39183a3818031))).map Grid.toRows)
private def box17503_14_gram2134_run0 : Option (Grid 11) := box17503_14_gram2134_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2134_run0_eq : (box17503_14_gram2133_left.bind (run row17503Orientation.signs 5 0x938187a39183a3818031)) = box17503_14_gram2134_run0 := by decide +kernel

private theorem box17503_14_gram2134_run : box17503_14_gram2133_left.bind (run row17503Orientation.signs 5 0x938187a39183a3818031) = box17503_14_gram2134_run0 :=
  box17503_14_gram2134_run0_eq

private def box17503_14_gram2134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2134_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2134_left : Option (Grid 11) := box17503_14_gram2134_leftRows.map Grid.ofRows
private theorem box17503_14_gram2134_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2134_run0 0 0 1 10 (132860030457040) false = box17503_14_gram2134_left := by decide +kernel

private def box17503_14_gram2134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2134_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2134_right : Option (Grid 11) := box17503_14_gram2134_rightRows.map Grid.ofRows
private theorem box17503_14_gram2134_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2134_run0 0 0 1 10 (132860030457040) true = box17503_14_gram2134_right := by decide +kernel

private def box17503_14_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2134_left.bind (run row17503Orientation.signs 8 0x213093a832544251a941918393a854a14381a94153a851a843989184918387a184a1a381))).map Grid.toRows)
private def box17503_14_gram2135_run0 : Option (Grid 11) := box17503_14_gram2135_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2135_run0_eq : (box17503_14_gram2134_left.bind (run row17503Orientation.signs 8 0x213093a832544251a941918393a854a14381a94153a851a843989184918387a184a1a381)) = box17503_14_gram2135_run0 := by decide +kernel

private def box17503_14_gram2135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2135_run0.bind (run row17503Orientation.signs 8 0x213093a832544251a941918393a854a14381a941))).map Grid.toRows)
private def box17503_14_gram2135_run8 : Option (Grid 11) := box17503_14_gram2135_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2135_run8_eq : (box17503_14_gram2135_run0.bind (run row17503Orientation.signs 8 0x213093a832544251a941918393a854a14381a941)) = box17503_14_gram2135_run8 := by decide +kernel

private def box17503_14_gram2135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2135_run8.bind (run row17503Orientation.signs 2 0x213093a8))).map Grid.toRows)
private def box17503_14_gram2135_run16 : Option (Grid 11) := box17503_14_gram2135_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2135_run16_eq : (box17503_14_gram2135_run8.bind (run row17503Orientation.signs 2 0x213093a8)) = box17503_14_gram2135_run16 := by decide +kernel

private theorem box17503_14_gram2135_run : box17503_14_gram2134_left.bind (run row17503Orientation.signs 18 0x213093a832544251a941918393a854a14381a94153a851a843989184918387a184a1a381) = box17503_14_gram2135_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x213093a832544251a941918393a854a14381a94153a851a843989184918387a184a1a381 box17503_14_gram2135_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x213093a832544251a941918393a854a14381a941 box17503_14_gram2135_run8_eq (box17503_14_gram2135_run16_eq))

private def box17503_14_gram2135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2135_run16 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2135_left : Option (Grid 11) := box17503_14_gram2135_leftRows.map Grid.ofRows
private theorem box17503_14_gram2135_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2135_run16 0 0 8 10 (-21905282244464) false = box17503_14_gram2135_left := by decide +kernel

private def box17503_14_gram2135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2135_run16 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2135_right : Option (Grid 11) := box17503_14_gram2135_rightRows.map Grid.ofRows
private theorem box17503_14_gram2135_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2135_run16 0 0 8 10 (-21905282244464) true = box17503_14_gram2135_right := by decide +kernel

private def box17503_14_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2135_left.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a192a14381a2514251a94195a893a853a851a870a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2136_run0 : Option (Grid 11) := box17503_14_gram2136_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run0_eq : (box17503_14_gram2135_left.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a192a14381a2514251a94195a893a853a851a870a89184918384a140a1a381a081)) = box17503_14_gram2136_run0 := by decide +kernel

private def box17503_14_gram2136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run0.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a192a14381a2514251a94195a893a853a8))).map Grid.toRows)
private def box17503_14_gram2136_run8 : Option (Grid 11) := box17503_14_gram2136_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run8_eq : (box17503_14_gram2136_run0.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a192a14381a2514251a94195a893a853a8)) = box17503_14_gram2136_run8 := by decide +kernel

private def box17503_14_gram2136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run8.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a1))).map Grid.toRows)
private def box17503_14_gram2136_run16 : Option (Grid 11) := box17503_14_gram2136_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run16_eq : (box17503_14_gram2136_run8.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a1)) = box17503_14_gram2136_run16 := by decide +kernel

private def box17503_14_gram2136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run16.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a8))).map Grid.toRows)
private def box17503_14_gram2136_run24 : Option (Grid 11) := box17503_14_gram2136_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run24_eq : (box17503_14_gram2136_run16.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a8)) = box17503_14_gram2136_run24 := by decide +kernel

private def box17503_14_gram2136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run24.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941))).map Grid.toRows)
private def box17503_14_gram2136_run32 : Option (Grid 11) := box17503_14_gram2136_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run32_eq : (box17503_14_gram2136_run24.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941)) = box17503_14_gram2136_run32 := by decide +kernel

private def box17503_14_gram2136_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run32.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a9417296))).map Grid.toRows)
private def box17503_14_gram2136_run40 : Option (Grid 11) := box17503_14_gram2136_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run40_eq : (box17503_14_gram2136_run32.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a9417296)) = box17503_14_gram2136_run40 := by decide +kernel

private def box17503_14_gram2136_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run40.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a4))).map Grid.toRows)
private def box17503_14_gram2136_run48 : Option (Grid 11) := box17503_14_gram2136_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run48_eq : (box17503_14_gram2136_run40.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a4)) = box17503_14_gram2136_run48 := by decide +kernel

private def box17503_14_gram2136_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run48.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4))).map Grid.toRows)
private def box17503_14_gram2136_run56 : Option (Grid 11) := box17503_14_gram2136_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run56_eq : (box17503_14_gram2136_run48.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4)) = box17503_14_gram2136_run56 := by decide +kernel

private def box17503_14_gram2136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run56.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251))).map Grid.toRows)
private def box17503_14_gram2136_run64 : Option (Grid 11) := box17503_14_gram2136_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run64_eq : (box17503_14_gram2136_run56.bind (run row17503Orientation.signs 8 0x905290a19251a941a04195a850a8a098409891a490629251)) = box17503_14_gram2136_run64 := by decide +kernel

private def box17503_14_gram2136_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2136_run64.bind (run row17503Orientation.signs 4 0x905290a19251a941))).map Grid.toRows)
private def box17503_14_gram2136_run72 : Option (Grid 11) := box17503_14_gram2136_run72Rows.map Grid.ofRows
private theorem box17503_14_gram2136_run72_eq : (box17503_14_gram2136_run64.bind (run row17503Orientation.signs 4 0x905290a19251a941)) = box17503_14_gram2136_run72 := by decide +kernel

private theorem box17503_14_gram2136_run : box17503_14_gram2135_left.bind (run row17503Orientation.signs 76 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a192a14381a2514251a94195a893a853a851a870a89184918384a140a1a381a081) = box17503_14_gram2136_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a192a14381a2514251a94195a893a853a851a870a89184918384a140a1a381a081 box17503_14_gram2136_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a192a14381a2514251a94195a893a853a8 box17503_14_gram2136_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a1 box17503_14_gram2136_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a8 box17503_14_gram2136_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941 box17503_14_gram2136_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a9417296 box17503_14_gram2136_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a4 box17503_14_gram2136_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4 box17503_14_gram2136_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x905290a19251a941a04195a850a8a098409891a490629251 box17503_14_gram2136_run64_eq (box17503_14_gram2136_run72_eq)))))))))

def box17503_14_gram2136 : Tree 11 := .close 76 0x905290a19251a941a04195a850a8a098409891a490629251a94195418490a980918095a890a891a4607290629251a941a98095a8729691a49062a98097a8607290629251a941729691836072213097a893a872969251a941324097a8918392434251a941213093a89183a941324093a832549183954354a192a14381a2514251a94195a893a853a851a870a89184918384a140a1a381a081
private theorem box17503_14_gram2136_checked : box17503_14_gram2136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2135_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2136_run (by decide +kernel)

private def box17503_14_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2135_right.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a94195a875a893a853a851a850a8439861949184918387a184a140a1a381a0816120))).map Grid.toRows)
private def box17503_14_gram2137_run0 : Option (Grid 11) := box17503_14_gram2137_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2137_run0_eq : (box17503_14_gram2135_right.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a94195a875a893a853a851a850a8439861949184918387a184a140a1a381a0816120)) = box17503_14_gram2137_run0 := by decide +kernel

private def box17503_14_gram2137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2137_run0.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a94195a875a893a853a851a850a843986194))).map Grid.toRows)
private def box17503_14_gram2137_run8 : Option (Grid 11) := box17503_14_gram2137_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2137_run8_eq : (box17503_14_gram2137_run0.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a94195a875a893a853a851a850a843986194)) = box17503_14_gram2137_run8 := by decide +kernel

private def box17503_14_gram2137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2137_run8.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a941))).map Grid.toRows)
private def box17503_14_gram2137_run16 : Option (Grid 11) := box17503_14_gram2137_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2137_run16_eq : (box17503_14_gram2137_run8.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a941)) = box17503_14_gram2137_run16 := by decide +kernel

private def box17503_14_gram2137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2137_run16.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a8))).map Grid.toRows)
private def box17503_14_gram2137_run24 : Option (Grid 11) := box17503_14_gram2137_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2137_run24_eq : (box17503_14_gram2137_run16.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a8)) = box17503_14_gram2137_run24 := by decide +kernel

private def box17503_14_gram2137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2137_run24.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a84098))).map Grid.toRows)
private def box17503_14_gram2137_run32 : Option (Grid 11) := box17503_14_gram2137_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2137_run32_eq : (box17503_14_gram2137_run24.bind (run row17503Orientation.signs 8 0x40988094906240a192519541a041849095809180213091a84098)) = box17503_14_gram2137_run32 := by decide +kernel

private def box17503_14_gram2137_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2137_run32.bind (run row17503Orientation.signs 5 0x40988094906240a19251))).map Grid.toRows)
private def box17503_14_gram2137_run40 : Option (Grid 11) := box17503_14_gram2137_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2137_run40_eq : (box17503_14_gram2137_run32.bind (run row17503Orientation.signs 5 0x40988094906240a19251)) = box17503_14_gram2137_run40 := by decide +kernel

private theorem box17503_14_gram2137_run : box17503_14_gram2135_right.bind (run row17503Orientation.signs 45 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a94195a875a893a853a851a850a8439861949184918387a184a140a1a381a0816120) = box17503_14_gram2137_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a94195a875a893a853a851a850a8439861949184918387a184a140a1a381a0816120 box17503_14_gram2137_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a94195a875a893a853a851a850a843986194 box17503_14_gram2137_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a941 box17503_14_gram2137_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a8 box17503_14_gram2137_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x40988094906240a192519541a041849095809180213091a84098 box17503_14_gram2137_run32_eq (box17503_14_gram2137_run40_eq)))))

def box17503_14_gram2137 : Tree 11 := .close 45 0x40988094906240a192519541a041849095809180213091a8409890629251a941954192313240213091a890a832546054918354a165714251a94195a875a893a853a851a850a8439861949184918387a184a140a1a381a0816120
private theorem box17503_14_gram2137_checked : box17503_14_gram2137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2135_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2137_run (by decide +kernel)

def box17503_14_gram2135 : Tree 11 := .split 18 0x213093a832544251a941918393a854a14381a94153a851a843989184918387a184a1a381 8 10 (-21905282244464) box17503_14_gram2136 box17503_14_gram2137
private theorem box17503_14_gram2135_checked : box17503_14_gram2135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2134_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2135_run box17503_14_gram2135_left_eq box17503_14_gram2135_right_eq box17503_14_gram2136_checked box17503_14_gram2137_checked

private def box17503_14_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2134_right.bind (run row17503Orientation.signs 8 0x918393a8a941213032549183425193a854a14381a94153a851a851a49184918384a1a381))).map Grid.toRows)
private def box17503_14_gram2138_run0 : Option (Grid 11) := box17503_14_gram2138_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2138_run0_eq : (box17503_14_gram2134_right.bind (run row17503Orientation.signs 8 0x918393a8a941213032549183425193a854a14381a94153a851a851a49184918384a1a381)) = box17503_14_gram2138_run0 := by decide +kernel

private def box17503_14_gram2138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2138_run0.bind (run row17503Orientation.signs 8 0x918393a8a941213032549183425193a854a14381))).map Grid.toRows)
private def box17503_14_gram2138_run8 : Option (Grid 11) := box17503_14_gram2138_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2138_run8_eq : (box17503_14_gram2138_run0.bind (run row17503Orientation.signs 8 0x918393a8a941213032549183425193a854a14381)) = box17503_14_gram2138_run8 := by decide +kernel

private def box17503_14_gram2138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2138_run8.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_14_gram2138_run16 : Option (Grid 11) := box17503_14_gram2138_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2138_run16_eq : (box17503_14_gram2138_run8.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_14_gram2138_run16 := by decide +kernel

private theorem box17503_14_gram2138_run : box17503_14_gram2134_right.bind (run row17503Orientation.signs 18 0x918393a8a941213032549183425193a854a14381a94153a851a851a49184918384a1a381) = box17503_14_gram2138_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x918393a8a941213032549183425193a854a14381a94153a851a851a49184918384a1a381 box17503_14_gram2138_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x918393a8a941213032549183425193a854a14381 box17503_14_gram2138_run8_eq (box17503_14_gram2138_run16_eq))

private def box17503_14_gram2138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2138_run16 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2138_left : Option (Grid 11) := box17503_14_gram2138_leftRows.map Grid.ofRows
private theorem box17503_14_gram2138_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2138_run16 0 0 8 10 (-21905282244464) false = box17503_14_gram2138_left := by decide +kernel

private def box17503_14_gram2138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2138_run16 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2138_right : Option (Grid 11) := box17503_14_gram2138_rightRows.map Grid.ofRows
private theorem box17503_14_gram2138_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2138_run16 0 0 8 10 (-21905282244464) true = box17503_14_gram2138_right := by decide +kernel

private def box17503_14_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2138_left.bind (run row17503Orientation.signs 4 0x54a195a853a851a8))).map Grid.toRows)
private def box17503_14_gram2139_run0 : Option (Grid 11) := box17503_14_gram2139_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2139_run0_eq : (box17503_14_gram2138_left.bind (run row17503Orientation.signs 4 0x54a195a853a851a8)) = box17503_14_gram2139_run0 := by decide +kernel

private theorem box17503_14_gram2139_run : box17503_14_gram2138_left.bind (run row17503Orientation.signs 4 0x54a195a853a851a8) = box17503_14_gram2139_run0 :=
  box17503_14_gram2139_run0_eq

private def box17503_14_gram2139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2139_run0 0 0 1 8 (182698065279661) false).map Grid.toRows)
private def box17503_14_gram2139_left : Option (Grid 11) := box17503_14_gram2139_leftRows.map Grid.ofRows
private theorem box17503_14_gram2139_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2139_run0 0 0 1 8 (182698065279661) false = box17503_14_gram2139_left := by decide +kernel

private def box17503_14_gram2139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2139_run0 0 0 1 8 (182698065279661) true).map Grid.toRows)
private def box17503_14_gram2139_right : Option (Grid 11) := box17503_14_gram2139_rightRows.map Grid.ofRows
private theorem box17503_14_gram2139_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2139_run0 0 0 1 8 (182698065279661) true = box17503_14_gram2139_right := by decide +kernel

private def box17503_14_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2139_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941215051a850a89184954384a140a14381a0818031))).map Grid.toRows)
private def box17503_14_gram2140_run0 : Option (Grid 11) := box17503_14_gram2140_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2140_run0_eq : (box17503_14_gram2139_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941215051a850a89184954384a140a14381a0818031)) = box17503_14_gram2140_run0 := by decide +kernel

private def box17503_14_gram2140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2140_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a251a941215051a8))).map Grid.toRows)
private def box17503_14_gram2140_run8 : Option (Grid 11) := box17503_14_gram2140_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2140_run8_eq : (box17503_14_gram2140_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a251a941215051a8)) = box17503_14_gram2140_run8 := by decide +kernel

private theorem box17503_14_gram2140_run : box17503_14_gram2139_left.bind (run row17503Orientation.signs 15 0x8094905292a1a251a941215051a850a89184954384a140a14381a0818031) = box17503_14_gram2140_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a251a941215051a850a89184954384a140a14381a0818031 box17503_14_gram2140_run0_eq (box17503_14_gram2140_run8_eq)

def box17503_14_gram2140 : Tree 11 := .close 15 0x8094905292a1a251a941215051a850a89184954384a140a14381a0818031
private theorem box17503_14_gram2140_checked : box17503_14_gram2140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2139_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2140_run (by decide +kernel)

private def box17503_14_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2139_right.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2141_run0 : Option (Grid 11) := box17503_14_gram2141_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2141_run0_eq : (box17503_14_gram2139_right.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031)) = box17503_14_gram2141_run0 := by decide +kernel

private def box17503_14_gram2141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2141_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a89184))).map Grid.toRows)
private def box17503_14_gram2141_run8 : Option (Grid 11) := box17503_14_gram2141_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2141_run8_eq : (box17503_14_gram2141_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a89184)) = box17503_14_gram2141_run8 := by decide +kernel

private def box17503_14_gram2141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2141_run8.bind (run row17503Orientation.signs 4 0x80944093905292a1))).map Grid.toRows)
private def box17503_14_gram2141_run16 : Option (Grid 11) := box17503_14_gram2141_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2141_run16_eq : (box17503_14_gram2141_run8.bind (run row17503Orientation.signs 4 0x80944093905292a1)) = box17503_14_gram2141_run16 := by decide +kernel

private theorem box17503_14_gram2141_run : box17503_14_gram2139_right.bind (run row17503Orientation.signs 20 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031) = box17503_14_gram2141_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031 box17503_14_gram2141_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80944093905292a14381a251215093a851a890a850a89184 box17503_14_gram2141_run8_eq (box17503_14_gram2141_run16_eq))

def box17503_14_gram2141 : Tree 11 := .close 20 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031
private theorem box17503_14_gram2141_checked : box17503_14_gram2141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2139_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2141_run (by decide +kernel)

def box17503_14_gram2139 : Tree 11 := .split 4 0x54a195a853a851a8 1 8 (182698065279661) box17503_14_gram2140 box17503_14_gram2141
private theorem box17503_14_gram2139_checked : box17503_14_gram2139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2138_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2139_run box17503_14_gram2139_left_eq box17503_14_gram2139_right_eq box17503_14_gram2140_checked box17503_14_gram2141_checked

private def box17503_14_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2138_right.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120))).map Grid.toRows)
private def box17503_14_gram2142_run0 : Option (Grid 11) := box17503_14_gram2142_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2142_run0_eq : (box17503_14_gram2138_right.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120)) = box17503_14_gram2142_run0 := by decide +kernel

private def box17503_14_gram2142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2142_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251a94195a875a893a853a851a850a84398))).map Grid.toRows)
private def box17503_14_gram2142_run8 : Option (Grid 11) := box17503_14_gram2142_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2142_run8_eq : (box17503_14_gram2142_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251a94195a875a893a853a851a850a84398)) = box17503_14_gram2142_run8 := by decide +kernel

private def box17503_14_gram2142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2142_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251))).map Grid.toRows)
private def box17503_14_gram2142_run16 : Option (Grid 11) := box17503_14_gram2142_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2142_run16_eq : (box17503_14_gram2142_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251)) = box17503_14_gram2142_run16 := by decide +kernel

private def box17503_14_gram2142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2142_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a8))).map Grid.toRows)
private def box17503_14_gram2142_run24 : Option (Grid 11) := box17503_14_gram2142_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2142_run24_eq : (box17503_14_gram2142_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a8)) = box17503_14_gram2142_run24 := by decide +kernel

private def box17503_14_gram2142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2142_run24.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054))).map Grid.toRows)
private def box17503_14_gram2142_run32 : Option (Grid 11) := box17503_14_gram2142_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2142_run32_eq : (box17503_14_gram2142_run24.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054)) = box17503_14_gram2142_run32 := by decide +kernel

private def box17503_14_gram2142_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2142_run32.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a0418490958091802130))).map Grid.toRows)
private def box17503_14_gram2142_run40 : Option (Grid 11) := box17503_14_gram2142_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2142_run40_eq : (box17503_14_gram2142_run32.bind (run row17503Orientation.signs 8 0x8094905250a140a192519541a0418490958091802130)) = box17503_14_gram2142_run40 := by decide +kernel

private def box17503_14_gram2142_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2142_run40.bind (run row17503Orientation.signs 3 0x8094905250a1))).map Grid.toRows)
private def box17503_14_gram2142_run48 : Option (Grid 11) := box17503_14_gram2142_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2142_run48_eq : (box17503_14_gram2142_run40.bind (run row17503Orientation.signs 3 0x8094905250a1)) = box17503_14_gram2142_run48 := by decide +kernel

private theorem box17503_14_gram2142_run : box17503_14_gram2138_right.bind (run row17503Orientation.signs 51 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120) = box17503_14_gram2142_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120 box17503_14_gram2142_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251a94195a875a893a853a851a850a84398 box17503_14_gram2142_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251 box17503_14_gram2142_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a8 box17503_14_gram2142_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054 box17503_14_gram2142_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905250a140a192519541a0418490958091802130 box17503_14_gram2142_run40_eq (box17503_14_gram2142_run48_eq))))))

def box17503_14_gram2142 : Tree 11 := .close 51 0x8094905250a140a192519541a041849095809180213040989062925195413240213091a86054918392434251a9413240213093a891a890a83254918354a192a16571a2514251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120
private theorem box17503_14_gram2142_checked : box17503_14_gram2142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2138_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2142_run (by decide +kernel)

def box17503_14_gram2138 : Tree 11 := .split 18 0x918393a8a941213032549183425193a854a14381a94153a851a851a49184918384a1a381 8 10 (-21905282244464) box17503_14_gram2139 box17503_14_gram2142
private theorem box17503_14_gram2138_checked : box17503_14_gram2138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2134_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2138_run box17503_14_gram2138_left_eq box17503_14_gram2138_right_eq box17503_14_gram2139_checked box17503_14_gram2142_checked

def box17503_14_gram2134 : Tree 11 := .split 5 0x938187a39183a3818031 1 10 (132860030457040) box17503_14_gram2135 box17503_14_gram2138
private theorem box17503_14_gram2134_checked : box17503_14_gram2134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2133_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2134_run box17503_14_gram2134_left_eq box17503_14_gram2134_right_eq box17503_14_gram2135_checked box17503_14_gram2138_checked

private def box17503_14_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2133_right.bind (run row17503Orientation.signs 3 0x938191838031))).map Grid.toRows)
private def box17503_14_gram2143_run0 : Option (Grid 11) := box17503_14_gram2143_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2143_run0_eq : (box17503_14_gram2133_right.bind (run row17503Orientation.signs 3 0x938191838031)) = box17503_14_gram2143_run0 := by decide +kernel

private theorem box17503_14_gram2143_run : box17503_14_gram2133_right.bind (run row17503Orientation.signs 3 0x938191838031) = box17503_14_gram2143_run0 :=
  box17503_14_gram2143_run0_eq

private def box17503_14_gram2143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2143_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2143_left : Option (Grid 11) := box17503_14_gram2143_leftRows.map Grid.ofRows
private theorem box17503_14_gram2143_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2143_run0 0 0 1 10 (132860030457040) false = box17503_14_gram2143_left := by decide +kernel

private def box17503_14_gram2143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2143_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2143_right : Option (Grid 11) := box17503_14_gram2143_rightRows.map Grid.ofRows
private theorem box17503_14_gram2143_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2143_run0 0 0 1 10 (132860030457040) true = box17503_14_gram2143_right := by decide +kernel

private def box17503_14_gram2144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2143_left.bind (run row17503Orientation.signs 8 0x325491834251213093a891a832544251a94191a8a941918393a854a14381a94153a851a8918487a3918384a1a381))).map Grid.toRows)
private def box17503_14_gram2144_run0 : Option (Grid 11) := box17503_14_gram2144_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2144_run0_eq : (box17503_14_gram2143_left.bind (run row17503Orientation.signs 8 0x325491834251213093a891a832544251a94191a8a941918393a854a14381a94153a851a8918487a3918384a1a381)) = box17503_14_gram2144_run0 := by decide +kernel

private def box17503_14_gram2144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2144_run0.bind (run row17503Orientation.signs 8 0x325491834251213093a891a832544251a94191a8a941918393a854a14381))).map Grid.toRows)
private def box17503_14_gram2144_run8 : Option (Grid 11) := box17503_14_gram2144_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2144_run8_eq : (box17503_14_gram2144_run0.bind (run row17503Orientation.signs 8 0x325491834251213093a891a832544251a94191a8a941918393a854a14381)) = box17503_14_gram2144_run8 := by decide +kernel

private def box17503_14_gram2144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2144_run8.bind (run row17503Orientation.signs 7 0x325491834251213093a891a83254))).map Grid.toRows)
private def box17503_14_gram2144_run16 : Option (Grid 11) := box17503_14_gram2144_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2144_run16_eq : (box17503_14_gram2144_run8.bind (run row17503Orientation.signs 7 0x325491834251213093a891a83254)) = box17503_14_gram2144_run16 := by decide +kernel

private theorem box17503_14_gram2144_run : box17503_14_gram2143_left.bind (run row17503Orientation.signs 23 0x325491834251213093a891a832544251a94191a8a941918393a854a14381a94153a851a8918487a3918384a1a381) = box17503_14_gram2144_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x325491834251213093a891a832544251a94191a8a941918393a854a14381a94153a851a8918487a3918384a1a381 box17503_14_gram2144_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x325491834251213093a891a832544251a94191a8a941918393a854a14381 box17503_14_gram2144_run8_eq (box17503_14_gram2144_run16_eq))

private def box17503_14_gram2144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2144_run16 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2144_left : Option (Grid 11) := box17503_14_gram2144_leftRows.map Grid.ofRows
private theorem box17503_14_gram2144_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2144_run16 0 0 8 10 (-21905282244464) false = box17503_14_gram2144_left := by decide +kernel

private def box17503_14_gram2144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2144_run16 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2144_right : Option (Grid 11) := box17503_14_gram2144_rightRows.map Grid.ofRows
private theorem box17503_14_gram2144_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2144_run16 0 0 8 10 (-21905282244464) true = box17503_14_gram2144_right := by decide +kernel

private def box17503_14_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2144_left.bind (run row17503Orientation.signs 6 0x54a195a853a851a884a1a381))).map Grid.toRows)
private def box17503_14_gram2145_run0 : Option (Grid 11) := box17503_14_gram2145_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2145_run0_eq : (box17503_14_gram2144_left.bind (run row17503Orientation.signs 6 0x54a195a853a851a884a1a381)) = box17503_14_gram2145_run0 := by decide +kernel

private theorem box17503_14_gram2145_run : box17503_14_gram2144_left.bind (run row17503Orientation.signs 6 0x54a195a853a851a884a1a381) = box17503_14_gram2145_run0 :=
  box17503_14_gram2145_run0_eq

private def box17503_14_gram2145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2145_run0 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram2145_left : Option (Grid 11) := box17503_14_gram2145_leftRows.map Grid.ofRows
private theorem box17503_14_gram2145_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2145_run0 0 0 1 8 (194676495040075) false = box17503_14_gram2145_left := by decide +kernel

private def box17503_14_gram2145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2145_run0 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram2145_right : Option (Grid 11) := box17503_14_gram2145_rightRows.map Grid.ofRows
private theorem box17503_14_gram2145_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2145_run0 0 0 1 8 (194676495040075) true = box17503_14_gram2145_right := by decide +kernel

private def box17503_14_gram2146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2145_left.bind (run row17503Orientation.signs 8 0x809484934093905292a14381a251a9419541215093a851a890a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2146_run0 : Option (Grid 11) := box17503_14_gram2146_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2146_run0_eq : (box17503_14_gram2145_left.bind (run row17503Orientation.signs 8 0x809484934093905292a14381a251a9419541215093a851a890a850a8918484a140a1a381a0818031)) = box17503_14_gram2146_run0 := by decide +kernel

private def box17503_14_gram2146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2146_run0.bind (run row17503Orientation.signs 8 0x809484934093905292a14381a251a9419541215093a851a8))).map Grid.toRows)
private def box17503_14_gram2146_run8 : Option (Grid 11) := box17503_14_gram2146_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2146_run8_eq : (box17503_14_gram2146_run0.bind (run row17503Orientation.signs 8 0x809484934093905292a14381a251a9419541215093a851a8)) = box17503_14_gram2146_run8 := by decide +kernel

private def box17503_14_gram2146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2146_run8.bind (run row17503Orientation.signs 4 0x8094849340939052))).map Grid.toRows)
private def box17503_14_gram2146_run16 : Option (Grid 11) := box17503_14_gram2146_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2146_run16_eq : (box17503_14_gram2146_run8.bind (run row17503Orientation.signs 4 0x8094849340939052)) = box17503_14_gram2146_run16 := by decide +kernel

private theorem box17503_14_gram2146_run : box17503_14_gram2145_left.bind (run row17503Orientation.signs 20 0x809484934093905292a14381a251a9419541215093a851a890a850a8918484a140a1a381a0818031) = box17503_14_gram2146_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809484934093905292a14381a251a9419541215093a851a890a850a8918484a140a1a381a0818031 box17503_14_gram2146_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809484934093905292a14381a251a9419541215093a851a8 box17503_14_gram2146_run8_eq (box17503_14_gram2146_run16_eq))

def box17503_14_gram2146 : Tree 11 := .close 20 0x809484934093905292a14381a251a9419541215093a851a890a850a8918484a140a1a381a0818031
private theorem box17503_14_gram2146_checked : box17503_14_gram2146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2145_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2146_run (by decide +kernel)

private def box17503_14_gram2147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2145_right.bind (run row17503Orientation.signs 8 0x905292a1a251215095a890a850a8a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2147_run0 : Option (Grid 11) := box17503_14_gram2147_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2147_run0_eq : (box17503_14_gram2145_right.bind (run row17503Orientation.signs 8 0x905292a1a251215095a890a850a8a9439543a3814381a0818031)) = box17503_14_gram2147_run0 := by decide +kernel

private def box17503_14_gram2147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2147_run0.bind (run row17503Orientation.signs 5 0x905292a1a251215095a8))).map Grid.toRows)
private def box17503_14_gram2147_run8 : Option (Grid 11) := box17503_14_gram2147_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2147_run8_eq : (box17503_14_gram2147_run0.bind (run row17503Orientation.signs 5 0x905292a1a251215095a8)) = box17503_14_gram2147_run8 := by decide +kernel

private theorem box17503_14_gram2147_run : box17503_14_gram2145_right.bind (run row17503Orientation.signs 13 0x905292a1a251215095a890a850a8a9439543a3814381a0818031) = box17503_14_gram2147_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x905292a1a251215095a890a850a8a9439543a3814381a0818031 box17503_14_gram2147_run0_eq (box17503_14_gram2147_run8_eq)

def box17503_14_gram2147 : Tree 11 := .close 13 0x905292a1a251215095a890a850a8a9439543a3814381a0818031
private theorem box17503_14_gram2147_checked : box17503_14_gram2147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2145_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2147_run (by decide +kernel)

def box17503_14_gram2145 : Tree 11 := .split 6 0x54a195a853a851a884a1a381 1 8 (194676495040075) box17503_14_gram2146 box17503_14_gram2147
private theorem box17503_14_gram2145_checked : box17503_14_gram2145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2144_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2145_run box17503_14_gram2145_left_eq box17503_14_gram2145_right_eq box17503_14_gram2146_checked box17503_14_gram2147_checked

private def box17503_14_gram2148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2144_right.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251a941324095a875a893a891a851a850a84398619487a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram2148_run0 : Option (Grid 11) := box17503_14_gram2148_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2148_run0_eq : (box17503_14_gram2144_right.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251a941324095a875a893a891a851a850a84398619487a184a140a1a381a081a941)) = box17503_14_gram2148_run0 := by decide +kernel

private def box17503_14_gram2148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2148_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251a941324095a875a893a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram2148_run8 : Option (Grid 11) := box17503_14_gram2148_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2148_run8_eq : (box17503_14_gram2148_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251a941324095a875a893a891a851a850a8)) = box17503_14_gram2148_run8 := by decide +kernel

private def box17503_14_gram2148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2148_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251))).map Grid.toRows)
private def box17503_14_gram2148_run16 : Option (Grid 11) := box17503_14_gram2148_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2148_run16_eq : (box17503_14_gram2148_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251)) = box17503_14_gram2148_run16 := by decide +kernel

private def box17503_14_gram2148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2148_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a8))).map Grid.toRows)
private def box17503_14_gram2148_run24 : Option (Grid 11) := box17503_14_gram2148_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2148_run24_eq : (box17503_14_gram2148_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a8)) = box17503_14_gram2148_run24 := by decide +kernel

private def box17503_14_gram2148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2148_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493))).map Grid.toRows)
private def box17503_14_gram2148_run32 : Option (Grid 11) := box17503_14_gram2148_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2148_run32_eq : (box17503_14_gram2148_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493)) = box17503_14_gram2148_run32 := by decide +kernel

private def box17503_14_gram2148_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2148_run32.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a9809580))).map Grid.toRows)
private def box17503_14_gram2148_run40 : Option (Grid 11) := box17503_14_gram2148_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2148_run40_eq : (box17503_14_gram2148_run32.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a9809580)) = box17503_14_gram2148_run40 := by decide +kernel

private def box17503_14_gram2148_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2148_run40.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_14_gram2148_run48 : Option (Grid 11) := box17503_14_gram2148_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2148_run48_eq : (box17503_14_gram2148_run40.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_14_gram2148_run48 := by decide +kernel

private theorem box17503_14_gram2148_run : box17503_14_gram2144_right.bind (run row17503Orientation.signs 50 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251a941324095a875a893a891a851a850a84398619487a184a140a1a381a081a941) = box17503_14_gram2148_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251a941324095a875a893a891a851a850a84398619487a184a140a1a381a081a941 box17503_14_gram2148_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251a941324095a875a893a891a851a850a8 box17503_14_gram2148_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251 box17503_14_gram2148_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a8 box17503_14_gram2148_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493 box17503_14_gram2148_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a150a1a251a9419541a041a290a9809580 box17503_14_gram2148_run40_eq (box17503_14_gram2148_run48_eq))))))

def box17503_14_gram2148 : Tree 11 := .close 50 0x905292a150a1a251a9419541a041a290a98095809180215091a890a850a8a09840988493906243819251a9419541213093a891a890a860548493918354a192a16571a251a941324095a875a893a891a851a850a84398619487a184a140a1a381a081a941
private theorem box17503_14_gram2148_checked : box17503_14_gram2148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2144_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2148_run (by decide +kernel)

def box17503_14_gram2144 : Tree 11 := .split 23 0x325491834251213093a891a832544251a94191a8a941918393a854a14381a94153a851a8918487a3918384a1a381 8 10 (-21905282244464) box17503_14_gram2145 box17503_14_gram2148
private theorem box17503_14_gram2144_checked : box17503_14_gram2144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2143_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2144_run box17503_14_gram2144_left_eq box17503_14_gram2144_right_eq box17503_14_gram2145_checked box17503_14_gram2148_checked

private def box17503_14_gram2149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2143_right.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941918393a891a882a5a251a941918393a854a143815081a94191a851a851a4a381))).map Grid.toRows)
private def box17503_14_gram2149_run0 : Option (Grid 11) := box17503_14_gram2149_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2149_run0_eq : (box17503_14_gram2143_right.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941918393a891a882a5a251a941918393a854a143815081a94191a851a851a4a381)) = box17503_14_gram2149_run0 := by decide +kernel

private def box17503_14_gram2149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2149_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941918393a891a882a5a251a941918393a8))).map Grid.toRows)
private def box17503_14_gram2149_run8 : Option (Grid 11) := box17503_14_gram2149_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2149_run8_eq : (box17503_14_gram2149_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941918393a891a882a5a251a941918393a8)) = box17503_14_gram2149_run8 := by decide +kernel

private def box17503_14_gram2149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2149_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941))).map Grid.toRows)
private def box17503_14_gram2149_run16 : Option (Grid 11) := box17503_14_gram2149_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2149_run16_eq : (box17503_14_gram2149_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941)) = box17503_14_gram2149_run16 := by decide +kernel

private def box17503_14_gram2149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2149_run16.bind (run row17503Orientation.signs 2 0x91a89183))).map Grid.toRows)
private def box17503_14_gram2149_run24 : Option (Grid 11) := box17503_14_gram2149_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2149_run24_eq : (box17503_14_gram2149_run16.bind (run row17503Orientation.signs 2 0x91a89183)) = box17503_14_gram2149_run24 := by decide +kernel

private theorem box17503_14_gram2149_run : box17503_14_gram2143_right.bind (run row17503Orientation.signs 26 0x91a89183a94193a891a89183a94193a891a8a941918393a891a882a5a251a941918393a854a143815081a94191a851a851a4a381) = box17503_14_gram2149_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91a89183a94193a891a89183a94193a891a8a941918393a891a882a5a251a941918393a854a143815081a94191a851a851a4a381 box17503_14_gram2149_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91a89183a94193a891a89183a94193a891a8a941918393a891a882a5a251a941918393a8 box17503_14_gram2149_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91a89183a94193a891a89183a94193a891a8a941 box17503_14_gram2149_run16_eq (box17503_14_gram2149_run24_eq)))

private def box17503_14_gram2149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2149_run24 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2149_left : Option (Grid 11) := box17503_14_gram2149_leftRows.map Grid.ofRows
private theorem box17503_14_gram2149_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2149_run24 0 0 8 10 (-21905282244464) false = box17503_14_gram2149_left := by decide +kernel

private def box17503_14_gram2149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2149_run24 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2149_right : Option (Grid 11) := box17503_14_gram2149_rightRows.map Grid.ofRows
private theorem box17503_14_gram2149_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2149_run24 0 0 8 10 (-21905282244464) true = box17503_14_gram2149_right := by decide +kernel

private def box17503_14_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2149_left.bind (run row17503Orientation.signs 8 0x843043104098905295a850a8928584a140a1a081a9419541))).map Grid.toRows)
private def box17503_14_gram2150_run0 : Option (Grid 11) := box17503_14_gram2150_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2150_run0_eq : (box17503_14_gram2149_left.bind (run row17503Orientation.signs 8 0x843043104098905295a850a8928584a140a1a081a9419541)) = box17503_14_gram2150_run0 := by decide +kernel

private def box17503_14_gram2150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2150_run0.bind (run row17503Orientation.signs 4 0x8430431040989052))).map Grid.toRows)
private def box17503_14_gram2150_run8 : Option (Grid 11) := box17503_14_gram2150_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2150_run8_eq : (box17503_14_gram2150_run0.bind (run row17503Orientation.signs 4 0x8430431040989052)) = box17503_14_gram2150_run8 := by decide +kernel

private theorem box17503_14_gram2150_run : box17503_14_gram2149_left.bind (run row17503Orientation.signs 12 0x843043104098905295a850a8928584a140a1a081a9419541) = box17503_14_gram2150_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x843043104098905295a850a8928584a140a1a081a9419541 box17503_14_gram2150_run0_eq (box17503_14_gram2150_run8_eq)

def box17503_14_gram2150 : Tree 11 := .close 12 0x843043104098905295a850a8928584a140a1a081a9419541
private theorem box17503_14_gram2150_checked : box17503_14_gram2150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2149_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2150_run (by decide +kernel)

private def box17503_14_gram2151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2149_right.bind (run row17503Orientation.signs 8 0x84304310409890629251213095a891a892853254605454a165714251a941954175a853a891a851a850a84398619487a384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2151_run0 : Option (Grid 11) := box17503_14_gram2151_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2151_run0_eq : (box17503_14_gram2149_right.bind (run row17503Orientation.signs 8 0x84304310409890629251213095a891a892853254605454a165714251a941954175a853a891a851a850a84398619487a384a140a1a381a081)) = box17503_14_gram2151_run0 := by decide +kernel

private def box17503_14_gram2151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2151_run0.bind (run row17503Orientation.signs 8 0x84304310409890629251213095a891a892853254605454a165714251a941954175a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram2151_run8 : Option (Grid 11) := box17503_14_gram2151_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2151_run8_eq : (box17503_14_gram2151_run0.bind (run row17503Orientation.signs 8 0x84304310409890629251213095a891a892853254605454a165714251a941954175a853a891a851a8)) = box17503_14_gram2151_run8 := by decide +kernel

private def box17503_14_gram2151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2151_run8.bind (run row17503Orientation.signs 8 0x84304310409890629251213095a891a892853254605454a1))).map Grid.toRows)
private def box17503_14_gram2151_run16 : Option (Grid 11) := box17503_14_gram2151_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2151_run16_eq : (box17503_14_gram2151_run8.bind (run row17503Orientation.signs 8 0x84304310409890629251213095a891a892853254605454a1)) = box17503_14_gram2151_run16 := by decide +kernel

private def box17503_14_gram2151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2151_run16.bind (run row17503Orientation.signs 4 0x8430431040989062))).map Grid.toRows)
private def box17503_14_gram2151_run24 : Option (Grid 11) := box17503_14_gram2151_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2151_run24_eq : (box17503_14_gram2151_run16.bind (run row17503Orientation.signs 4 0x8430431040989062)) = box17503_14_gram2151_run24 := by decide +kernel

private theorem box17503_14_gram2151_run : box17503_14_gram2149_right.bind (run row17503Orientation.signs 28 0x84304310409890629251213095a891a892853254605454a165714251a941954175a853a891a851a850a84398619487a384a140a1a381a081) = box17503_14_gram2151_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84304310409890629251213095a891a892853254605454a165714251a941954175a853a891a851a850a84398619487a384a140a1a381a081 box17503_14_gram2151_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84304310409890629251213095a891a892853254605454a165714251a941954175a853a891a851a8 box17503_14_gram2151_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84304310409890629251213095a891a892853254605454a1 box17503_14_gram2151_run16_eq (box17503_14_gram2151_run24_eq)))

def box17503_14_gram2151 : Tree 11 := .close 28 0x84304310409890629251213095a891a892853254605454a165714251a941954175a853a891a851a850a84398619487a384a140a1a381a081
private theorem box17503_14_gram2151_checked : box17503_14_gram2151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2149_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2151_run (by decide +kernel)

def box17503_14_gram2149 : Tree 11 := .split 26 0x91a89183a94193a891a89183a94193a891a8a941918393a891a882a5a251a941918393a854a143815081a94191a851a851a4a381 8 10 (-21905282244464) box17503_14_gram2150 box17503_14_gram2151
private theorem box17503_14_gram2149_checked : box17503_14_gram2149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2143_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2149_run box17503_14_gram2149_left_eq box17503_14_gram2149_right_eq box17503_14_gram2150_checked box17503_14_gram2151_checked

def box17503_14_gram2143 : Tree 11 := .split 3 0x938191838031 1 10 (132860030457040) box17503_14_gram2144 box17503_14_gram2149
private theorem box17503_14_gram2143_checked : box17503_14_gram2143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2133_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2143_run box17503_14_gram2143_left_eq box17503_14_gram2143_right_eq box17503_14_gram2144_checked box17503_14_gram2149_checked

def box17503_14_gram2133 : Tree 11 := .split 0 0x0 1 8 (188687280159868) box17503_14_gram2134 box17503_14_gram2143
private theorem box17503_14_gram2133_checked : box17503_14_gram2133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2132_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2133_run box17503_14_gram2133_left_eq box17503_14_gram2133_right_eq box17503_14_gram2134_checked box17503_14_gram2143_checked

private def box17503_14_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2132_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938187a5918375a154a195a853a851a8918484a1a381))).map Grid.toRows)
private def box17503_14_gram2152_run0 : Option (Grid 11) := box17503_14_gram2152_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2152_run0_eq : (box17503_14_gram2132_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938187a5918375a154a195a853a851a8918484a1a381)) = box17503_14_gram2152_run0 := by decide +kernel

private def box17503_14_gram2152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2152_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938187a59183))).map Grid.toRows)
private def box17503_14_gram2152_run8 : Option (Grid 11) := box17503_14_gram2152_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2152_run8_eq : (box17503_14_gram2152_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938187a59183)) = box17503_14_gram2152_run8 := by decide +kernel

private def box17503_14_gram2152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2152_run8.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_14_gram2152_run16 : Option (Grid 11) := box17503_14_gram2152_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2152_run16_eq : (box17503_14_gram2152_run8.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_14_gram2152_run16 := by decide +kernel

private theorem box17503_14_gram2152_run : box17503_14_gram2132_right.bind (run row17503Orientation.signs 18 0x9183938191839381918393819183938187a5918375a154a195a853a851a8918484a1a381) = box17503_14_gram2152_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9183938191839381918393819183938187a5918375a154a195a853a851a8918484a1a381 box17503_14_gram2152_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9183938191839381918393819183938187a59183 box17503_14_gram2152_run8_eq (box17503_14_gram2152_run16_eq))

private def box17503_14_gram2152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2152_run16 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2152_left : Option (Grid 11) := box17503_14_gram2152_leftRows.map Grid.ofRows
private theorem box17503_14_gram2152_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2152_run16 0 0 1 8 (188687280159868) false = box17503_14_gram2152_left := by decide +kernel

private def box17503_14_gram2152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2152_run16 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2152_right : Option (Grid 11) := box17503_14_gram2152_rightRows.map Grid.ofRows
private theorem box17503_14_gram2152_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2152_run16 0 0 1 8 (188687280159868) true = box17503_14_gram2152_right := by decide +kernel

private def box17503_14_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2152_left.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a853a851a850a8439891843254918387a184a1a38193814381a0814251a9418031))).map Grid.toRows)
private def box17503_14_gram2153_run0 : Option (Grid 11) := box17503_14_gram2153_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run0_eq : (box17503_14_gram2152_left.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a853a851a850a8439891843254918387a184a1a38193814381a0814251a9418031)) = box17503_14_gram2153_run0 := by decide +kernel

private def box17503_14_gram2153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run0.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a853a851a850a8439891843254918387a1))).map Grid.toRows)
private def box17503_14_gram2153_run8 : Option (Grid 11) := box17503_14_gram2153_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run8_eq : (box17503_14_gram2153_run0.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a853a851a850a8439891843254918387a1)) = box17503_14_gram2153_run8 := by decide +kernel

private def box17503_14_gram2153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run8.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a8))).map Grid.toRows)
private def box17503_14_gram2153_run16 : Option (Grid 11) := box17503_14_gram2153_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run16_eq : (box17503_14_gram2153_run8.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a8)) = box17503_14_gram2153_run16 := by decide +kernel

private def box17503_14_gram2153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run16.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a832549183))).map Grid.toRows)
private def box17503_14_gram2153_run24 : Option (Grid 11) := box17503_14_gram2153_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run24_eq : (box17503_14_gram2153_run16.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a832549183)) = box17503_14_gram2153_run24 := by decide +kernel

private def box17503_14_gram2153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run24.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a861943254))).map Grid.toRows)
private def box17503_14_gram2153_run32 : Option (Grid 11) := box17503_14_gram2153_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run32_eq : (box17503_14_gram2153_run24.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a861943254)) = box17503_14_gram2153_run32 := by decide +kernel

private def box17503_14_gram2153_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run32.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a83254605491836571))).map Grid.toRows)
private def box17503_14_gram2153_run40 : Option (Grid 11) := box17503_14_gram2153_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run40_eq : (box17503_14_gram2153_run32.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a83254605491836571)) = box17503_14_gram2153_run40 := by decide +kernel

private def box17503_14_gram2153_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run40.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a94192316450))).map Grid.toRows)
private def box17503_14_gram2153_run48 : Option (Grid 11) := box17503_14_gram2153_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run48_eq : (box17503_14_gram2153_run40.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a94192316450)) = box17503_14_gram2153_run48 := by decide +kernel

private def box17503_14_gram2153_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run48.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a8))).map Grid.toRows)
private def box17503_14_gram2153_run56 : Option (Grid 11) := box17503_14_gram2153_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run56_eq : (box17503_14_gram2153_run48.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a8)) = box17503_14_gram2153_run56 := by decide +kernel

private def box17503_14_gram2153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run56.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a46054))).map Grid.toRows)
private def box17503_14_gram2153_run64 : Option (Grid 11) := box17503_14_gram2153_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run64_eq : (box17503_14_gram2153_run56.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a46054)) = box17503_14_gram2153_run64 := by decide +kernel

private def box17503_14_gram2153_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run64.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a98091806450))).map Grid.toRows)
private def box17503_14_gram2153_run72 : Option (Grid 11) := box17503_14_gram2153_run72Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run72_eq : (box17503_14_gram2153_run64.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a98091806450)) = box17503_14_gram2153_run72 := by decide +kernel

private def box17503_14_gram2153_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run72.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054))).map Grid.toRows)
private def box17503_14_gram2153_run80 : Option (Grid 11) := box17503_14_gram2153_run80Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run80_eq : (box17503_14_gram2153_run72.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054)) = box17503_14_gram2153_run80 := by decide +kernel

private def box17503_14_gram2153_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run80.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a98091803240))).map Grid.toRows)
private def box17503_14_gram2153_run88 : Option (Grid 11) := box17503_14_gram2153_run88Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run88_eq : (box17503_14_gram2153_run80.bind (run row17503Orientation.signs 8 0x906290a1a091a941a0419231a98091803240)) = box17503_14_gram2153_run88 := by decide +kernel

private def box17503_14_gram2153_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2153_run88.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_14_gram2153_run96 : Option (Grid 11) := box17503_14_gram2153_run96Rows.map Grid.ofRows
private theorem box17503_14_gram2153_run96_eq : (box17503_14_gram2153_run88.bind (run row17503Orientation.signs 1 0x9062)) = box17503_14_gram2153_run96 := by decide +kernel

private theorem box17503_14_gram2153_run : box17503_14_gram2152_left.bind (run row17503Orientation.signs 97 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a853a851a850a8439891843254918387a184a1a38193814381a0814251a9418031) = box17503_14_gram2153_run96 :=
  run_from_eq row17503Orientation.signs 8 89 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a853a851a850a8439891843254918387a184a1a38193814381a0814251a9418031 box17503_14_gram2153_run0_eq (run_from_eq row17503Orientation.signs 8 81 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a853a851a850a8439891843254918387a1 box17503_14_gram2153_run8_eq (run_from_eq row17503Orientation.signs 8 73 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a8 box17503_14_gram2153_run16_eq (run_from_eq row17503Orientation.signs 8 65 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a832549183 box17503_14_gram2153_run24_eq (run_from_eq row17503Orientation.signs 8 57 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a861943254 box17503_14_gram2153_run32_eq (run_from_eq row17503Orientation.signs 8 49 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a83254605491836571 box17503_14_gram2153_run40_eq (run_from_eq row17503Orientation.signs 8 41 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a94192316450 box17503_14_gram2153_run48_eq (run_from_eq row17503Orientation.signs 8 33 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a8 box17503_14_gram2153_run56_eq (run_from_eq row17503Orientation.signs 8 25 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a46054 box17503_14_gram2153_run64_eq (run_from_eq row17503Orientation.signs 8 17 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a98091806450 box17503_14_gram2153_run72_eq (run_from_eq row17503Orientation.signs 8 9 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054 box17503_14_gram2153_run80_eq (run_from_eq row17503Orientation.signs 8 1 0x906290a1a091a941a0419231a98091803240 box17503_14_gram2153_run88_eq (box17503_14_gram2153_run96_eq))))))))))))

def box17503_14_gram2153 : Tree 11 := .close 97 0x906290a1a091a941a0419231a9809180324021309310431090a84098429691a46054219390626571a9419231a9809180645032402130612093a890a8429691a4605490626571a9419231a9803240213091a842963254918390624251a941923164502130612093a891a832546054918365714251a9412130612093a891a86194325491834251a9416450213093a83254918354a1408165714251a941213075a893a853a851a850a8439891843254918387a184a1a38193814381a0814251a9418031
private theorem box17503_14_gram2153_checked : box17503_14_gram2153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2152_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2153_run (by decide +kernel)

private def box17503_14_gram2154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2152_right.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a850a8439861949184918387a184a140a1a38193814381a08150814251a9418031))).map Grid.toRows)
private def box17503_14_gram2154_run0 : Option (Grid 11) := box17503_14_gram2154_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run0_eq : (box17503_14_gram2152_right.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a850a8439861949184918387a184a140a1a38193814381a08150814251a9418031)) = box17503_14_gram2154_run0 := by decide +kernel

private def box17503_14_gram2154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2154_run0.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a850a8439861949184918387a184a140a1))).map Grid.toRows)
private def box17503_14_gram2154_run8 : Option (Grid 11) := box17503_14_gram2154_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run8_eq : (box17503_14_gram2154_run0.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a850a8439861949184918387a184a140a1)) = box17503_14_gram2154_run8 := by decide +kernel

private def box17503_14_gram2154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2154_run8.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a8))).map Grid.toRows)
private def box17503_14_gram2154_run16 : Option (Grid 11) := box17503_14_gram2154_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run16_eq : (box17503_14_gram2154_run8.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a8)) = box17503_14_gram2154_run16 := by decide +kernel

private def box17503_14_gram2154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2154_run16.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054))).map Grid.toRows)
private def box17503_14_gram2154_run24 : Option (Grid 11) := box17503_14_gram2154_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run24_eq : (box17503_14_gram2154_run16.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054)) = box17503_14_gram2154_run24 := by decide +kernel

private def box17503_14_gram2154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2154_run24.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a86194325491834251))).map Grid.toRows)
private def box17503_14_gram2154_run32 : Option (Grid 11) := box17503_14_gram2154_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run32_eq : (box17503_14_gram2154_run24.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a86194325491834251)) = box17503_14_gram2154_run32 := by decide +kernel

private def box17503_14_gram2154_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2154_run32.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a941))).map Grid.toRows)
private def box17503_14_gram2154_run40 : Option (Grid 11) := box17503_14_gram2154_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run40_eq : (box17503_14_gram2154_run32.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a941)) = box17503_14_gram2154_run40 := by decide +kernel

private def box17503_14_gram2154_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2154_run40.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a8))).map Grid.toRows)
private def box17503_14_gram2154_run48 : Option (Grid 11) := box17503_14_gram2154_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run48_eq : (box17503_14_gram2154_run40.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a8)) = box17503_14_gram2154_run48 := by decide +kernel

private def box17503_14_gram2154_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2154_run48.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098))).map Grid.toRows)
private def box17503_14_gram2154_run56 : Option (Grid 11) := box17503_14_gram2154_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run56_eq : (box17503_14_gram2154_run48.bind (run row17503Orientation.signs 8 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098)) = box17503_14_gram2154_run56 := by decide +kernel

private def box17503_14_gram2154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2154_run56.bind (run row17503Orientation.signs 7 0x905290a150a19251a9419541a041))).map Grid.toRows)
private def box17503_14_gram2154_run64 : Option (Grid 11) := box17503_14_gram2154_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2154_run64_eq : (box17503_14_gram2154_run56.bind (run row17503Orientation.signs 7 0x905290a150a19251a9419541a041)) = box17503_14_gram2154_run64 := by decide +kernel

private theorem box17503_14_gram2154_run : box17503_14_gram2152_right.bind (run row17503Orientation.signs 71 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a850a8439861949184918387a184a140a1a38193814381a08150814251a9418031) = box17503_14_gram2154_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a850a8439861949184918387a184a140a1a38193814381a08150814251a9418031 box17503_14_gram2154_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a850a8439861949184918387a184a140a1 box17503_14_gram2154_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a8 box17503_14_gram2154_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054 box17503_14_gram2154_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a86194325491834251 box17503_14_gram2154_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a941 box17503_14_gram2154_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a8 box17503_14_gram2154_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098 box17503_14_gram2154_run56_eq (box17503_14_gram2154_run64_eq))))))))

def box17503_14_gram2154 : Tree 11 := .close 71 0x905290a150a19251a9419541a041a9809580918091a890a850a8a0984098849390629251a9419541213093a891a890a8325460549183924365714251a9412130612093a891a861943254918342514051a94192316450213093a832546054918354a16571a94175a893a853a851a850a8439861949184918387a184a140a1a38193814381a08150814251a9418031
private theorem box17503_14_gram2154_checked : box17503_14_gram2154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2152_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2154_run (by decide +kernel)

def box17503_14_gram2152 : Tree 11 := .split 18 0x9183938191839381918393819183938187a5918375a154a195a853a851a8918484a1a381 1 8 (188687280159868) box17503_14_gram2153 box17503_14_gram2154
private theorem box17503_14_gram2152_checked : box17503_14_gram2152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2132_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2152_run box17503_14_gram2152_left_eq box17503_14_gram2152_right_eq box17503_14_gram2153_checked box17503_14_gram2154_checked

def box17503_14_gram2132 : Tree 11 := .split 1 0x9041 8 10 (-15741129565987) box17503_14_gram2133 box17503_14_gram2152
theorem box17503_14_gram2132_checked : box17503_14_gram2132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2131_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2132_run box17503_14_gram2132_left_eq box17503_14_gram2132_right_eq box17503_14_gram2133_checked box17503_14_gram2152_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
