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
private def box17503_14_gram2292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2291_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram2292_run0 : Option (Grid 11) := box17503_14_gram2292_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2292_run0_eq : (box17503_14_gram2291_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram2292_run0 := by decide +kernel

private theorem box17503_14_gram2292_run : box17503_14_gram2291_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram2292_run0 :=
  box17503_14_gram2292_run0_eq

private def box17503_14_gram2292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2292_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2292_left : Option (Grid 11) := box17503_14_gram2292_leftRows.map Grid.ofRows
private theorem box17503_14_gram2292_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2292_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram2292_left := by decide +kernel

private def box17503_14_gram2292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2292_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2292_right : Option (Grid 11) := box17503_14_gram2292_rightRows.map Grid.ofRows
private theorem box17503_14_gram2292_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2292_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram2292_right := by decide +kernel

private def box17503_14_gram2293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2292_left.bind (run row17503Orientation.signs 8 0x903153a884a591a454a19381a371a94191a851a891a4718387a1))).map Grid.toRows)
private def box17503_14_gram2293_run0 : Option (Grid 11) := box17503_14_gram2293_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2293_run0_eq : (box17503_14_gram2292_left.bind (run row17503Orientation.signs 8 0x903153a884a591a454a19381a371a94191a851a891a4718387a1)) = box17503_14_gram2293_run0 := by decide +kernel

private def box17503_14_gram2293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2293_run0.bind (run row17503Orientation.signs 5 0x903153a884a591a454a1))).map Grid.toRows)
private def box17503_14_gram2293_run8 : Option (Grid 11) := box17503_14_gram2293_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2293_run8_eq : (box17503_14_gram2293_run0.bind (run row17503Orientation.signs 5 0x903153a884a591a454a1)) = box17503_14_gram2293_run8 := by decide +kernel

private theorem box17503_14_gram2293_run : box17503_14_gram2292_left.bind (run row17503Orientation.signs 13 0x903153a884a591a454a19381a371a94191a851a891a4718387a1) = box17503_14_gram2293_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x903153a884a591a454a19381a371a94191a851a891a4718387a1 box17503_14_gram2293_run0_eq (box17503_14_gram2293_run8_eq)

private def box17503_14_gram2293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2293_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2293_left : Option (Grid 11) := box17503_14_gram2293_leftRows.map Grid.ofRows
private theorem box17503_14_gram2293_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2293_run8 0 0 1 8 (164730420639040) false = box17503_14_gram2293_left := by decide +kernel

private def box17503_14_gram2293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2293_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2293_right : Option (Grid 11) := box17503_14_gram2293_rightRows.map Grid.ofRows
private theorem box17503_14_gram2293_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2293_run8 0 0 1 8 (164730420639040) true = box17503_14_gram2293_right := by decide +kernel

private def box17503_14_gram2294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2293_left.bind (run row17503Orientation.signs 8 0x93a8a9439543438151a8504384a140a1a38143818031))).map Grid.toRows)
private def box17503_14_gram2294_run0 : Option (Grid 11) := box17503_14_gram2294_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2294_run0_eq : (box17503_14_gram2293_left.bind (run row17503Orientation.signs 8 0x93a8a9439543438151a8504384a140a1a38143818031)) = box17503_14_gram2294_run0 := by decide +kernel

private def box17503_14_gram2294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2294_run0.bind (run row17503Orientation.signs 3 0x93a8a9439543))).map Grid.toRows)
private def box17503_14_gram2294_run8 : Option (Grid 11) := box17503_14_gram2294_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2294_run8_eq : (box17503_14_gram2294_run0.bind (run row17503Orientation.signs 3 0x93a8a9439543)) = box17503_14_gram2294_run8 := by decide +kernel

private theorem box17503_14_gram2294_run : box17503_14_gram2293_left.bind (run row17503Orientation.signs 11 0x93a8a9439543438151a8504384a140a1a38143818031) = box17503_14_gram2294_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a9439543438151a8504384a140a1a38143818031 box17503_14_gram2294_run0_eq (box17503_14_gram2294_run8_eq)

private def box17503_14_gram2294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2294_run8 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2294_left : Option (Grid 11) := box17503_14_gram2294_leftRows.map Grid.ofRows
private theorem box17503_14_gram2294_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2294_run8 0 0 1 10 (157516641170946) false = box17503_14_gram2294_left := by decide +kernel

private def box17503_14_gram2294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2294_run8 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2294_right : Option (Grid 11) := box17503_14_gram2294_rightRows.map Grid.ofRows
private theorem box17503_14_gram2294_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2294_run8 0 0 1 10 (157516641170946) true = box17503_14_gram2294_right := by decide +kernel

private def box17503_14_gram2295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2294_left.bind (run row17503Orientation.signs 8 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943908182a095a893a8a285a943438182a093a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2295_run0 : Option (Grid 11) := box17503_14_gram2295_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2295_run0_eq : (box17503_14_gram2294_left.bind (run row17503Orientation.signs 8 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943908182a095a893a8a285a943438182a093a850a8a94384a140a1a381a081a251)) = box17503_14_gram2295_run0 := by decide +kernel

private def box17503_14_gram2295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2295_run0.bind (run row17503Orientation.signs 8 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943908182a095a893a8a285a943438182a0))).map Grid.toRows)
private def box17503_14_gram2295_run8 : Option (Grid 11) := box17503_14_gram2295_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2295_run8_eq : (box17503_14_gram2295_run0.bind (run row17503Orientation.signs 8 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943908182a095a893a8a285a943438182a0)) = box17503_14_gram2295_run8 := by decide +kernel

private def box17503_14_gram2295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2295_run8.bind (run row17503Orientation.signs 8 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943))).map Grid.toRows)
private def box17503_14_gram2295_run16 : Option (Grid 11) := box17503_14_gram2295_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2295_run16_eq : (box17503_14_gram2295_run8.bind (run row17503Orientation.signs 8 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943)) = box17503_14_gram2295_run16 := by decide +kernel

private def box17503_14_gram2295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2295_run16.bind (run row17503Orientation.signs 8 0x809490a29052a28082a9a2859285a94182a09180))).map Grid.toRows)
private def box17503_14_gram2295_run24 : Option (Grid 11) := box17503_14_gram2295_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2295_run24_eq : (box17503_14_gram2295_run16.bind (run row17503Orientation.signs 8 0x809490a29052a28082a9a2859285a94182a09180)) = box17503_14_gram2295_run24 := by decide +kernel

private def box17503_14_gram2295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2295_run24.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_14_gram2295_run32 : Option (Grid 11) := box17503_14_gram2295_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2295_run32_eq : (box17503_14_gram2295_run24.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_14_gram2295_run32 := by decide +kernel

private theorem box17503_14_gram2295_run : box17503_14_gram2294_left.bind (run row17503Orientation.signs 34 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943908182a095a893a8a285a943438182a093a850a8a94384a140a1a381a081a251) = box17503_14_gram2295_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943908182a095a893a8a285a943438182a093a850a8a94384a140a1a381a081a251 box17503_14_gram2295_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943908182a095a893a8a285a943438182a0 box17503_14_gram2295_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943 box17503_14_gram2295_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a29052a28082a9a2859285a94182a09180 box17503_14_gram2295_run24_eq (box17503_14_gram2295_run32_eq))))

def box17503_14_gram2295 : Tree 11 := .close 34 0x809490a29052a28082a9a2859285a94182a091808295a285905295a88295928591a4a943908182a095a893a8a285a943438182a093a850a8a94384a140a1a381a081a251
private theorem box17503_14_gram2295_checked : box17503_14_gram2295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2294_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2295_run (by decide +kernel)

private def box17503_14_gram2296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2294_right.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a14381a25197a893a853a851a850a851a487a3a94387a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2296_run0 : Option (Grid 11) := box17503_14_gram2296_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run0_eq : (box17503_14_gram2294_right.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a14381a25197a893a853a851a850a851a487a3a94387a184a154a140a1a381a081)) = box17503_14_gram2296_run0 := by decide +kernel

private def box17503_14_gram2296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2296_run0.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a14381a25197a893a853a851a850a851a4))).map Grid.toRows)
private def box17503_14_gram2296_run8 : Option (Grid 11) := box17503_14_gram2296_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run8_eq : (box17503_14_gram2296_run0.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a14381a25197a893a853a851a850a851a4)) = box17503_14_gram2296_run8 := by decide +kernel

private def box17503_14_gram2296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2296_run8.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a1))).map Grid.toRows)
private def box17503_14_gram2296_run16 : Option (Grid 11) := box17503_14_gram2296_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run16_eq : (box17503_14_gram2296_run8.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a1)) = box17503_14_gram2296_run16 := by decide +kernel

private def box17503_14_gram2296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2296_run16.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a8))).map Grid.toRows)
private def box17503_14_gram2296_run24 : Option (Grid 11) := box17503_14_gram2296_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run24_eq : (box17503_14_gram2296_run16.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a8)) = box17503_14_gram2296_run24 := by decide +kernel

private def box17503_14_gram2296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2296_run24.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a1))).map Grid.toRows)
private def box17503_14_gram2296_run32 : Option (Grid 11) := box17503_14_gram2296_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run32_eq : (box17503_14_gram2296_run24.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a1)) = box17503_14_gram2296_run32 := by decide +kernel

private def box17503_14_gram2296_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2296_run32.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a697))).map Grid.toRows)
private def box17503_14_gram2296_run40 : Option (Grid 11) := box17503_14_gram2296_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run40_eq : (box17503_14_gram2296_run32.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a697)) = box17503_14_gram2296_run40 := by decide +kernel

private def box17503_14_gram2296_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2296_run40.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a2859285))).map Grid.toRows)
private def box17503_14_gram2296_run48 : Option (Grid 11) := box17503_14_gram2296_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run48_eq : (box17503_14_gram2296_run40.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a2859285)) = box17503_14_gram2296_run48 := by decide +kernel

private def box17503_14_gram2296_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2296_run48.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a2804280918082403240))).map Grid.toRows)
private def box17503_14_gram2296_run56 : Option (Grid 11) := box17503_14_gram2296_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run56_eq : (box17503_14_gram2296_run48.bind (run row17503Orientation.signs 8 0x2054429350929352504254a192a19081a2804280918082403240)) = box17503_14_gram2296_run56 := by decide +kernel

private def box17503_14_gram2296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2296_run56.bind (run row17503Orientation.signs 5 0x20544293509293525042))).map Grid.toRows)
private def box17503_14_gram2296_run64 : Option (Grid 11) := box17503_14_gram2296_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2296_run64_eq : (box17503_14_gram2296_run56.bind (run row17503Orientation.signs 5 0x20544293509293525042)) = box17503_14_gram2296_run64 := by decide +kernel

private theorem box17503_14_gram2296_run : box17503_14_gram2294_right.bind (run row17503Orientation.signs 69 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a14381a25197a893a853a851a850a851a487a3a94387a184a154a140a1a381a081) = box17503_14_gram2296_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a14381a25197a893a853a851a850a851a487a3a94387a184a154a140a1a381a081 box17503_14_gram2296_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a14381a25197a893a853a851a850a851a4 box17503_14_gram2296_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a1 box17503_14_gram2296_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a8 box17503_14_gram2296_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a1 box17503_14_gram2296_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a697 box17503_14_gram2296_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a2859285 box17503_14_gram2296_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x2054429350929352504254a192a19081a2804280918082403240 box17503_14_gram2296_run56_eq (box17503_14_gram2296_run64_eq))))))))

def box17503_14_gram2296 : Tree 11 := .close 69 0x2054429350929352504254a192a19081a28042809180824032404230213093a832a842968295a285928591a451a464808240324095a886a7a6974296829592856084a943905254a192a19081a251425182a06480215097a895a893a886a7a69791a451a4a943605254a14381a25197a893a853a851a850a851a487a3a94387a184a154a140a1a381a081
private theorem box17503_14_gram2296_checked : box17503_14_gram2296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2294_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2296_run (by decide +kernel)

def box17503_14_gram2294 : Tree 11 := .split 11 0x93a8a9439543438151a8504384a140a1a38143818031 1 10 (157516641170946) box17503_14_gram2295 box17503_14_gram2296
private theorem box17503_14_gram2294_checked : box17503_14_gram2294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2293_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2294_run box17503_14_gram2294_left_eq box17503_14_gram2294_right_eq box17503_14_gram2295_checked box17503_14_gram2296_checked

private def box17503_14_gram2297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2293_right.bind (run row17503Orientation.signs 8 0x954387a150a193814381a08184318031))).map Grid.toRows)
private def box17503_14_gram2297_run0 : Option (Grid 11) := box17503_14_gram2297_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2297_run0_eq : (box17503_14_gram2293_right.bind (run row17503Orientation.signs 8 0x954387a150a193814381a08184318031)) = box17503_14_gram2297_run0 := by decide +kernel

private theorem box17503_14_gram2297_run : box17503_14_gram2293_right.bind (run row17503Orientation.signs 8 0x954387a150a193814381a08184318031) = box17503_14_gram2297_run0 :=
  box17503_14_gram2297_run0_eq

private def box17503_14_gram2297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2297_run0 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2297_left : Option (Grid 11) := box17503_14_gram2297_leftRows.map Grid.ofRows
private theorem box17503_14_gram2297_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2297_run0 0 0 1 10 (157516641170946) false = box17503_14_gram2297_left := by decide +kernel

private def box17503_14_gram2297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2297_run0 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2297_right : Option (Grid 11) := box17503_14_gram2297_rightRows.map Grid.ofRows
private theorem box17503_14_gram2297_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2297_run0 0 0 1 10 (157516641170946) true = box17503_14_gram2297_right := by decide +kernel

private def box17503_14_gram2298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2297_left.bind (run row17503Orientation.signs 8 0xa25121a08295a28595a88295a94395a893a8a94393a8a94392a1a251215093a891a451a4a94354a1438151a850a851a484a1a381a031))).map Grid.toRows)
private def box17503_14_gram2298_run0 : Option (Grid 11) := box17503_14_gram2298_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2298_run0_eq : (box17503_14_gram2297_left.bind (run row17503Orientation.signs 8 0xa25121a08295a28595a88295a94395a893a8a94393a8a94392a1a251215093a891a451a4a94354a1438151a850a851a484a1a381a031)) = box17503_14_gram2298_run0 := by decide +kernel

private def box17503_14_gram2298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2298_run0.bind (run row17503Orientation.signs 8 0xa25121a08295a28595a88295a94395a893a8a94393a8a94392a1a251215093a891a451a4a943))).map Grid.toRows)
private def box17503_14_gram2298_run8 : Option (Grid 11) := box17503_14_gram2298_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2298_run8_eq : (box17503_14_gram2298_run0.bind (run row17503Orientation.signs 8 0xa25121a08295a28595a88295a94395a893a8a94393a8a94392a1a251215093a891a451a4a943)) = box17503_14_gram2298_run8 := by decide +kernel

private def box17503_14_gram2298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2298_run8.bind (run row17503Orientation.signs 8 0xa25121a08295a28595a88295a94395a893a8a94393a8))).map Grid.toRows)
private def box17503_14_gram2298_run16 : Option (Grid 11) := box17503_14_gram2298_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2298_run16_eq : (box17503_14_gram2298_run8.bind (run row17503Orientation.signs 8 0xa25121a08295a28595a88295a94395a893a8a94393a8)) = box17503_14_gram2298_run16 := by decide +kernel

private def box17503_14_gram2298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2298_run16.bind (run row17503Orientation.signs 3 0xa25121a08295))).map Grid.toRows)
private def box17503_14_gram2298_run24 : Option (Grid 11) := box17503_14_gram2298_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2298_run24_eq : (box17503_14_gram2298_run16.bind (run row17503Orientation.signs 3 0xa25121a08295)) = box17503_14_gram2298_run24 := by decide +kernel

private theorem box17503_14_gram2298_run : box17503_14_gram2297_left.bind (run row17503Orientation.signs 27 0xa25121a08295a28595a88295a94395a893a8a94393a8a94392a1a251215093a891a451a4a94354a1438151a850a851a484a1a381a031) = box17503_14_gram2298_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a08295a28595a88295a94395a893a8a94393a8a94392a1a251215093a891a451a4a94354a1438151a850a851a484a1a381a031 box17503_14_gram2298_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a08295a28595a88295a94395a893a8a94393a8a94392a1a251215093a891a451a4a943 box17503_14_gram2298_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a08295a28595a88295a94395a893a8a94393a8 box17503_14_gram2298_run16_eq (box17503_14_gram2298_run24_eq)))

private def box17503_14_gram2298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2298_run24 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram2298_left : Option (Grid 11) := box17503_14_gram2298_leftRows.map Grid.ofRows
private theorem box17503_14_gram2298_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2298_run24 0 0 8 10 (-71218503672276) false = box17503_14_gram2298_left := by decide +kernel

private def box17503_14_gram2298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2298_run24 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram2298_right : Option (Grid 11) := box17503_14_gram2298_rightRows.map Grid.ofRows
private theorem box17503_14_gram2298_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2298_run24 0 0 8 10 (-71218503672276) true = box17503_14_gram2298_right := by decide +kernel

private def box17503_14_gram2299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2298_left.bind (run row17503Orientation.signs 8 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a5829591a461949052605292a19081a2512130321064a997a895a832a8a94340a1a381))).map Grid.toRows)
private def box17503_14_gram2299_run0 : Option (Grid 11) := box17503_14_gram2299_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2299_run0_eq : (box17503_14_gram2298_left.bind (run row17503Orientation.signs 8 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a5829591a461949052605292a19081a2512130321064a997a895a832a8a94340a1a381)) = box17503_14_gram2299_run0 := by decide +kernel

private def box17503_14_gram2299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2299_run0.bind (run row17503Orientation.signs 8 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a5829591a461949052605292a19081a2512130))).map Grid.toRows)
private def box17503_14_gram2299_run8 : Option (Grid 11) := box17503_14_gram2299_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2299_run8_eq : (box17503_14_gram2299_run0.bind (run row17503Orientation.signs 8 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a5829591a461949052605292a19081a2512130)) = box17503_14_gram2299_run8 := by decide +kernel

private def box17503_14_gram2299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2299_run8.bind (run row17503Orientation.signs 8 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a58295))).map Grid.toRows)
private def box17503_14_gram2299_run16 : Option (Grid 11) := box17503_14_gram2299_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2299_run16_eq : (box17503_14_gram2299_run8.bind (run row17503Orientation.signs 8 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a58295)) = box17503_14_gram2299_run16 := by decide +kernel

private def box17503_14_gram2299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2299_run16.bind (run row17503Orientation.signs 8 0x6054609250929052605254a192a19081a2516521502191802130))).map Grid.toRows)
private def box17503_14_gram2299_run24 : Option (Grid 11) := box17503_14_gram2299_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2299_run24_eq : (box17503_14_gram2299_run16.bind (run row17503Orientation.signs 8 0x6054609250929052605254a192a19081a2516521502191802130)) = box17503_14_gram2299_run24 := by decide +kernel

private def box17503_14_gram2299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2299_run24.bind (run row17503Orientation.signs 5 0x60546092509290526052))).map Grid.toRows)
private def box17503_14_gram2299_run32 : Option (Grid 11) := box17503_14_gram2299_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2299_run32_eq : (box17503_14_gram2299_run24.bind (run row17503Orientation.signs 5 0x60546092509290526052)) = box17503_14_gram2299_run32 := by decide +kernel

private theorem box17503_14_gram2299_run : box17503_14_gram2298_left.bind (run row17503Orientation.signs 37 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a5829591a461949052605292a19081a2512130321064a997a895a832a8a94340a1a381) = box17503_14_gram2299_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a5829591a461949052605292a19081a2512130321064a997a895a832a8a94340a1a381 box17503_14_gram2299_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a5829591a461949052605292a19081a2512130 box17503_14_gram2299_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a58295 box17503_14_gram2299_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x6054609250929052605254a192a19081a2516521502191802130 box17503_14_gram2299_run24_eq (box17503_14_gram2299_run32_eq))))

def box17503_14_gram2299 : Tree 11 := .close 37 0x6054609250929052605254a192a19081a25165215021918021306120321032a8659886a7a69782a5829591a461949052605292a19081a2512130321064a997a895a832a8a94340a1a381
private theorem box17503_14_gram2299_checked : box17503_14_gram2299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2298_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2299_run (by decide +kernel)

private def box17503_14_gram2300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2298_right.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a997a895a893a832a891a851a850a882a5a285a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram2300_run0 : Option (Grid 11) := box17503_14_gram2300_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2300_run0_eq : (box17503_14_gram2298_right.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a997a895a893a832a891a851a850a882a5a285a94384a140a1a381a081a25121a0)) = box17503_14_gram2300_run0 := by decide +kernel

private def box17503_14_gram2300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2300_run0.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a997a895a893a832a891a851a850a882a5))).map Grid.toRows)
private def box17503_14_gram2300_run8 : Option (Grid 11) := box17503_14_gram2300_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2300_run8_eq : (box17503_14_gram2300_run0.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a997a895a893a832a891a851a850a882a5)) = box17503_14_gram2300_run8 := by decide +kernel

private def box17503_14_gram2300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2300_run8.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a9))).map Grid.toRows)
private def box17503_14_gram2300_run16 : Option (Grid 11) := box17503_14_gram2300_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2300_run16_eq : (box17503_14_gram2300_run8.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a9)) = box17503_14_gram2300_run16 := by decide +kernel

private def box17503_14_gram2300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2300_run16.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a94390526052))).map Grid.toRows)
private def box17503_14_gram2300_run24 : Option (Grid 11) := box17503_14_gram2300_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2300_run24_eq : (box17503_14_gram2300_run16.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a94390526052)) = box17503_14_gram2300_run24 := by decide +kernel

private def box17503_14_gram2300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2300_run24.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a6974296))).map Grid.toRows)
private def box17503_14_gram2300_run32 : Option (Grid 11) := box17503_14_gram2300_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2300_run32_eq : (box17503_14_gram2300_run24.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a6974296)) = box17503_14_gram2300_run32 := by decide +kernel

private def box17503_14_gram2300_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2300_run32.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a25142516521502191802130))).map Grid.toRows)
private def box17503_14_gram2300_run40 : Option (Grid 11) := box17503_14_gram2300_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2300_run40_eq : (box17503_14_gram2300_run32.bind (run row17503Orientation.signs 8 0x60546092509264529052605254a192a19081a25142516521502191802130)) = box17503_14_gram2300_run40 := by decide +kernel

private def box17503_14_gram2300_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2300_run40.bind (run row17503Orientation.signs 7 0x60546092509264529052605254a1))).map Grid.toRows)
private def box17503_14_gram2300_run48 : Option (Grid 11) := box17503_14_gram2300_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2300_run48_eq : (box17503_14_gram2300_run40.bind (run row17503Orientation.signs 7 0x60546092509264529052605254a1)) = box17503_14_gram2300_run48 := by decide +kernel

private theorem box17503_14_gram2300_run : box17503_14_gram2298_right.bind (run row17503Orientation.signs 55 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a997a895a893a832a891a851a850a882a5a285a94384a140a1a381a081a25121a0) = box17503_14_gram2300_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a997a895a893a832a891a851a850a882a5a285a94384a140a1a381a081a25121a0 box17503_14_gram2300_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a997a895a893a832a891a851a850a882a5 box17503_14_gram2300_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a9 box17503_14_gram2300_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a94390526052 box17503_14_gram2300_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a6974296 box17503_14_gram2300_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x60546092509264529052605254a192a19081a25142516521502191802130 box17503_14_gram2300_run40_eq (box17503_14_gram2300_run48_eq))))))

def box17503_14_gram2300 : Tree 11 := .close 55 0x60546092509264529052605254a192a19081a251425165215021918021306120321032a86598509886a7a697429682a5829591a451a46194a9439052605254a192a143819081a2512130321064a997a895a893a832a891a851a850a882a5a285a94384a140a1a381a081a25121a0
private theorem box17503_14_gram2300_checked : box17503_14_gram2300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2298_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2300_run (by decide +kernel)

def box17503_14_gram2298 : Tree 11 := .split 27 0xa25121a08295a28595a88295a94395a893a8a94393a8a94392a1a251215093a891a451a4a94354a1438151a850a851a484a1a381a031 8 10 (-71218503672276) box17503_14_gram2299 box17503_14_gram2300
private theorem box17503_14_gram2298_checked : box17503_14_gram2298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2297_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2298_run box17503_14_gram2298_left_eq box17503_14_gram2298_right_eq box17503_14_gram2299_checked box17503_14_gram2300_checked

private def box17503_14_gram2301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2297_right.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251a941215097a853a891a851a850a891a451a4a94387a184a140a1a381a081a031))).map Grid.toRows)
private def box17503_14_gram2301_run0 : Option (Grid 11) := box17503_14_gram2301_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2301_run0_eq : (box17503_14_gram2297_right.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251a941215097a853a891a851a850a891a451a4a94387a184a140a1a381a081a031)) = box17503_14_gram2301_run0 := by decide +kernel

private def box17503_14_gram2301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2301_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251a941215097a853a891a851a850a891a4))).map Grid.toRows)
private def box17503_14_gram2301_run8 : Option (Grid 11) := box17503_14_gram2301_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2301_run8_eq : (box17503_14_gram2301_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251a941215097a853a891a851a850a891a4)) = box17503_14_gram2301_run8 := by decide +kernel

private def box17503_14_gram2301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2301_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251))).map Grid.toRows)
private def box17503_14_gram2301_run16 : Option (Grid 11) := box17503_14_gram2301_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2301_run16_eq : (box17503_14_gram2301_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251)) = box17503_14_gram2301_run16 := by decide +kernel

private def box17503_14_gram2301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2301_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a697))).map Grid.toRows)
private def box17503_14_gram2301_run24 : Option (Grid 11) := box17503_14_gram2301_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2301_run24_eq : (box17503_14_gram2301_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a697)) = box17503_14_gram2301_run24 := by decide +kernel

private def box17503_14_gram2301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2301_run24.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351))).map Grid.toRows)
private def box17503_14_gram2301_run32 : Option (Grid 11) := box17503_14_gram2301_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2301_run32_eq : (box17503_14_gram2301_run24.bind (run row17503Orientation.signs 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351)) = box17503_14_gram2301_run32 := by decide +kernel

private def box17503_14_gram2301_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2301_run32.bind (run row17503Orientation.signs 8 0x90525042953254a192a1218082403240))).map Grid.toRows)
private def box17503_14_gram2301_run40 : Option (Grid 11) := box17503_14_gram2301_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2301_run40_eq : (box17503_14_gram2301_run32.bind (run row17503Orientation.signs 8 0x90525042953254a192a1218082403240)) = box17503_14_gram2301_run40 := by decide +kernel

private theorem box17503_14_gram2301_run : box17503_14_gram2297_right.bind (run row17503Orientation.signs 48 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251a941215097a853a891a851a850a891a451a4a94387a184a140a1a381a081a031) = box17503_14_gram2301_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251a941215097a853a891a851a850a891a451a4a94387a184a140a1a381a081a031 box17503_14_gram2301_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251a941215097a853a891a851a850a891a4 box17503_14_gram2301_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251 box17503_14_gram2301_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a697 box17503_14_gram2301_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x90525042953254a192a12180824032404230213032a84296829591a492a34351 box17503_14_gram2301_run32_eq (box17503_14_gram2301_run40_eq)))))

def box17503_14_gram2301 : Tree 11 := .close 48 0x90525042953254a192a12180824032404230213032a84296829591a492a34351a25164802150321095a893a886a7a69784a582a551a4605254a19081a2514251a941215097a853a891a851a850a891a451a4a94387a184a140a1a381a081a031
private theorem box17503_14_gram2301_checked : box17503_14_gram2301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2297_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2301_run (by decide +kernel)

def box17503_14_gram2297 : Tree 11 := .split 8 0x954387a150a193814381a08184318031 1 10 (157516641170946) box17503_14_gram2298 box17503_14_gram2301
private theorem box17503_14_gram2297_checked : box17503_14_gram2297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2293_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2297_run box17503_14_gram2297_left_eq box17503_14_gram2297_right_eq box17503_14_gram2298_checked box17503_14_gram2301_checked

def box17503_14_gram2293 : Tree 11 := .split 13 0x903153a884a591a454a19381a371a94191a851a891a4718387a1 1 8 (164730420639040) box17503_14_gram2294 box17503_14_gram2297
private theorem box17503_14_gram2293_checked : box17503_14_gram2293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2292_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2293_run box17503_14_gram2293_left_eq box17503_14_gram2293_right_eq box17503_14_gram2294_checked box17503_14_gram2297_checked

private def box17503_14_gram2302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2292_right.bind (run row17503Orientation.signs 8 0x903184a591a454a19381a94191a851a8))).map Grid.toRows)
private def box17503_14_gram2302_run0 : Option (Grid 11) := box17503_14_gram2302_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2302_run0_eq : (box17503_14_gram2292_right.bind (run row17503Orientation.signs 8 0x903184a591a454a19381a94191a851a8)) = box17503_14_gram2302_run0 := by decide +kernel

private theorem box17503_14_gram2302_run : box17503_14_gram2292_right.bind (run row17503Orientation.signs 8 0x903184a591a454a19381a94191a851a8) = box17503_14_gram2302_run0 :=
  box17503_14_gram2302_run0_eq

private def box17503_14_gram2302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2302_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2302_left : Option (Grid 11) := box17503_14_gram2302_leftRows.map Grid.ofRows
private theorem box17503_14_gram2302_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2302_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2302_left := by decide +kernel

private def box17503_14_gram2302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2302_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2302_right : Option (Grid 11) := box17503_14_gram2302_rightRows.map Grid.ofRows
private theorem box17503_14_gram2302_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2302_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2302_right := by decide +kernel

private def box17503_14_gram2303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2302_left.bind (run row17503Orientation.signs 8 0x905293a8928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram2303_run0 : Option (Grid 11) := box17503_14_gram2303_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2303_run0_eq : (box17503_14_gram2302_left.bind (run row17503Orientation.signs 8 0x905293a8928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031)) = box17503_14_gram2303_run0 := by decide +kernel

private def box17503_14_gram2303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2303_run0.bind (run row17503Orientation.signs 8 0x905293a8928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0954354a14381a251))).map Grid.toRows)
private def box17503_14_gram2303_run8 : Option (Grid 11) := box17503_14_gram2303_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2303_run8_eq : (box17503_14_gram2303_run0.bind (run row17503Orientation.signs 8 0x905293a8928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0954354a14381a251)) = box17503_14_gram2303_run8 := by decide +kernel

private def box17503_14_gram2303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2303_run8.bind (run row17503Orientation.signs 8 0x905293a8928582a095a8a285a94382a093a8a285a94382a0))).map Grid.toRows)
private def box17503_14_gram2303_run16 : Option (Grid 11) := box17503_14_gram2303_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2303_run16_eq : (box17503_14_gram2303_run8.bind (run row17503Orientation.signs 8 0x905293a8928582a095a8a285a94382a093a8a285a94382a0)) = box17503_14_gram2303_run16 := by decide +kernel

private def box17503_14_gram2303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2303_run16.bind (run row17503Orientation.signs 4 0x905293a8928582a0))).map Grid.toRows)
private def box17503_14_gram2303_run24 : Option (Grid 11) := box17503_14_gram2303_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2303_run24_eq : (box17503_14_gram2303_run16.bind (run row17503Orientation.signs 4 0x905293a8928582a0)) = box17503_14_gram2303_run24 := by decide +kernel

private theorem box17503_14_gram2303_run : box17503_14_gram2302_left.bind (run row17503Orientation.signs 28 0x905293a8928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031) = box17503_14_gram2303_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905293a8928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031 box17503_14_gram2303_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905293a8928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0954354a14381a251 box17503_14_gram2303_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905293a8928582a095a8a285a94382a093a8a285a94382a0 box17503_14_gram2303_run16_eq (box17503_14_gram2303_run24_eq)))

private def box17503_14_gram2303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2303_run24 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2303_left : Option (Grid 11) := box17503_14_gram2303_leftRows.map Grid.ofRows
private theorem box17503_14_gram2303_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2303_run24 0 0 1 10 (157516641170946) false = box17503_14_gram2303_left := by decide +kernel

private def box17503_14_gram2303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2303_run24 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2303_right : Option (Grid 11) := box17503_14_gram2303_rightRows.map Grid.ofRows
private theorem box17503_14_gram2303_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2303_run24 0 0 1 10 (157516641170946) true = box17503_14_gram2303_right := by decide +kernel

private def box17503_14_gram2304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2303_left.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943905254a14381425182a021a0849095a893a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2304_run0 : Option (Grid 11) := box17503_14_gram2304_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2304_run0_eq : (box17503_14_gram2303_left.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943905254a14381425182a021a0849095a893a851a850a8a94384a140a1a381a081)) = box17503_14_gram2304_run0 := by decide +kernel

private def box17503_14_gram2304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2304_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943905254a14381425182a021a0849095a8))).map Grid.toRows)
private def box17503_14_gram2304_run8 : Option (Grid 11) := box17503_14_gram2304_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2304_run8_eq : (box17503_14_gram2304_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943905254a14381425182a021a0849095a8)) = box17503_14_gram2304_run8 := by decide +kernel

private def box17503_14_gram2304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2304_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943))).map Grid.toRows)
private def box17503_14_gram2304_run16 : Option (Grid 11) := box17503_14_gram2304_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2304_run16_eq : (box17503_14_gram2304_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943)) = box17503_14_gram2304_run16 := by decide +kernel

private def box17503_14_gram2304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2304_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8))).map Grid.toRows)
private def box17503_14_gram2304_run24 : Option (Grid 11) := box17503_14_gram2304_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2304_run24_eq : (box17503_14_gram2304_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8)) = box17503_14_gram2304_run24 := by decide +kernel

private def box17503_14_gram2304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2304_run24.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490))).map Grid.toRows)
private def box17503_14_gram2304_run32 : Option (Grid 11) := box17503_14_gram2304_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2304_run32_eq : (box17503_14_gram2304_run24.bind (run row17503Orientation.signs 8 0x20544293509292a142a140a14381a941a0418490)) = box17503_14_gram2304_run32 := by decide +kernel

private def box17503_14_gram2304_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2304_run32.bind (run row17503Orientation.signs 2 0x20544293))).map Grid.toRows)
private def box17503_14_gram2304_run40 : Option (Grid 11) := box17503_14_gram2304_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2304_run40_eq : (box17503_14_gram2304_run32.bind (run row17503Orientation.signs 2 0x20544293)) = box17503_14_gram2304_run40 := by decide +kernel

private theorem box17503_14_gram2304_run : box17503_14_gram2303_left.bind (run row17503Orientation.signs 42 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943905254a14381425182a021a0849095a893a851a850a8a94384a140a1a381a081) = box17503_14_gram2304_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943905254a14381425182a021a0849095a893a851a850a8a94384a140a1a381a081 box17503_14_gram2304_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943905254a14381425182a021a0849095a8 box17503_14_gram2304_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943 box17503_14_gram2304_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8 box17503_14_gram2304_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x20544293509292a142a140a14381a941a0418490 box17503_14_gram2304_run32_eq (box17503_14_gram2304_run40_eq)))))

def box17503_14_gram2304 : Tree 11 := .close 42 0x20544293509292a142a140a14381a941a0418490918032402130321032a995a893a890a8a298429840988295a28592859184a943905254a14381425182a021a0849095a893a851a850a8a94384a140a1a381a081
private theorem box17503_14_gram2304_checked : box17503_14_gram2304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2303_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2304_run (by decide +kernel)

private def box17503_14_gram2305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2303_right.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a285a943438182a0849095a893a8a29882959285a9439052438182a095a893a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2305_run0 : Option (Grid 11) := box17503_14_gram2305_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2305_run0_eq : (box17503_14_gram2303_right.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a285a943438182a0849095a893a8a29882959285a9439052438182a095a893a8a94384a140a1a381a081)) = box17503_14_gram2305_run0 := by decide +kernel

private def box17503_14_gram2305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2305_run0.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a285a943438182a0849095a893a8a29882959285a94390524381))).map Grid.toRows)
private def box17503_14_gram2305_run8 : Option (Grid 11) := box17503_14_gram2305_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2305_run8_eq : (box17503_14_gram2305_run0.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a285a943438182a0849095a893a8a29882959285a94390524381)) = box17503_14_gram2305_run8 := by decide +kernel

private def box17503_14_gram2305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2305_run8.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a285a943438182a08490))).map Grid.toRows)
private def box17503_14_gram2305_run16 : Option (Grid 11) := box17503_14_gram2305_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2305_run16_eq : (box17503_14_gram2305_run8.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a285a943438182a08490)) = box17503_14_gram2305_run16 := by decide +kernel

private def box17503_14_gram2305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2305_run16.bind (run row17503Orientation.signs 1 0xa820))).map Grid.toRows)
private def box17503_14_gram2305_run24 : Option (Grid 11) := box17503_14_gram2305_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2305_run24_eq : (box17503_14_gram2305_run16.bind (run row17503Orientation.signs 1 0xa820)) = box17503_14_gram2305_run24 := by decide +kernel

private theorem box17503_14_gram2305_run : box17503_14_gram2303_right.bind (run row17503Orientation.signs 25 0xa82082a9a2988295a285a943438182a0849095a893a8a29882959285a9439052438182a095a893a8a94384a140a1a381a081) = box17503_14_gram2305_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa82082a9a2988295a285a943438182a0849095a893a8a29882959285a9439052438182a095a893a8a94384a140a1a381a081 box17503_14_gram2305_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa82082a9a2988295a285a943438182a0849095a893a8a29882959285a94390524381 box17503_14_gram2305_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa82082a9a2988295a285a943438182a08490 box17503_14_gram2305_run16_eq (box17503_14_gram2305_run24_eq)))

def box17503_14_gram2305 : Tree 11 := .close 25 0xa82082a9a2988295a285a943438182a0849095a893a8a29882959285a9439052438182a095a893a8a94384a140a1a381a081
private theorem box17503_14_gram2305_checked : box17503_14_gram2305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2303_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2305_run (by decide +kernel)

def box17503_14_gram2303 : Tree 11 := .split 28 0x905293a8928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031 1 10 (157516641170946) box17503_14_gram2304 box17503_14_gram2305
private theorem box17503_14_gram2303_checked : box17503_14_gram2303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2302_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2303_run box17503_14_gram2303_left_eq box17503_14_gram2303_right_eq box17503_14_gram2304_checked box17503_14_gram2305_checked

private def box17503_14_gram2306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2302_right.bind (run row17503Orientation.signs 8 0x93a851a4a94393a8a9439543438153a851a884a1a381938150818031))).map Grid.toRows)
private def box17503_14_gram2306_run0 : Option (Grid 11) := box17503_14_gram2306_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2306_run0_eq : (box17503_14_gram2302_right.bind (run row17503Orientation.signs 8 0x93a851a4a94393a8a9439543438153a851a884a1a381938150818031)) = box17503_14_gram2306_run0 := by decide +kernel

private def box17503_14_gram2306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2306_run0.bind (run row17503Orientation.signs 6 0x93a851a4a94393a8a9439543))).map Grid.toRows)
private def box17503_14_gram2306_run8 : Option (Grid 11) := box17503_14_gram2306_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2306_run8_eq : (box17503_14_gram2306_run0.bind (run row17503Orientation.signs 6 0x93a851a4a94393a8a9439543)) = box17503_14_gram2306_run8 := by decide +kernel

private theorem box17503_14_gram2306_run : box17503_14_gram2302_right.bind (run row17503Orientation.signs 14 0x93a851a4a94393a8a9439543438153a851a884a1a381938150818031) = box17503_14_gram2306_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a851a4a94393a8a9439543438153a851a884a1a381938150818031 box17503_14_gram2306_run0_eq (box17503_14_gram2306_run8_eq)

private def box17503_14_gram2306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2306_run8 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2306_left : Option (Grid 11) := box17503_14_gram2306_leftRows.map Grid.ofRows
private theorem box17503_14_gram2306_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2306_run8 0 0 1 10 (157516641170946) false = box17503_14_gram2306_left := by decide +kernel

private def box17503_14_gram2306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2306_run8 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2306_right : Option (Grid 11) := box17503_14_gram2306_rightRows.map Grid.ofRows
private theorem box17503_14_gram2306_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2306_run8 0 0 1 10 (157516641170946) true = box17503_14_gram2306_right := by decide +kernel

private def box17503_14_gram2307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2306_left.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a943504354a1438182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2307_run0 : Option (Grid 11) := box17503_14_gram2307_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run0_eq : (box17503_14_gram2306_left.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a943504354a1438182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_14_gram2307_run0 := by decide +kernel

private def box17503_14_gram2307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run0.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a943504354a1438182a095a893a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram2307_run8 : Option (Grid 11) := box17503_14_gram2307_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run8_eq : (box17503_14_gram2307_run0.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a943504354a1438182a095a893a853a851a850a8)) = box17503_14_gram2307_run8 := by decide +kernel

private def box17503_14_gram2307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run8.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a9435043))).map Grid.toRows)
private def box17503_14_gram2307_run16 : Option (Grid 11) := box17503_14_gram2307_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run16_eq : (box17503_14_gram2307_run8.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a9435043)) = box17503_14_gram2307_run16 := by decide +kernel

private def box17503_14_gram2307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run16.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251))).map Grid.toRows)
private def box17503_14_gram2307_run24 : Option (Grid 11) := box17503_14_gram2307_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run24_eq : (box17503_14_gram2307_run16.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251)) = box17503_14_gram2307_run24 := by decide +kernel

private def box17503_14_gram2307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run24.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a285))).map Grid.toRows)
private def box17503_14_gram2307_run32 : Option (Grid 11) := box17503_14_gram2307_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run32_eq : (box17503_14_gram2307_run24.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a285)) = box17503_14_gram2307_run32 := by decide +kernel

private def box17503_14_gram2307_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run32.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295))).map Grid.toRows)
private def box17503_14_gram2307_run40 : Option (Grid 11) := box17503_14_gram2307_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run40_eq : (box17503_14_gram2307_run32.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295)) = box17503_14_gram2307_run40 := by decide +kernel

private def box17503_14_gram2307_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run40.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285))).map Grid.toRows)
private def box17503_14_gram2307_run48 : Option (Grid 11) := box17503_14_gram2307_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run48_eq : (box17503_14_gram2307_run40.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285)) = box17503_14_gram2307_run48 := by decide +kernel

private def box17503_14_gram2307_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run48.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052))).map Grid.toRows)
private def box17503_14_gram2307_run56 : Option (Grid 11) := box17503_14_gram2307_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run56_eq : (box17503_14_gram2307_run48.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052)) = box17503_14_gram2307_run56 := by decide +kernel

private def box17503_14_gram2307_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run56.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a9))).map Grid.toRows)
private def box17503_14_gram2307_run64 : Option (Grid 11) := box17503_14_gram2307_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run64_eq : (box17503_14_gram2307_run56.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a9)) = box17503_14_gram2307_run64 := by decide +kernel

private def box17503_14_gram2307_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run64.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098))).map Grid.toRows)
private def box17503_14_gram2307_run72 : Option (Grid 11) := box17503_14_gram2307_run72Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run72_eq : (box17503_14_gram2307_run64.bind (run row17503Orientation.signs 8 0x321032942154429392434381849042802130321093a832a84098)) = box17503_14_gram2307_run72 := by decide +kernel

private def box17503_14_gram2307_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2307_run72.bind (run row17503Orientation.signs 5 0x32103294215442939243))).map Grid.toRows)
private def box17503_14_gram2307_run80 : Option (Grid 11) := box17503_14_gram2307_run80Rows.map Grid.ofRows
private theorem box17503_14_gram2307_run80_eq : (box17503_14_gram2307_run72.bind (run row17503Orientation.signs 5 0x32103294215442939243)) = box17503_14_gram2307_run80 := by decide +kernel

private theorem box17503_14_gram2307_run : box17503_14_gram2306_left.bind (run row17503Orientation.signs 85 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a943504354a1438182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251) = box17503_14_gram2307_run80 :=
  run_from_eq row17503Orientation.signs 8 77 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a943504354a1438182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251 box17503_14_gram2307_run0_eq (run_from_eq row17503Orientation.signs 8 69 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a943504354a1438182a095a893a853a851a850a8 box17503_14_gram2307_run8_eq (run_from_eq row17503Orientation.signs 8 61 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a9435043 box17503_14_gram2307_run16_eq (run_from_eq row17503Orientation.signs 8 53 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251 box17503_14_gram2307_run24_eq (run_from_eq row17503Orientation.signs 8 45 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a285 box17503_14_gram2307_run32_eq (run_from_eq row17503Orientation.signs 8 37 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295 box17503_14_gram2307_run40_eq (run_from_eq row17503Orientation.signs 8 29 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285 box17503_14_gram2307_run48_eq (run_from_eq row17503Orientation.signs 8 21 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052 box17503_14_gram2307_run56_eq (run_from_eq row17503Orientation.signs 8 13 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a9 box17503_14_gram2307_run64_eq (run_from_eq row17503Orientation.signs 8 5 0x321032942154429392434381849042802130321093a832a84098 box17503_14_gram2307_run72_eq (box17503_14_gram2307_run80_eq))))))))))

def box17503_14_gram2307 : Tree 11 := .close 85 0x321032942154429392434381849042802130321093a832a84098429682959052425184902130321064a995a832a88295a2859285a94350439052438182a021a0849095a893a8a2859285a94350439052438182a0849095a88295a2859285a943905282a095a893a8a2859285a943504382a08295a28554a1a251215095a893a88295928551a4a943504354a1438182a095a893a853a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_14_gram2307_checked : box17503_14_gram2307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2306_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2307_run (by decide +kernel)

private def box17503_14_gram2308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2306_right.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a943504354a14381a25195a893a853a891a851a851a4a94384a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_14_gram2308_run0 : Option (Grid 11) := box17503_14_gram2308_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2308_run0_eq : (box17503_14_gram2306_right.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a943504354a14381a25195a893a853a891a851a851a4a94384a154a140a1a381a081a031)) = box17503_14_gram2308_run0 := by decide +kernel

private def box17503_14_gram2308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2308_run0.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a943504354a14381a25195a893a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram2308_run8 : Option (Grid 11) := box17503_14_gram2308_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2308_run8_eq : (box17503_14_gram2308_run0.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a943504354a14381a25195a893a853a891a851a8)) = box17503_14_gram2308_run8 := by decide +kernel

private def box17503_14_gram2308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2308_run8.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a9435043))).map Grid.toRows)
private def box17503_14_gram2308_run16 : Option (Grid 11) := box17503_14_gram2308_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2308_run16_eq : (box17503_14_gram2308_run8.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a9435043)) = box17503_14_gram2308_run16 := by decide +kernel

private def box17503_14_gram2308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2308_run16.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a2512150))).map Grid.toRows)
private def box17503_14_gram2308_run24 : Option (Grid 11) := box17503_14_gram2308_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2308_run24_eq : (box17503_14_gram2308_run16.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a2512150)) = box17503_14_gram2308_run24 := by decide +kernel

private def box17503_14_gram2308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2308_run24.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a9))).map Grid.toRows)
private def box17503_14_gram2308_run32 : Option (Grid 11) := box17503_14_gram2308_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2308_run32_eq : (box17503_14_gram2308_run24.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a9)) = box17503_14_gram2308_run32 := by decide +kernel

private def box17503_14_gram2308_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2308_run32.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8))).map Grid.toRows)
private def box17503_14_gram2308_run40 : Option (Grid 11) := box17503_14_gram2308_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2308_run40_eq : (box17503_14_gram2308_run32.bind (run row17503Orientation.signs 8 0x321032942154429354a192a1a25142512130321093a832a8)) = box17503_14_gram2308_run40 := by decide +kernel

private def box17503_14_gram2308_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2308_run40.bind (run row17503Orientation.signs 4 0x3210329421544293))).map Grid.toRows)
private def box17503_14_gram2308_run48 : Option (Grid 11) := box17503_14_gram2308_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2308_run48_eq : (box17503_14_gram2308_run40.bind (run row17503Orientation.signs 4 0x3210329421544293)) = box17503_14_gram2308_run48 := by decide +kernel

private theorem box17503_14_gram2308_run : box17503_14_gram2306_right.bind (run row17503Orientation.signs 52 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a943504354a14381a25195a893a853a891a851a851a4a94384a154a140a1a381a081a031) = box17503_14_gram2308_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a943504354a14381a25195a893a853a891a851a851a4a94384a154a140a1a381a081a031 box17503_14_gram2308_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a943504354a14381a25195a893a853a891a851a8 box17503_14_gram2308_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a9435043 box17503_14_gram2308_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a2512150 box17503_14_gram2308_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a9 box17503_14_gram2308_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x321032942154429354a192a1a25142512130321093a832a8 box17503_14_gram2308_run40_eq (box17503_14_gram2308_run48_eq))))))

def box17503_14_gram2308 : Tree 11 := .close 52 0x321032942154429354a192a1a25142512130321093a832a8429682a5829592a1a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a492a3a943504354a14381a25195a893a853a891a851a851a4a94384a154a140a1a381a081a031
private theorem box17503_14_gram2308_checked : box17503_14_gram2308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2306_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2308_run (by decide +kernel)

def box17503_14_gram2306 : Tree 11 := .split 14 0x93a851a4a94393a8a9439543438153a851a884a1a381938150818031 1 10 (157516641170946) box17503_14_gram2307 box17503_14_gram2308
private theorem box17503_14_gram2306_checked : box17503_14_gram2306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2302_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2306_run box17503_14_gram2306_left_eq box17503_14_gram2306_right_eq box17503_14_gram2307_checked box17503_14_gram2308_checked

def box17503_14_gram2302 : Tree 11 := .split 8 0x903184a591a454a19381a94191a851a8 1 8 (164730420639040) box17503_14_gram2303 box17503_14_gram2306
private theorem box17503_14_gram2302_checked : box17503_14_gram2302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2292_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2302_run box17503_14_gram2302_left_eq box17503_14_gram2302_right_eq box17503_14_gram2303_checked box17503_14_gram2306_checked

def box17503_14_gram2292 : Tree 11 := .split 1 0x51a4 8 10 (-65054350993799) box17503_14_gram2293 box17503_14_gram2302
theorem box17503_14_gram2292_checked : box17503_14_gram2292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2291_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2292_run box17503_14_gram2292_left_eq box17503_14_gram2292_right_eq box17503_14_gram2293_checked box17503_14_gram2302_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
