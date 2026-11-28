module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2483_left.bind (run row17503Orientation.signs 3 0x938151a4a031))).map Grid.toRows)
private def box17503_15_gram2484_run0 : Option (Grid 11) := box17503_15_gram2484_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2484_run0_eq : (box17503_15_gram2483_left.bind (run row17503Orientation.signs 3 0x938151a4a031)) = box17503_15_gram2484_run0 := by decide +kernel

private theorem box17503_15_gram2484_run : box17503_15_gram2483_left.bind (run row17503Orientation.signs 3 0x938151a4a031) = box17503_15_gram2484_run0 :=
  box17503_15_gram2484_run0_eq

private def box17503_15_gram2484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2484_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2484_left : Option (Grid 11) := box17503_15_gram2484_leftRows.map Grid.ofRows
private theorem box17503_15_gram2484_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2484_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram2484_left := by decide +kernel

private def box17503_15_gram2484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2484_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2484_right : Option (Grid 11) := box17503_15_gram2484_rightRows.map Grid.ofRows
private theorem box17503_15_gram2484_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2484_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram2484_right := by decide +kernel

private def box17503_15_gram2485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2484_left.bind (run row17503Orientation.signs 8 0x84a554a1a9419031503153a891a851a891a484a1a981a381))).map Grid.toRows)
private def box17503_15_gram2485_run0 : Option (Grid 11) := box17503_15_gram2485_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2485_run0_eq : (box17503_15_gram2484_left.bind (run row17503Orientation.signs 8 0x84a554a1a9419031503153a891a851a891a484a1a981a381)) = box17503_15_gram2485_run0 := by decide +kernel

private def box17503_15_gram2485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2485_run0.bind (run row17503Orientation.signs 4 0x84a554a1a9419031))).map Grid.toRows)
private def box17503_15_gram2485_run8 : Option (Grid 11) := box17503_15_gram2485_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2485_run8_eq : (box17503_15_gram2485_run0.bind (run row17503Orientation.signs 4 0x84a554a1a9419031)) = box17503_15_gram2485_run8 := by decide +kernel

private theorem box17503_15_gram2485_run : box17503_15_gram2484_left.bind (run row17503Orientation.signs 12 0x84a554a1a9419031503153a891a851a891a484a1a981a381) = box17503_15_gram2485_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x84a554a1a9419031503153a891a851a891a484a1a981a381 box17503_15_gram2485_run0_eq (box17503_15_gram2485_run8_eq)

private def box17503_15_gram2485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2485_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2485_left : Option (Grid 11) := box17503_15_gram2485_leftRows.map Grid.ofRows
private theorem box17503_15_gram2485_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2485_run8 0 0 1 8 (165292165390749) false = box17503_15_gram2485_left := by decide +kernel

private def box17503_15_gram2485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2485_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2485_right : Option (Grid 11) := box17503_15_gram2485_rightRows.map Grid.ofRows
private theorem box17503_15_gram2485_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2485_run8 0 0 1 8 (165292165390749) true = box17503_15_gram2485_right := by decide +kernel

private def box17503_15_gram2486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2485_left.bind (run row17503Orientation.signs 8 0x438190a8954384a193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2486_run0 : Option (Grid 11) := box17503_15_gram2486_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2486_run0_eq : (box17503_15_gram2485_left.bind (run row17503Orientation.signs 8 0x438190a8954384a193814381a0818031)) = box17503_15_gram2486_run0 := by decide +kernel

private theorem box17503_15_gram2486_run : box17503_15_gram2485_left.bind (run row17503Orientation.signs 8 0x438190a8954384a193814381a0818031) = box17503_15_gram2486_run0 :=
  box17503_15_gram2486_run0_eq

private def box17503_15_gram2486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2486_run0 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2486_left : Option (Grid 11) := box17503_15_gram2486_leftRows.map Grid.ofRows
private theorem box17503_15_gram2486_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2486_run0 0 0 1 10 (158120333435148) false = box17503_15_gram2486_left := by decide +kernel

private def box17503_15_gram2486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2486_run0 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2486_right : Option (Grid 11) := box17503_15_gram2486_rightRows.map Grid.ofRows
private theorem box17503_15_gram2486_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2486_run0 0 0 1 10 (158120333435148) true = box17503_15_gram2486_right := by decide +kernel

private def box17503_15_gram2487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2486_left.bind (run row17503Orientation.signs 8 0x928582a08295a28582a095a893a88295a2859285a94382a095a893a8a94393a8a94393a8a94360524381a25150a851a484a1a381a081))).map Grid.toRows)
private def box17503_15_gram2487_run0 : Option (Grid 11) := box17503_15_gram2487_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2487_run0_eq : (box17503_15_gram2486_left.bind (run row17503Orientation.signs 8 0x928582a08295a28582a095a893a88295a2859285a94382a095a893a8a94393a8a94393a8a94360524381a25150a851a484a1a381a081)) = box17503_15_gram2487_run0 := by decide +kernel

private def box17503_15_gram2487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2487_run0.bind (run row17503Orientation.signs 8 0x928582a08295a28582a095a893a88295a2859285a94382a095a893a8a94393a8a94393a8a943))).map Grid.toRows)
private def box17503_15_gram2487_run8 : Option (Grid 11) := box17503_15_gram2487_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2487_run8_eq : (box17503_15_gram2487_run0.bind (run row17503Orientation.signs 8 0x928582a08295a28582a095a893a88295a2859285a94382a095a893a8a94393a8a94393a8a943)) = box17503_15_gram2487_run8 := by decide +kernel

private def box17503_15_gram2487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2487_run8.bind (run row17503Orientation.signs 8 0x928582a08295a28582a095a893a88295a2859285a943))).map Grid.toRows)
private def box17503_15_gram2487_run16 : Option (Grid 11) := box17503_15_gram2487_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2487_run16_eq : (box17503_15_gram2487_run8.bind (run row17503Orientation.signs 8 0x928582a08295a28582a095a893a88295a2859285a943)) = box17503_15_gram2487_run16 := by decide +kernel

private def box17503_15_gram2487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2487_run16.bind (run row17503Orientation.signs 3 0x928582a08295))).map Grid.toRows)
private def box17503_15_gram2487_run24 : Option (Grid 11) := box17503_15_gram2487_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2487_run24_eq : (box17503_15_gram2487_run16.bind (run row17503Orientation.signs 3 0x928582a08295)) = box17503_15_gram2487_run24 := by decide +kernel

private theorem box17503_15_gram2487_run : box17503_15_gram2486_left.bind (run row17503Orientation.signs 27 0x928582a08295a28582a095a893a88295a2859285a94382a095a893a8a94393a8a94393a8a94360524381a25150a851a484a1a381a081) = box17503_15_gram2487_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x928582a08295a28582a095a893a88295a2859285a94382a095a893a8a94393a8a94393a8a94360524381a25150a851a484a1a381a081 box17503_15_gram2487_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x928582a08295a28582a095a893a88295a2859285a94382a095a893a8a94393a8a94393a8a943 box17503_15_gram2487_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x928582a08295a28582a095a893a88295a2859285a943 box17503_15_gram2487_run16_eq (box17503_15_gram2487_run24_eq)))

private def box17503_15_gram2487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2487_run24 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram2487_left : Option (Grid 11) := box17503_15_gram2487_leftRows.map Grid.ofRows
private theorem box17503_15_gram2487_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2487_run24 0 0 8 10 (-72169850332888) false = box17503_15_gram2487_left := by decide +kernel

private def box17503_15_gram2487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2487_run24 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram2487_right : Option (Grid 11) := box17503_15_gram2487_rightRows.map Grid.ofRows
private theorem box17503_15_gram2487_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2487_run24 0 0 8 10 (-72169850332888) true = box17503_15_gram2487_right := by decide +kernel

private def box17503_15_gram2488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2487_left.bind (run row17503Orientation.signs 8 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480918095a893a853a851a886a7a28591a4a943905287a184a140a1a381a0819081))).map Grid.toRows)
private def box17503_15_gram2488_run0 : Option (Grid 11) := box17503_15_gram2488_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2488_run0_eq : (box17503_15_gram2487_left.bind (run row17503Orientation.signs 8 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480918095a893a853a851a886a7a28591a4a943905287a184a140a1a381a0819081)) = box17503_15_gram2488_run0 := by decide +kernel

private def box17503_15_gram2488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2488_run0.bind (run row17503Orientation.signs 8 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480918095a893a853a851a886a7a28591a4))).map Grid.toRows)
private def box17503_15_gram2488_run8 : Option (Grid 11) := box17503_15_gram2488_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2488_run8_eq : (box17503_15_gram2488_run0.bind (run row17503Orientation.signs 8 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480918095a893a853a851a886a7a28591a4)) = box17503_15_gram2488_run8 := by decide +kernel

private def box17503_15_gram2488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2488_run8.bind (run row17503Orientation.signs 8 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480))).map Grid.toRows)
private def box17503_15_gram2488_run16 : Option (Grid 11) := box17503_15_gram2488_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2488_run16_eq : (box17503_15_gram2488_run8.bind (run row17503Orientation.signs 8 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480)) = box17503_15_gram2488_run16 := by decide +kernel

private def box17503_15_gram2488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2488_run16.bind (run row17503Orientation.signs 8 0x2054429350929352504292a142802180824032404230213093a832a8))).map Grid.toRows)
private def box17503_15_gram2488_run24 : Option (Grid 11) := box17503_15_gram2488_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2488_run24_eq : (box17503_15_gram2488_run16.bind (run row17503Orientation.signs 8 0x2054429350929352504292a142802180824032404230213093a832a8)) = box17503_15_gram2488_run24 := by decide +kernel

private def box17503_15_gram2488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2488_run24.bind (run row17503Orientation.signs 6 0x2054429350929352504292a1))).map Grid.toRows)
private def box17503_15_gram2488_run32 : Option (Grid 11) := box17503_15_gram2488_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2488_run32_eq : (box17503_15_gram2488_run24.bind (run row17503Orientation.signs 6 0x2054429350929352504292a1)) = box17503_15_gram2488_run32 := by decide +kernel

private theorem box17503_15_gram2488_run : box17503_15_gram2487_left.bind (run row17503Orientation.signs 38 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480918095a893a853a851a886a7a28591a4a943905287a184a140a1a381a0819081) = box17503_15_gram2488_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480918095a893a853a851a886a7a28591a4a943905287a184a140a1a381a0819081 box17503_15_gram2488_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480918095a893a853a851a886a7a28591a4 box17503_15_gram2488_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480 box17503_15_gram2488_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x2054429350929352504292a142802180824032404230213093a832a8 box17503_15_gram2488_run24_eq (box17503_15_gram2488_run32_eq))))

def box17503_15_gram2488 : Tree 11 := .close 38 0x2054429350929352504292a142802180824032404230213093a832a842968295a94354a14381908142516480918095a893a853a851a886a7a28591a4a943905287a184a140a1a381a0819081
private theorem box17503_15_gram2488_checked : box17503_15_gram2488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2487_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2488_run (by decide +kernel)

private def box17503_15_gram2489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2487_right.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a4a943438182a08490918095a893a890a8a285a943905284a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2489_run0 : Option (Grid 11) := box17503_15_gram2489_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2489_run0_eq : (box17503_15_gram2487_right.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a4a943438182a08490918095a893a890a8a285a943905284a140a1a381a081)) = box17503_15_gram2489_run0 := by decide +kernel

private def box17503_15_gram2489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2489_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a4a943438182a08490918095a893a8))).map Grid.toRows)
private def box17503_15_gram2489_run8 : Option (Grid 11) := box17503_15_gram2489_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2489_run8_eq : (box17503_15_gram2489_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a4a943438182a08490918095a893a8)) = box17503_15_gram2489_run8 := by decide +kernel

private def box17503_15_gram2489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2489_run8.bind (run row17503Orientation.signs 6 0x312032a993a821988295a285))).map Grid.toRows)
private def box17503_15_gram2489_run16 : Option (Grid 11) := box17503_15_gram2489_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2489_run16_eq : (box17503_15_gram2489_run8.bind (run row17503Orientation.signs 6 0x312032a993a821988295a285)) = box17503_15_gram2489_run16 := by decide +kernel

private theorem box17503_15_gram2489_run : box17503_15_gram2487_right.bind (run row17503Orientation.signs 22 0x312032a993a821988295a28591a4a943438182a08490918095a893a890a8a285a943905284a140a1a381a081) = box17503_15_gram2489_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a993a821988295a28591a4a943438182a08490918095a893a890a8a285a943905284a140a1a381a081 box17503_15_gram2489_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a993a821988295a28591a4a943438182a08490918095a893a8 box17503_15_gram2489_run8_eq (box17503_15_gram2489_run16_eq))

def box17503_15_gram2489 : Tree 11 := .close 22 0x312032a993a821988295a28591a4a943438182a08490918095a893a890a8a285a943905284a140a1a381a081
private theorem box17503_15_gram2489_checked : box17503_15_gram2489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2487_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2489_run (by decide +kernel)

def box17503_15_gram2487 : Tree 11 := .split 27 0x928582a08295a28582a095a893a88295a2859285a94382a095a893a8a94393a8a94393a8a94360524381a25150a851a484a1a381a081 8 10 (-72169850332888) box17503_15_gram2488 box17503_15_gram2489
private theorem box17503_15_gram2487_checked : box17503_15_gram2487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2486_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2487_run box17503_15_gram2487_left_eq box17503_15_gram2487_right_eq box17503_15_gram2488_checked box17503_15_gram2489_checked

private def box17503_15_gram2490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2486_right.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a14381215093a853a891a861a851a850a886a751a487a3a94387a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2490_run0 : Option (Grid 11) := box17503_15_gram2490_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run0_eq : (box17503_15_gram2486_right.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a14381215093a853a891a861a851a850a886a751a487a3a94387a184a154a140a1a381a081)) = box17503_15_gram2490_run0 := by decide +kernel

private def box17503_15_gram2490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2490_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a14381215093a853a891a861a851a850a886a751a4))).map Grid.toRows)
private def box17503_15_gram2490_run8 : Option (Grid 11) := box17503_15_gram2490_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run8_eq : (box17503_15_gram2490_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a14381215093a853a891a861a851a850a886a751a4)) = box17503_15_gram2490_run8 := by decide +kernel

private def box17503_15_gram2490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2490_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a143812150))).map Grid.toRows)
private def box17503_15_gram2490_run16 : Option (Grid 11) := box17503_15_gram2490_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run16_eq : (box17503_15_gram2490_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a143812150)) = box17503_15_gram2490_run16 := by decide +kernel

private def box17503_15_gram2490_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2490_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a8))).map Grid.toRows)
private def box17503_15_gram2490_run24 : Option (Grid 11) := box17503_15_gram2490_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run24_eq : (box17503_15_gram2490_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a8)) = box17503_15_gram2490_run24 := by decide +kernel

private def box17503_15_gram2490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2490_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a697429661946084))).map Grid.toRows)
private def box17503_15_gram2490_run32 : Option (Grid 11) := box17503_15_gram2490_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run32_eq : (box17503_15_gram2490_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a697429661946084)) = box17503_15_gram2490_run32 := by decide +kernel

private def box17503_15_gram2490_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2490_run32.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a186714251))).map Grid.toRows)
private def box17503_15_gram2490_run40 : Option (Grid 11) := box17503_15_gram2490_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run40_eq : (box17503_15_gram2490_run32.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a186714251)) = box17503_15_gram2490_run40 := by decide +kernel

private def box17503_15_gram2490_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2490_run40.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a9439243425164803240))).map Grid.toRows)
private def box17503_15_gram2490_run48 : Option (Grid 11) := box17503_15_gram2490_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run48_eq : (box17503_15_gram2490_run40.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253324093a84296a9439243425164803240)) = box17503_15_gram2490_run48 := by decide +kernel

private def box17503_15_gram2490_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2490_run48.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253))).map Grid.toRows)
private def box17503_15_gram2490_run56 : Option (Grid 11) := box17503_15_gram2490_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run56_eq : (box17503_15_gram2490_run48.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253)) = box17503_15_gram2490_run56 := by decide +kernel

private def box17503_15_gram2490_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2490_run56.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_15_gram2490_run64 : Option (Grid 11) := box17503_15_gram2490_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2490_run64_eq : (box17503_15_gram2490_run56.bind (run row17503Orientation.signs 1 0x3210)) = box17503_15_gram2490_run64 := by decide +kernel

private theorem box17503_15_gram2490_run : box17503_15_gram2486_right.bind (run row17503Orientation.signs 65 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a14381215093a853a891a861a851a850a886a751a487a3a94387a184a154a140a1a381a081) = box17503_15_gram2490_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a14381215093a853a891a861a851a850a886a751a487a3a94387a184a154a140a1a381a081 box17503_15_gram2490_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a14381215093a853a891a861a851a850a886a751a4 box17503_15_gram2490_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a143812150 box17503_15_gram2490_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a8 box17503_15_gram2490_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a697429661946084 box17503_15_gram2490_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a186714251 box17503_15_gram2490_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a882a5a28521a482a3a2934293a253324093a84296a9439243425164803240 box17503_15_gram2490_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a882a5a28521a482a3a2934293a253 box17503_15_gram2490_run56_eq (box17503_15_gram2490_run64_eq))))))))

def box17503_15_gram2490 : Tree 11 := .close 65 0x321032a882a5a28521a482a3a2934293a253324093a84296a943924342516480324093a842966084a943924354a1867142516480321093a886a7a69742966194608492a3a943a25164802150321097a893a891a451a47183a943605254a14381215093a853a891a861a851a850a886a751a487a3a94387a184a154a140a1a381a081
private theorem box17503_15_gram2490_checked : box17503_15_gram2490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2486_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2490_run (by decide +kernel)

def box17503_15_gram2486 : Tree 11 := .split 8 0x438190a8954384a193814381a0818031 1 10 (158120333435148) box17503_15_gram2487 box17503_15_gram2490
private theorem box17503_15_gram2486_checked : box17503_15_gram2486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2485_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2486_run box17503_15_gram2486_left_eq box17503_15_gram2486_right_eq box17503_15_gram2487_checked box17503_15_gram2490_checked

private def box17503_15_gram2491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2485_right.bind (run row17503Orientation.signs 8 0x4351321097a88491a941215091a451a471836052a94153a891a851a890a850a891a4954387a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2491_run0 : Option (Grid 11) := box17503_15_gram2491_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2491_run0_eq : (box17503_15_gram2485_right.bind (run row17503Orientation.signs 8 0x4351321097a88491a941215091a451a471836052a94153a891a851a890a850a891a4954387a1a38193814381a0818031)) = box17503_15_gram2491_run0 := by decide +kernel

private def box17503_15_gram2491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2491_run0.bind (run row17503Orientation.signs 8 0x4351321097a88491a941215091a451a471836052a94153a891a851a890a850a8))).map Grid.toRows)
private def box17503_15_gram2491_run8 : Option (Grid 11) := box17503_15_gram2491_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2491_run8_eq : (box17503_15_gram2491_run0.bind (run row17503Orientation.signs 8 0x4351321097a88491a941215091a451a471836052a94153a891a851a890a850a8)) = box17503_15_gram2491_run8 := by decide +kernel

private def box17503_15_gram2491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2491_run8.bind (run row17503Orientation.signs 8 0x4351321097a88491a941215091a451a4))).map Grid.toRows)
private def box17503_15_gram2491_run16 : Option (Grid 11) := box17503_15_gram2491_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2491_run16_eq : (box17503_15_gram2491_run8.bind (run row17503Orientation.signs 8 0x4351321097a88491a941215091a451a4)) = box17503_15_gram2491_run16 := by decide +kernel

private theorem box17503_15_gram2491_run : box17503_15_gram2485_right.bind (run row17503Orientation.signs 24 0x4351321097a88491a941215091a451a471836052a94153a891a851a890a850a891a4954387a1a38193814381a0818031) = box17503_15_gram2491_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4351321097a88491a941215091a451a471836052a94153a891a851a890a850a891a4954387a1a38193814381a0818031 box17503_15_gram2491_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4351321097a88491a941215091a451a471836052a94153a891a851a890a850a8 box17503_15_gram2491_run8_eq (box17503_15_gram2491_run16_eq))

private def box17503_15_gram2491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2491_run16 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2491_left : Option (Grid 11) := box17503_15_gram2491_leftRows.map Grid.ofRows
private theorem box17503_15_gram2491_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2491_run16 0 0 1 10 (158120333435148) false = box17503_15_gram2491_left := by decide +kernel

private def box17503_15_gram2491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2491_run16 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2491_right : Option (Grid 11) := box17503_15_gram2491_rightRows.map Grid.ofRows
private theorem box17503_15_gram2491_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2491_run16 0 0 1 10 (158120333435148) true = box17503_15_gram2491_right := by decide +kernel

private def box17503_15_gram2492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2491_left.bind (run row17503Orientation.signs 8 0xa25121a0648093a886a7a697a285829551a497a895a892a3a943605254a14381a25193a851a850a851a484a154a140a1a381a941a031))).map Grid.toRows)
private def box17503_15_gram2492_run0 : Option (Grid 11) := box17503_15_gram2492_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2492_run0_eq : (box17503_15_gram2491_left.bind (run row17503Orientation.signs 8 0xa25121a0648093a886a7a697a285829551a497a895a892a3a943605254a14381a25193a851a850a851a484a154a140a1a381a941a031)) = box17503_15_gram2492_run0 := by decide +kernel

private def box17503_15_gram2492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2492_run0.bind (run row17503Orientation.signs 8 0xa25121a0648093a886a7a697a285829551a497a895a892a3a943605254a14381a25193a851a8))).map Grid.toRows)
private def box17503_15_gram2492_run8 : Option (Grid 11) := box17503_15_gram2492_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2492_run8_eq : (box17503_15_gram2492_run0.bind (run row17503Orientation.signs 8 0xa25121a0648093a886a7a697a285829551a497a895a892a3a943605254a14381a25193a851a8)) = box17503_15_gram2492_run8 := by decide +kernel

private def box17503_15_gram2492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2492_run8.bind (run row17503Orientation.signs 8 0xa25121a0648093a886a7a697a285829551a497a895a8))).map Grid.toRows)
private def box17503_15_gram2492_run16 : Option (Grid 11) := box17503_15_gram2492_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2492_run16_eq : (box17503_15_gram2492_run8.bind (run row17503Orientation.signs 8 0xa25121a0648093a886a7a697a285829551a497a895a8)) = box17503_15_gram2492_run16 := by decide +kernel

private def box17503_15_gram2492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2492_run16.bind (run row17503Orientation.signs 3 0xa25121a06480))).map Grid.toRows)
private def box17503_15_gram2492_run24 : Option (Grid 11) := box17503_15_gram2492_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2492_run24_eq : (box17503_15_gram2492_run16.bind (run row17503Orientation.signs 3 0xa25121a06480)) = box17503_15_gram2492_run24 := by decide +kernel

private theorem box17503_15_gram2492_run : box17503_15_gram2491_left.bind (run row17503Orientation.signs 27 0xa25121a0648093a886a7a697a285829551a497a895a892a3a943605254a14381a25193a851a850a851a484a154a140a1a381a941a031) = box17503_15_gram2492_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a0648093a886a7a697a285829551a497a895a892a3a943605254a14381a25193a851a850a851a484a154a140a1a381a941a031 box17503_15_gram2492_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0648093a886a7a697a285829551a497a895a892a3a943605254a14381a25193a851a8 box17503_15_gram2492_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0648093a886a7a697a285829551a497a895a8 box17503_15_gram2492_run16_eq (box17503_15_gram2492_run24_eq)))

private def box17503_15_gram2492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2492_run24 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram2492_left : Option (Grid 11) := box17503_15_gram2492_leftRows.map Grid.ofRows
private theorem box17503_15_gram2492_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2492_run24 0 0 8 10 (-72169850332888) false = box17503_15_gram2492_left := by decide +kernel

private def box17503_15_gram2492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2492_run24 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram2492_right : Option (Grid 11) := box17503_15_gram2492_rightRows.map Grid.ofRows
private theorem box17503_15_gram2492_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2492_run24 0 0 8 10 (-72169850332888) true = box17503_15_gram2492_right := by decide +kernel

private def box17503_15_gram2493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2492_left.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a861a851a886a7a697a28591a4608487a3a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram2493_run0 : Option (Grid 11) := box17503_15_gram2493_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2493_run0_eq : (box17503_15_gram2492_left.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a861a851a886a7a697a28591a4608487a3a94387a184a140a1a381a081a25121a0)) = box17503_15_gram2493_run0 := by decide +kernel

private def box17503_15_gram2493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2493_run0.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a861a851a886a7a697a28591a4608487a3))).map Grid.toRows)
private def box17503_15_gram2493_run8 : Option (Grid 11) := box17503_15_gram2493_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2493_run8_eq : (box17503_15_gram2493_run0.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a861a851a886a7a697a28591a4608487a3)) = box17503_15_gram2493_run8 := by decide +kernel

private def box17503_15_gram2493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2493_run8.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram2493_run16 : Option (Grid 11) := box17503_15_gram2493_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2493_run16_eq : (box17503_15_gram2493_run8.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a8)) = box17503_15_gram2493_run16 := by decide +kernel

private def box17503_15_gram2493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2493_run16.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251))).map Grid.toRows)
private def box17503_15_gram2493_run24 : Option (Grid 11) := box17503_15_gram2493_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2493_run24_eq : (box17503_15_gram2493_run16.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251)) = box17503_15_gram2493_run24 := by decide +kernel

private def box17503_15_gram2493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2493_run24.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a4))).map Grid.toRows)
private def box17503_15_gram2493_run32 : Option (Grid 11) := box17503_15_gram2493_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2493_run32_eq : (box17503_15_gram2493_run24.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a4)) = box17503_15_gram2493_run32 := by decide +kernel

private def box17503_15_gram2493_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2493_run32.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a251425165218240423021303210))).map Grid.toRows)
private def box17503_15_gram2493_run40 : Option (Grid 11) := box17503_15_gram2493_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2493_run40_eq : (box17503_15_gram2493_run32.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a19081a251425165218240423021303210)) = box17503_15_gram2493_run40 := by decide +kernel

private def box17503_15_gram2493_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2493_run40.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a1))).map Grid.toRows)
private def box17503_15_gram2493_run48 : Option (Grid 11) := box17503_15_gram2493_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2493_run48_eq : (box17503_15_gram2493_run40.bind (run row17503Orientation.signs 8 0x6054649260925092648290526052504254a192a1)) = box17503_15_gram2493_run48 := by decide +kernel

private def box17503_15_gram2493_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2493_run48.bind (run row17503Orientation.signs 2 0x60546492))).map Grid.toRows)
private def box17503_15_gram2493_run56 : Option (Grid 11) := box17503_15_gram2493_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2493_run56_eq : (box17503_15_gram2493_run48.bind (run row17503Orientation.signs 2 0x60546492)) = box17503_15_gram2493_run56 := by decide +kernel

private theorem box17503_15_gram2493_run : box17503_15_gram2492_left.bind (run row17503Orientation.signs 58 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a861a851a886a7a697a28591a4608487a3a94387a184a140a1a381a081a25121a0) = box17503_15_gram2493_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a861a851a886a7a697a28591a4608487a3a94387a184a140a1a381a081a25121a0 box17503_15_gram2493_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a861a851a886a7a697a28591a4608487a3 box17503_15_gram2493_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a8 box17503_15_gram2493_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251 box17503_15_gram2493_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a4 box17503_15_gram2493_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x6054649260925092648290526052504254a192a19081a251425165218240423021303210 box17503_15_gram2493_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x6054649260925092648290526052504254a192a1 box17503_15_gram2493_run48_eq (box17503_15_gram2493_run56_eq)))))))

def box17503_15_gram2493 : Tree 11 := .close 58 0x6054649260925092648290526052504254a192a19081a25142516521824042302130321032a8659886a7a697429682a5829591a451a4619492a3a943504354a14351a251425121a0648097a895a893a853a891a861a851a886a7a697a28591a4608487a3a94387a184a140a1a381a081a25121a0
private theorem box17503_15_gram2493_checked : box17503_15_gram2493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2492_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2493_run (by decide +kernel)

private def box17503_15_gram2494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2492_right.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4a94354a192a14381a25121a095a893a891a851a8a285a94384a1a381a25121a0))).map Grid.toRows)
private def box17503_15_gram2494_run0 : Option (Grid 11) := box17503_15_gram2494_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2494_run0_eq : (box17503_15_gram2492_right.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4a94354a192a14381a25121a095a893a891a851a8a285a94384a1a381a25121a0)) = box17503_15_gram2494_run0 := by decide +kernel

private def box17503_15_gram2494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2494_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4a94354a192a14381a25121a095a893a8))).map Grid.toRows)
private def box17503_15_gram2494_run8 : Option (Grid 11) := box17503_15_gram2494_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2494_run8_eq : (box17503_15_gram2494_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4a94354a192a14381a25121a095a893a8)) = box17503_15_gram2494_run8 := by decide +kernel

private def box17503_15_gram2494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2494_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4))).map Grid.toRows)
private def box17503_15_gram2494_run16 : Option (Grid 11) := box17503_15_gram2494_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2494_run16_eq : (box17503_15_gram2494_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4)) = box17503_15_gram2494_run16 := by decide +kernel

private def box17503_15_gram2494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2494_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a882a58295a251))).map Grid.toRows)
private def box17503_15_gram2494_run24 : Option (Grid 11) := box17503_15_gram2494_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2494_run24_eq : (box17503_15_gram2494_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a882a58295a251)) = box17503_15_gram2494_run24 := by decide +kernel

private def box17503_15_gram2494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2494_run24.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_15_gram2494_run32 : Option (Grid 11) := box17503_15_gram2494_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2494_run32_eq : (box17503_15_gram2494_run24.bind (run row17503Orientation.signs 1 0xa921)) = box17503_15_gram2494_run32 := by decide +kernel

private theorem box17503_15_gram2494_run : box17503_15_gram2492_right.bind (run row17503Orientation.signs 33 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4a94354a192a14381a25121a095a893a891a851a8a285a94384a1a381a25121a0) = box17503_15_gram2494_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4a94354a192a14381a25121a095a893a891a851a8a285a94384a1a381a25121a0 box17503_15_gram2494_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4a94354a192a14381a25121a095a893a8 box17503_15_gram2494_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4 box17503_15_gram2494_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa921a2802130321082a932a882a58295a251 box17503_15_gram2494_run24_eq (box17503_15_gram2494_run32_eq))))

def box17503_15_gram2494 : Tree 11 := .close 33 0xa921a2802130321082a932a882a58295a2512130321095a832a882a5829591a451a4a94354a192a14381a25121a095a893a891a851a8a285a94384a1a381a25121a0
private theorem box17503_15_gram2494_checked : box17503_15_gram2494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2492_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2494_run (by decide +kernel)

def box17503_15_gram2492 : Tree 11 := .split 27 0xa25121a0648093a886a7a697a285829551a497a895a892a3a943605254a14381a25193a851a850a851a484a154a140a1a381a941a031 8 10 (-72169850332888) box17503_15_gram2493 box17503_15_gram2494
private theorem box17503_15_gram2492_checked : box17503_15_gram2492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2491_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2492_run box17503_15_gram2492_left_eq box17503_15_gram2492_right_eq box17503_15_gram2493_checked box17503_15_gram2494_checked

private def box17503_15_gram2495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2491_right.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7a69791a451a487a384a3708387a175a184a154a170a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_15_gram2495_run0 : Option (Grid 11) := box17503_15_gram2495_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2495_run0_eq : (box17503_15_gram2491_right.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7a69791a451a487a384a3708387a175a184a154a170a140a1a381a081a941a031)) = box17503_15_gram2495_run0 := by decide +kernel

private def box17503_15_gram2495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2495_run0.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7a69791a451a487a384a3708387a175a1))).map Grid.toRows)
private def box17503_15_gram2495_run8 : Option (Grid 11) := box17503_15_gram2495_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2495_run8_eq : (box17503_15_gram2495_run0.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7a69791a451a487a384a3708387a175a1)) = box17503_15_gram2495_run8 := by decide +kernel

private def box17503_15_gram2495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2495_run8.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7))).map Grid.toRows)
private def box17503_15_gram2495_run16 : Option (Grid 11) := box17503_15_gram2495_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2495_run16_eq : (box17503_15_gram2495_run8.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7)) = box17503_15_gram2495_run16 := by decide +kernel

private def box17503_15_gram2495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2495_run16.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480))).map Grid.toRows)
private def box17503_15_gram2495_run24 : Option (Grid 11) := box17503_15_gram2495_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2495_run24_eq : (box17503_15_gram2495_run16.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480)) = box17503_15_gram2495_run24 := by decide +kernel

private def box17503_15_gram2495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2495_run24.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a46194))).map Grid.toRows)
private def box17503_15_gram2495_run32 : Option (Grid 11) := box17503_15_gram2495_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2495_run32_eq : (box17503_15_gram2495_run24.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a46194)) = box17503_15_gram2495_run32 := by decide +kernel

private def box17503_15_gram2495_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2495_run32.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170))).map Grid.toRows)
private def box17503_15_gram2495_run40 : Option (Grid 11) := box17503_15_gram2495_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2495_run40_eq : (box17503_15_gram2495_run32.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170)) = box17503_15_gram2495_run40 := by decide +kernel

private def box17503_15_gram2495_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2495_run40.bind (run row17503Orientation.signs 7 0x20a8a09882a5a285a08582a3a293))).map Grid.toRows)
private def box17503_15_gram2495_run48 : Option (Grid 11) := box17503_15_gram2495_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2495_run48_eq : (box17503_15_gram2495_run40.bind (run row17503Orientation.signs 7 0x20a8a09882a5a285a08582a3a293)) = box17503_15_gram2495_run48 := by decide +kernel

private theorem box17503_15_gram2495_run : box17503_15_gram2491_right.bind (run row17503Orientation.signs 55 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7a69791a451a487a384a3708387a175a184a154a170a140a1a381a081a941a031) = box17503_15_gram2495_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7a69791a451a487a384a3708387a175a184a154a170a140a1a381a081a941a031 box17503_15_gram2495_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7a69791a451a487a384a3708387a175a1 box17503_15_gram2495_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7 box17503_15_gram2495_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480 box17503_15_gram2495_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a46194 box17503_15_gram2495_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170 box17503_15_gram2495_run40_eq (box17503_15_gram2495_run48_eq))))))

def box17503_15_gram2495 : Tree 11 := .close 55 0x20a8a09882a5a285a08582a3a293a2539052504254a192717261a9412170324097a895a893a8429691a451a4619492a354a14351a25172514251a9416480215093a853a891a861a851a850a886a7a69791a451a487a384a3708387a175a184a154a170a140a1a381a081a941a031
private theorem box17503_15_gram2495_checked : box17503_15_gram2495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2491_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2495_run (by decide +kernel)

def box17503_15_gram2491 : Tree 11 := .split 24 0x4351321097a88491a941215091a451a471836052a94153a891a851a890a850a891a4954387a1a38193814381a0818031 1 10 (158120333435148) box17503_15_gram2492 box17503_15_gram2495
private theorem box17503_15_gram2491_checked : box17503_15_gram2491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2485_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2491_run box17503_15_gram2491_left_eq box17503_15_gram2491_right_eq box17503_15_gram2492_checked box17503_15_gram2495_checked

def box17503_15_gram2485 : Tree 11 := .split 12 0x84a554a1a9419031503153a891a851a891a484a1a981a381 1 8 (165292165390749) box17503_15_gram2486 box17503_15_gram2491
private theorem box17503_15_gram2485_checked : box17503_15_gram2485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2484_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2485_run box17503_15_gram2485_left_eq box17503_15_gram2485_right_eq box17503_15_gram2486_checked box17503_15_gram2491_checked

private def box17503_15_gram2496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2484_right.bind (run row17503Orientation.signs 4 0xa941903191a491a8))).map Grid.toRows)
private def box17503_15_gram2496_run0 : Option (Grid 11) := box17503_15_gram2496_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2496_run0_eq : (box17503_15_gram2484_right.bind (run row17503Orientation.signs 4 0xa941903191a491a8)) = box17503_15_gram2496_run0 := by decide +kernel

private theorem box17503_15_gram2496_run : box17503_15_gram2484_right.bind (run row17503Orientation.signs 4 0xa941903191a491a8) = box17503_15_gram2496_run0 :=
  box17503_15_gram2496_run0_eq

private def box17503_15_gram2496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2496_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2496_left : Option (Grid 11) := box17503_15_gram2496_leftRows.map Grid.ofRows
private theorem box17503_15_gram2496_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2496_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2496_left := by decide +kernel

private def box17503_15_gram2496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2496_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2496_right : Option (Grid 11) := box17503_15_gram2496_rightRows.map Grid.ofRows
private theorem box17503_15_gram2496_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2496_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2496_right := by decide +kernel

private def box17503_15_gram2497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2496_left.bind (run row17503Orientation.signs 8 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2497_run0 : Option (Grid 11) := box17503_15_gram2497_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2497_run0_eq : (box17503_15_gram2496_left.bind (run row17503Orientation.signs 8 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a884a1a381a0818031)) = box17503_15_gram2497_run0 := by decide +kernel

private def box17503_15_gram2497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2497_run0.bind (run row17503Orientation.signs 8 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381))).map Grid.toRows)
private def box17503_15_gram2497_run8 : Option (Grid 11) := box17503_15_gram2497_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2497_run8_eq : (box17503_15_gram2497_run0.bind (run row17503Orientation.signs 8 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381)) = box17503_15_gram2497_run8 := by decide +kernel

private def box17503_15_gram2497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2497_run8.bind (run row17503Orientation.signs 8 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2497_run16 : Option (Grid 11) := box17503_15_gram2497_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2497_run16_eq : (box17503_15_gram2497_run8.bind (run row17503Orientation.signs 8 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a285)) = box17503_15_gram2497_run16 := by decide +kernel

private def box17503_15_gram2497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2497_run16.bind (run row17503Orientation.signs 8 0x93a8a285928582a095a8a285a94382a093a8))).map Grid.toRows)
private def box17503_15_gram2497_run24 : Option (Grid 11) := box17503_15_gram2497_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2497_run24_eq : (box17503_15_gram2497_run16.bind (run row17503Orientation.signs 8 0x93a8a285928582a095a8a285a94382a093a8)) = box17503_15_gram2497_run24 := by decide +kernel

private def box17503_15_gram2497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2497_run24.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_15_gram2497_run32 : Option (Grid 11) := box17503_15_gram2497_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2497_run32_eq : (box17503_15_gram2497_run24.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_15_gram2497_run32 := by decide +kernel

private theorem box17503_15_gram2497_run : box17503_15_gram2496_left.bind (run row17503Orientation.signs 33 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a884a1a381a0818031) = box17503_15_gram2497_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a884a1a381a0818031 box17503_15_gram2497_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381 box17503_15_gram2497_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a285 box17503_15_gram2497_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a285928582a095a8a285a94382a093a8 box17503_15_gram2497_run24_eq (box17503_15_gram2497_run32_eq))))

private def box17503_15_gram2497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2497_run32 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2497_left : Option (Grid 11) := box17503_15_gram2497_leftRows.map Grid.ofRows
private theorem box17503_15_gram2497_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2497_run32 0 0 1 10 (158120333435148) false = box17503_15_gram2497_left := by decide +kernel

private def box17503_15_gram2497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2497_run32 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2497_right : Option (Grid 11) := box17503_15_gram2497_rightRows.map Grid.ofRows
private theorem box17503_15_gram2497_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2497_run32 0 0 1 10 (158120333435148) true = box17503_15_gram2497_right := by decide +kernel

private def box17503_15_gram2498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2497_left.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809140913090a8a2984098829592859184a94390524381849095a893a8a2859285a9439052438182a095a893a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2498_run0 : Option (Grid 11) := box17503_15_gram2498_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2498_run0_eq : (box17503_15_gram2497_left.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809140913090a8a2984098829592859184a94390524381849095a893a8a2859285a9439052438182a095a893a850a8a94384a140a1a381a081)) = box17503_15_gram2498_run0 := by decide +kernel

private def box17503_15_gram2498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2498_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809140913090a8a2984098829592859184a94390524381849095a893a8a2859285a9439052438182a0))).map Grid.toRows)
private def box17503_15_gram2498_run8 : Option (Grid 11) := box17503_15_gram2498_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2498_run8_eq : (box17503_15_gram2498_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809140913090a8a2984098829592859184a94390524381849095a893a8a2859285a9439052438182a0)) = box17503_15_gram2498_run8 := by decide +kernel

private def box17503_15_gram2498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2498_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809140913090a8a2984098829592859184a943905243818490))).map Grid.toRows)
private def box17503_15_gram2498_run16 : Option (Grid 11) := box17503_15_gram2498_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2498_run16_eq : (box17503_15_gram2498_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809140913090a8a2984098829592859184a943905243818490)) = box17503_15_gram2498_run16 := by decide +kernel

private def box17503_15_gram2498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2498_run16.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809140913090a8a298))).map Grid.toRows)
private def box17503_15_gram2498_run24 : Option (Grid 11) := box17503_15_gram2498_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2498_run24_eq : (box17503_15_gram2498_run16.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809140913090a8a298)) = box17503_15_gram2498_run24 := by decide +kernel

private def box17503_15_gram2498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2498_run24.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_15_gram2498_run32 : Option (Grid 11) := box17503_15_gram2498_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2498_run32_eq : (box17503_15_gram2498_run24.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_15_gram2498_run32 := by decide +kernel

private theorem box17503_15_gram2498_run : box17503_15_gram2497_left.bind (run row17503Orientation.signs 33 0x90a290a1a941a041a9809140913090a8a2984098829592859184a94390524381849095a893a8a2859285a9439052438182a095a893a850a8a94384a140a1a381a081) = box17503_15_gram2498_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x90a290a1a941a041a9809140913090a8a2984098829592859184a94390524381849095a893a8a2859285a9439052438182a095a893a850a8a94384a140a1a381a081 box17503_15_gram2498_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x90a290a1a941a041a9809140913090a8a2984098829592859184a94390524381849095a893a8a2859285a9439052438182a0 box17503_15_gram2498_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x90a290a1a941a041a9809140913090a8a2984098829592859184a943905243818490 box17503_15_gram2498_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x90a290a1a941a041a9809140913090a8a298 box17503_15_gram2498_run24_eq (box17503_15_gram2498_run32_eq))))

def box17503_15_gram2498 : Tree 11 := .close 33 0x90a290a1a941a041a9809140913090a8a2984098829592859184a94390524381849095a893a8a2859285a9439052438182a095a893a850a8a94384a140a1a381a081
private theorem box17503_15_gram2498_checked : box17503_15_gram2498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2497_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2498_run (by decide +kernel)

private def box17503_15_gram2499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2497_right.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285a943504354a1438182a021a095a893a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2499_run0 : Option (Grid 11) := box17503_15_gram2499_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2499_run0_eq : (box17503_15_gram2497_right.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285a943504354a1438182a021a095a893a853a851a850a8a94384a140a1a381a081)) = box17503_15_gram2499_run0 := by decide +kernel

private def box17503_15_gram2499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2499_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285a943504354a1438182a021a095a893a8))).map Grid.toRows)
private def box17503_15_gram2499_run8 : Option (Grid 11) := box17503_15_gram2499_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2499_run8_eq : (box17503_15_gram2499_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285a943504354a1438182a021a095a893a8)) = box17503_15_gram2499_run8 := by decide +kernel

private def box17503_15_gram2499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2499_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285))).map Grid.toRows)
private def box17503_15_gram2499_run16 : Option (Grid 11) := box17503_15_gram2499_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2499_run16_eq : (box17503_15_gram2499_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285)) = box17503_15_gram2499_run16 := by decide +kernel

private def box17503_15_gram2499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2499_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490))).map Grid.toRows)
private def box17503_15_gram2499_run24 : Option (Grid 11) := box17503_15_gram2499_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2499_run24_eq : (box17503_15_gram2499_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490)) = box17503_15_gram2499_run24 := by decide +kernel

private def box17503_15_gram2499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2499_run24.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a098))).map Grid.toRows)
private def box17503_15_gram2499_run32 : Option (Grid 11) := box17503_15_gram2499_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2499_run32_eq : (box17503_15_gram2499_run24.bind (run row17503Orientation.signs 8 0x409880944093905292a140a1a251213032a993a8a2985198a098)) = box17503_15_gram2499_run32 := by decide +kernel

private def box17503_15_gram2499_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2499_run32.bind (run row17503Orientation.signs 5 0x409880944093905292a1))).map Grid.toRows)
private def box17503_15_gram2499_run40 : Option (Grid 11) := box17503_15_gram2499_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2499_run40_eq : (box17503_15_gram2499_run32.bind (run row17503Orientation.signs 5 0x409880944093905292a1)) = box17503_15_gram2499_run40 := by decide +kernel

private theorem box17503_15_gram2499_run : box17503_15_gram2497_right.bind (run row17503Orientation.signs 45 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285a943504354a1438182a021a095a893a853a851a850a8a94384a140a1a381a081) = box17503_15_gram2499_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285a943504354a1438182a021a095a893a853a851a850a8a94384a140a1a381a081 box17503_15_gram2499_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285a943504354a1438182a021a095a893a8 box17503_15_gram2499_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285 box17503_15_gram2499_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490 box17503_15_gram2499_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x409880944093905292a140a1a251213032a993a8a2985198a098 box17503_15_gram2499_run32_eq (box17503_15_gram2499_run40_eq)))))

def box17503_15_gram2499 : Tree 11 := .close 45 0x409880944093905292a140a1a251213032a993a8a2985198a0988295a28591a4a9435043905243818490918092859052321095a893a890a89285a943504354a1438182a021a095a893a853a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram2499_checked : box17503_15_gram2499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2497_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2499_run (by decide +kernel)

def box17503_15_gram2497 : Tree 11 := .split 33 0x93a8a285928582a095a8a285a94382a093a8a285a94382a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a884a1a381a0818031 1 10 (158120333435148) box17503_15_gram2498 box17503_15_gram2499
private theorem box17503_15_gram2497_checked : box17503_15_gram2497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2496_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2497_run box17503_15_gram2497_left_eq box17503_15_gram2497_right_eq box17503_15_gram2498_checked box17503_15_gram2499_checked

private def box17503_15_gram2500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2496_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381903153a891a851a884a150a1a381a08184318031))).map Grid.toRows)
private def box17503_15_gram2500_run0 : Option (Grid 11) := box17503_15_gram2500_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2500_run0_eq : (box17503_15_gram2496_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381903153a891a851a884a150a1a381a08184318031)) = box17503_15_gram2500_run0 := by decide +kernel

private def box17503_15_gram2500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2500_run0.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381903153a8))).map Grid.toRows)
private def box17503_15_gram2500_run8 : Option (Grid 11) := box17503_15_gram2500_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2500_run8_eq : (box17503_15_gram2500_run0.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381903153a8)) = box17503_15_gram2500_run8 := by decide +kernel

private theorem box17503_15_gram2500_run : box17503_15_gram2496_right.bind (run row17503Orientation.signs 16 0x93a8a943954354a193814381903153a891a851a884a150a1a381a08184318031) = box17503_15_gram2500_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a943954354a193814381903153a891a851a884a150a1a381a08184318031 box17503_15_gram2500_run0_eq (box17503_15_gram2500_run8_eq)

private def box17503_15_gram2500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2500_run8 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2500_left : Option (Grid 11) := box17503_15_gram2500_leftRows.map Grid.ofRows
private theorem box17503_15_gram2500_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2500_run8 0 0 1 10 (158120333435148) false = box17503_15_gram2500_left := by decide +kernel

private def box17503_15_gram2500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2500_run8 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2500_right : Option (Grid 11) := box17503_15_gram2500_rightRows.map Grid.ofRows
private theorem box17503_15_gram2500_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2500_run8 0 0 1 10 (158120333435148) true = box17503_15_gram2500_right := by decide +kernel

private def box17503_15_gram2501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2500_left.bind (run row17503Orientation.signs 8 0x82959285a25182a0215095a893a8a943504354a14381a25193a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2501_run0 : Option (Grid 11) := box17503_15_gram2501_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2501_run0_eq : (box17503_15_gram2500_left.bind (run row17503Orientation.signs 8 0x82959285a25182a0215095a893a8a943504354a14381a25193a851a850a851a4a94384a154a140a1a381a081)) = box17503_15_gram2501_run0 := by decide +kernel

private def box17503_15_gram2501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2501_run0.bind (run row17503Orientation.signs 8 0x82959285a25182a0215095a893a8a943504354a14381a25193a851a8))).map Grid.toRows)
private def box17503_15_gram2501_run8 : Option (Grid 11) := box17503_15_gram2501_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2501_run8_eq : (box17503_15_gram2501_run0.bind (run row17503Orientation.signs 8 0x82959285a25182a0215095a893a8a943504354a14381a25193a851a8)) = box17503_15_gram2501_run8 := by decide +kernel

private def box17503_15_gram2501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2501_run8.bind (run row17503Orientation.signs 6 0x82959285a25182a0215095a8))).map Grid.toRows)
private def box17503_15_gram2501_run16 : Option (Grid 11) := box17503_15_gram2501_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2501_run16_eq : (box17503_15_gram2501_run8.bind (run row17503Orientation.signs 6 0x82959285a25182a0215095a8)) = box17503_15_gram2501_run16 := by decide +kernel

private theorem box17503_15_gram2501_run : box17503_15_gram2500_left.bind (run row17503Orientation.signs 22 0x82959285a25182a0215095a893a8a943504354a14381a25193a851a850a851a4a94384a154a140a1a381a081) = box17503_15_gram2501_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x82959285a25182a0215095a893a8a943504354a14381a25193a851a850a851a4a94384a154a140a1a381a081 box17503_15_gram2501_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x82959285a25182a0215095a893a8a943504354a14381a25193a851a8 box17503_15_gram2501_run8_eq (box17503_15_gram2501_run16_eq))

private def box17503_15_gram2501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2501_run16 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram2501_left : Option (Grid 11) := box17503_15_gram2501_leftRows.map Grid.ofRows
private theorem box17503_15_gram2501_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2501_run16 0 0 8 10 (-59891209889708) false = box17503_15_gram2501_left := by decide +kernel

private def box17503_15_gram2501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2501_run16 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram2501_right : Option (Grid 11) := box17503_15_gram2501_rightRows.map Grid.ofRows
private theorem box17503_15_gram2501_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2501_run16 0 0 8 10 (-59891209889708) true = box17503_15_gram2501_right := by decide +kernel

private def box17503_15_gram2502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2501_left.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943904390524381a251425182a0215064a995a851a850a8a285a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2502_run0 : Option (Grid 11) := box17503_15_gram2502_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2502_run0_eq : (box17503_15_gram2501_left.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943904390524381a251425182a0215064a995a851a850a8a285a94384a1a381a081)) = box17503_15_gram2502_run0 := by decide +kernel

private def box17503_15_gram2502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2502_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943904390524381a251425182a0215064a9))).map Grid.toRows)
private def box17503_15_gram2502_run8 : Option (Grid 11) := box17503_15_gram2502_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2502_run8_eq : (box17503_15_gram2502_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943904390524381a251425182a0215064a9)) = box17503_15_gram2502_run8 := by decide +kernel

private def box17503_15_gram2502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2502_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943))).map Grid.toRows)
private def box17503_15_gram2502_run16 : Option (Grid 11) := box17503_15_gram2502_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2502_run16_eq : (box17503_15_gram2502_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943)) = box17503_15_gram2502_run16 := by decide +kernel

private def box17503_15_gram2502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2502_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a1a251428091802180423021303210))).map Grid.toRows)
private def box17503_15_gram2502_run24 : Option (Grid 11) := box17503_15_gram2502_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2502_run24_eq : (box17503_15_gram2502_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a1a251428091802180423021303210)) = box17503_15_gram2502_run24 := by decide +kernel

private def box17503_15_gram2502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2502_run24.bind (run row17503Orientation.signs 4 0x3210329421944293))).map Grid.toRows)
private def box17503_15_gram2502_run32 : Option (Grid 11) := box17503_15_gram2502_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2502_run32_eq : (box17503_15_gram2502_run24.bind (run row17503Orientation.signs 4 0x3210329421944293)) = box17503_15_gram2502_run32 := by decide +kernel

private theorem box17503_15_gram2502_run : box17503_15_gram2501_left.bind (run row17503Orientation.signs 36 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943904390524381a251425182a0215064a995a851a850a8a285a94384a1a381a081) = box17503_15_gram2502_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943904390524381a251425182a0215064a995a851a850a8a285a94384a1a381a081 box17503_15_gram2502_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943904390524381a251425182a0215064a9 box17503_15_gram2502_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943 box17503_15_gram2502_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321032942194429392a1a251428091802180423021303210 box17503_15_gram2502_run24_eq (box17503_15_gram2502_run32_eq))))

def box17503_15_gram2502 : Tree 11 := .close 36 0x321032942194429392a1a25142809180218042302130321093a832a842968295928591a451a4a943904390524381a251425182a0215064a995a851a850a8a285a94384a1a381a081
private theorem box17503_15_gram2502_checked : box17503_15_gram2502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2501_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2502_run (by decide +kernel)

private def box17503_15_gram2503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2501_right.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285928591a4a9439043425182a064a995a893a853a851a8a285a94340a1a381a081))).map Grid.toRows)
private def box17503_15_gram2503_run0 : Option (Grid 11) := box17503_15_gram2503_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2503_run0_eq : (box17503_15_gram2501_right.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285928591a4a9439043425182a064a995a893a853a851a8a285a94340a1a381a081)) = box17503_15_gram2503_run0 := by decide +kernel

private def box17503_15_gram2503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2503_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285928591a4a9439043425182a064a995a8))).map Grid.toRows)
private def box17503_15_gram2503_run8 : Option (Grid 11) := box17503_15_gram2503_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2503_run8_eq : (box17503_15_gram2503_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285928591a4a9439043425182a064a995a8)) = box17503_15_gram2503_run8 := by decide +kernel

private def box17503_15_gram2503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2503_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285))).map Grid.toRows)
private def box17503_15_gram2503_run16 : Option (Grid 11) := box17503_15_gram2503_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2503_run16_eq : (box17503_15_gram2503_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285)) = box17503_15_gram2503_run16 := by decide +kernel

private def box17503_15_gram2503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2503_run16.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a1a2804280))).map Grid.toRows)
private def box17503_15_gram2503_run24 : Option (Grid 11) := box17503_15_gram2503_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2503_run24_eq : (box17503_15_gram2503_run16.bind (run row17503Orientation.signs 8 0x2054429350435092905254a192a1a2804280)) = box17503_15_gram2503_run24 := by decide +kernel

private def box17503_15_gram2503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2503_run24.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_15_gram2503_run32 : Option (Grid 11) := box17503_15_gram2503_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2503_run32_eq : (box17503_15_gram2503_run24.bind (run row17503Orientation.signs 1 0x2054)) = box17503_15_gram2503_run32 := by decide +kernel

private theorem box17503_15_gram2503_run : box17503_15_gram2501_right.bind (run row17503Orientation.signs 33 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285928591a4a9439043425182a064a995a893a853a851a8a285a94340a1a381a081) = box17503_15_gram2503_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285928591a4a9439043425182a064a995a893a853a851a8a285a94340a1a381a081 box17503_15_gram2503_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285928591a4a9439043425182a064a995a8 box17503_15_gram2503_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285 box17503_15_gram2503_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x2054429350435092905254a192a1a2804280 box17503_15_gram2503_run24_eq (box17503_15_gram2503_run32_eq))))

def box17503_15_gram2503 : Tree 11 := .close 33 0x2054429350435092905254a192a1a2804280218032404230213032a842968295a285928591a4a9439043425182a064a995a893a853a851a8a285a94340a1a381a081
private theorem box17503_15_gram2503_checked : box17503_15_gram2503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2501_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2503_run (by decide +kernel)

def box17503_15_gram2501 : Tree 11 := .split 22 0x82959285a25182a0215095a893a8a943504354a14381a25193a851a850a851a4a94384a154a140a1a381a081 8 10 (-59891209889708) box17503_15_gram2502 box17503_15_gram2503
private theorem box17503_15_gram2501_checked : box17503_15_gram2501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2500_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2501_run box17503_15_gram2501_left_eq box17503_15_gram2501_right_eq box17503_15_gram2502_checked box17503_15_gram2503_checked

private def box17503_15_gram2504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2500_right.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4a943504354a1438193a853a851a850a851a4a94384a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_15_gram2504_run0 : Option (Grid 11) := box17503_15_gram2504_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2504_run0_eq : (box17503_15_gram2500_right.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4a943504354a1438193a853a851a850a851a4a94384a154a140a1a381a081a031)) = box17503_15_gram2504_run0 := by decide +kernel

private def box17503_15_gram2504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2504_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4a943504354a1438193a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram2504_run8 : Option (Grid 11) := box17503_15_gram2504_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2504_run8_eq : (box17503_15_gram2504_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4a943504354a1438193a853a851a850a8)) = box17503_15_gram2504_run8 := by decide +kernel

private def box17503_15_gram2504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2504_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4))).map Grid.toRows)
private def box17503_15_gram2504_run16 : Option (Grid 11) := box17503_15_gram2504_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2504_run16_eq : (box17503_15_gram2504_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4)) = box17503_15_gram2504_run16 := by decide +kernel

private def box17503_15_gram2504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2504_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a84296))).map Grid.toRows)
private def box17503_15_gram2504_run24 : Option (Grid 11) := box17503_15_gram2504_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2504_run24_eq : (box17503_15_gram2504_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a84296)) = box17503_15_gram2504_run24 := by decide +kernel

private def box17503_15_gram2504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2504_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a94392439043))).map Grid.toRows)
private def box17503_15_gram2504_run32 : Option (Grid 11) := box17503_15_gram2504_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2504_run32_eq : (box17503_15_gram2504_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a94392439043)) = box17503_15_gram2504_run32 := by decide +kernel

private def box17503_15_gram2504_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2504_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a8))).map Grid.toRows)
private def box17503_15_gram2504_run40 : Option (Grid 11) := box17503_15_gram2504_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2504_run40_eq : (box17503_15_gram2504_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25191802130321093a8)) = box17503_15_gram2504_run40 := by decide +kernel

private def box17503_15_gram2504_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2504_run40.bind (run row17503Orientation.signs 2 0x31203254))).map Grid.toRows)
private def box17503_15_gram2504_run48 : Option (Grid 11) := box17503_15_gram2504_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2504_run48_eq : (box17503_15_gram2504_run40.bind (run row17503Orientation.signs 2 0x31203254)) = box17503_15_gram2504_run48 := by decide +kernel

private theorem box17503_15_gram2504_run : box17503_15_gram2500_right.bind (run row17503Orientation.signs 50 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4a943504354a1438193a853a851a850a851a4a94384a154a140a1a381a081a031) = box17503_15_gram2504_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4a943504354a1438193a853a851a850a851a4a94384a154a140a1a381a081a031 box17503_15_gram2504_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4a943504354a1438193a853a851a850a8 box17503_15_gram2504_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4 box17503_15_gram2504_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a84296 box17503_15_gram2504_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a94392439043 box17503_15_gram2504_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x312032542154429392a1a25191802130321093a8 box17503_15_gram2504_run40_eq (box17503_15_gram2504_run48_eq))))))

def box17503_15_gram2504 : Tree 11 := .close 50 0x312032542154429392a1a25191802130321093a832a8429682a5a28591a4a943924390439052a25142512130321093a832a8429682a5829592a3a251215064a995a851a4a943504354a1438193a853a851a850a851a4a94384a154a140a1a381a081a031
private theorem box17503_15_gram2504_checked : box17503_15_gram2504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2500_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2504_run (by decide +kernel)

def box17503_15_gram2500 : Tree 11 := .split 16 0x93a8a943954354a193814381903153a891a851a884a150a1a381a08184318031 1 10 (158120333435148) box17503_15_gram2501 box17503_15_gram2504
private theorem box17503_15_gram2500_checked : box17503_15_gram2500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2496_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2500_run box17503_15_gram2500_left_eq box17503_15_gram2500_right_eq box17503_15_gram2501_checked box17503_15_gram2504_checked

def box17503_15_gram2496 : Tree 11 := .split 4 0xa941903191a491a8 1 8 (165292165390749) box17503_15_gram2497 box17503_15_gram2500
private theorem box17503_15_gram2496_checked : box17503_15_gram2496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2484_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2496_run box17503_15_gram2496_left_eq box17503_15_gram2496_right_eq box17503_15_gram2497_checked box17503_15_gram2500_checked

def box17503_15_gram2484 : Tree 11 := .split 3 0x938151a4a031 8 10 (-66030530111298) box17503_15_gram2485 box17503_15_gram2496
theorem box17503_15_gram2484_checked : box17503_15_gram2484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2483_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2484_run box17503_15_gram2484_left_eq box17503_15_gram2484_right_eq box17503_15_gram2485_checked box17503_15_gram2496_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
