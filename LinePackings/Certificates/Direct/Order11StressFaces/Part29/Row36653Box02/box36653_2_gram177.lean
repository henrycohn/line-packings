module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

/-! # Gram checks for row 36653 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_2_gram177_run : box36653_2_gram103_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram103_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram103_right

private def box36653_2_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram103_right 0 0 0 5 (143861397634743) false).map Grid.toRows)
private def box36653_2_gram177_left : Option (Grid 11) := box36653_2_gram177_leftRows.map Grid.ofRows
private theorem box36653_2_gram177_left_eq : splitChild? row36653Orientation.signs box36653_2_gram103_right 0 0 0 5 (143861397634743) false = box36653_2_gram177_left := by decide +kernel

private def box36653_2_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram103_right 0 0 0 5 (143861397634743) true).map Grid.toRows)
private def box36653_2_gram177_right : Option (Grid 11) := box36653_2_gram177_rightRows.map Grid.ofRows
private theorem box36653_2_gram177_right_eq : splitChild? row36653Orientation.signs box36653_2_gram103_right 0 0 0 5 (143861397634743) true = box36653_2_gram177_right := by decide +kernel

private def box36653_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram177_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_2_gram178_run0 : Option (Grid 11) := box36653_2_gram178_run0Rows.map Grid.ofRows
private theorem box36653_2_gram178_run0_eq : (box36653_2_gram177_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_2_gram178_run0 := by decide +kernel

private theorem box36653_2_gram178_run : box36653_2_gram177_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_2_gram178_run0 :=
  box36653_2_gram178_run0_eq

private def box36653_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram178_run0 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram178_left : Option (Grid 11) := box36653_2_gram178_leftRows.map Grid.ofRows
private theorem box36653_2_gram178_left_eq : splitChild? row36653Orientation.signs box36653_2_gram178_run0 0 0 5 8 (-40569534647558) false = box36653_2_gram178_left := by decide +kernel

private def box36653_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram178_run0 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram178_right : Option (Grid 11) := box36653_2_gram178_rightRows.map Grid.ofRows
private theorem box36653_2_gram178_right_eq : splitChild? row36653Orientation.signs box36653_2_gram178_run0 0 0 5 8 (-40569534647558) true = box36653_2_gram178_right := by decide +kernel

private theorem box36653_2_gram179_run : box36653_2_gram178_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram178_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram178_left

private def box36653_2_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram178_left 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram179_left : Option (Grid 11) := box36653_2_gram179_leftRows.map Grid.ofRows
private theorem box36653_2_gram179_left_eq : splitChild? row36653Orientation.signs box36653_2_gram178_left 0 0 0 8 (40569534647557) false = box36653_2_gram179_left := by decide +kernel

private def box36653_2_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram178_left 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram179_right : Option (Grid 11) := box36653_2_gram179_rightRows.map Grid.ofRows
private theorem box36653_2_gram179_right_eq : splitChild? row36653Orientation.signs box36653_2_gram178_left 0 0 0 8 (40569534647557) true = box36653_2_gram179_right := by decide +kernel

private def box36653_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram179_left.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a0856085a052603240515480652053103210a2856085a08365824081318082508150))).map Grid.toRows)
private def box36653_2_gram180_run0 : Option (Grid 11) := box36653_2_gram180_run0Rows.map Grid.ofRows
private theorem box36653_2_gram180_run0_eq : (box36653_2_gram179_left.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a0856085a052603240515480652053103210a2856085a08365824081318082508150)) = box36653_2_gram180_run0 := by decide +kernel

private def box36653_2_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run0.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a0856085a052603240515480652053103210))).map Grid.toRows)
private def box36653_2_gram180_run8 : Option (Grid 11) := box36653_2_gram180_run8Rows.map Grid.ofRows
private theorem box36653_2_gram180_run8_eq : (box36653_2_gram180_run0.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a0856085a052603240515480652053103210)) = box36653_2_gram180_run8 := by decide +kernel

private def box36653_2_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run8.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a085))).map Grid.toRows)
private def box36653_2_gram180_run16 : Option (Grid 11) := box36653_2_gram180_run16Rows.map Grid.ofRows
private theorem box36653_2_gram180_run16_eq : (box36653_2_gram180_run8.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a085)) = box36653_2_gram180_run16 := by decide +kernel

private def box36653_2_gram180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run16.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a365405154806520))).map Grid.toRows)
private def box36653_2_gram180_run24 : Option (Grid 11) := box36653_2_gram180_run24Rows.map Grid.ofRows
private theorem box36653_2_gram180_run24_eq : (box36653_2_gram180_run16.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a365405154806520)) = box36653_2_gram180_run24 := by decide +kernel

private def box36653_2_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run24.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a054803250))).map Grid.toRows)
private def box36653_2_gram180_run32 : Option (Grid 11) := box36653_2_gram180_run32Rows.map Grid.ofRows
private theorem box36653_2_gram180_run32_eq : (box36653_2_gram180_run24.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a054803250)) = box36653_2_gram180_run32 := by decide +kernel

private def box36653_2_gram180_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run32.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a3653165))).map Grid.toRows)
private def box36653_2_gram180_run40 : Option (Grid 11) := box36653_2_gram180_run40Rows.map Grid.ofRows
private theorem box36653_2_gram180_run40_eq : (box36653_2_gram180_run32.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a3653165)) = box36653_2_gram180_run40 := by decide +kernel

private def box36653_2_gram180_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run40.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a480548081404230))).map Grid.toRows)
private def box36653_2_gram180_run48 : Option (Grid 11) := box36653_2_gram180_run48Rows.map Grid.ofRows
private theorem box36653_2_gram180_run48_eq : (box36653_2_gram180_run40.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a480548081404230)) = box36653_2_gram180_run48 := by decide +kernel

private def box36653_2_gram180_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run48.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a16531656184))).map Grid.toRows)
private def box36653_2_gram180_run56 : Option (Grid 11) := box36653_2_gram180_run56Rows.map Grid.ofRows
private theorem box36653_2_gram180_run56_eq : (box36653_2_gram180_run48.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a480648021306420542032104286a16531656184)) = box36653_2_gram180_run56 := by decide +kernel

private def box36653_2_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run56.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a4806480))).map Grid.toRows)
private def box36653_2_gram180_run64 : Option (Grid 11) := box36653_2_gram180_run64Rows.map Grid.ofRows
private theorem box36653_2_gram180_run64_eq : (box36653_2_gram180_run56.bind (run row36653Orientation.signs 8 0x42104286408621a46084806460324051a4806480)) = box36653_2_gram180_run64 := by decide +kernel

private def box36653_2_gram180_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram180_run64.bind (run row36653Orientation.signs 2 0x42104286))).map Grid.toRows)
private def box36653_2_gram180_run72 : Option (Grid 11) := box36653_2_gram180_run72Rows.map Grid.ofRows
private theorem box36653_2_gram180_run72_eq : (box36653_2_gram180_run64.bind (run row36653Orientation.signs 2 0x42104286)) = box36653_2_gram180_run72 := by decide +kernel

private theorem box36653_2_gram180_run : box36653_2_gram179_left.bind (run row36653Orientation.signs 74 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a0856085a052603240515480652053103210a2856085a08365824081318082508150) = box36653_2_gram180_run72 :=
  run_from_eq row36653Orientation.signs 8 66 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a0856085a052603240515480652053103210a2856085a08365824081318082508150 box36653_2_gram180_run0_eq (run_from_eq row36653Orientation.signs 8 58 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a0856085a052603240515480652053103210 box36653_2_gram180_run8_eq (run_from_eq row36653Orientation.signs 8 50 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a085 box36653_2_gram180_run16_eq (run_from_eq row36653Orientation.signs 8 42 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a365405154806520 box36653_2_gram180_run24_eq (run_from_eq row36653Orientation.signs 8 34 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a054803250 box36653_2_gram180_run32_eq (run_from_eq row36653Orientation.signs 8 26 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a3653165 box36653_2_gram180_run40_eq (run_from_eq row36653Orientation.signs 8 18 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a480548081404230 box36653_2_gram180_run48_eq (run_from_eq row36653Orientation.signs 8 10 0x42104286408621a46084806460324051a480648021306420542032104286a16531656184 box36653_2_gram180_run56_eq (run_from_eq row36653Orientation.signs 8 2 0x42104286408621a46084806460324051a4806480 box36653_2_gram180_run64_eq (box36653_2_gram180_run72_eq)))))))))

def box36653_2_gram180 : Tree 11 := .close 74 0x42104286408621a46084806460324051a480648021306420542032104286a1653165618465326032405164a0a48054808140423061205310321053a843a6a685a365316561846084a1546532405164a0548032508140612053a8a685a36540515480652053a8a685608540515480a3806520a0856085a052603240515480652053103210a2856085a08365824081318082508150
private theorem box36653_2_gram180_checked : box36653_2_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram179_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram180_run (by decide +kernel)

private theorem box36653_2_gram181_run : box36653_2_gram179_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram179_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram179_right

private def box36653_2_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram179_right 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram181_left : Option (Grid 11) := box36653_2_gram181_leftRows.map Grid.ofRows
private theorem box36653_2_gram181_left_eq : splitChild? row36653Orientation.signs box36653_2_gram179_right 0 0 0 5 (118038431887946) false = box36653_2_gram181_left := by decide +kernel

private def box36653_2_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram179_right 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram181_right : Option (Grid 11) := box36653_2_gram181_rightRows.map Grid.ofRows
private theorem box36653_2_gram181_right_eq : splitChild? row36653Orientation.signs box36653_2_gram179_right 0 0 0 5 (118038431887946) true = box36653_2_gram181_right := by decide +kernel

private def box36653_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram181_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150))).map Grid.toRows)
private def box36653_2_gram182_run0 : Option (Grid 11) := box36653_2_gram182_run0Rows.map Grid.ofRows
private theorem box36653_2_gram182_run0_eq : (box36653_2_gram181_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150)) = box36653_2_gram182_run0 := by decide +kernel

private theorem box36653_2_gram182_run : box36653_2_gram181_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150) = box36653_2_gram182_run0 :=
  box36653_2_gram182_run0_eq

private def box36653_2_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram182_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram182_left : Option (Grid 11) := box36653_2_gram182_leftRows.map Grid.ofRows
private theorem box36653_2_gram182_left_eq : splitChild? row36653Orientation.signs box36653_2_gram182_run0 0 0 0 8 (66392500394353) false = box36653_2_gram182_left := by decide +kernel

private def box36653_2_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram182_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram182_right : Option (Grid 11) := box36653_2_gram182_rightRows.map Grid.ofRows
private theorem box36653_2_gram182_right_eq : splitChild? row36653Orientation.signs box36653_2_gram182_run0 0 0 0 8 (66392500394353) true = box36653_2_gram182_right := by decide +kernel

private def box36653_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram182_left.bind (run row36653Orientation.signs 8 0xa380a34080a5a083a3804380a085a08340515480))).map Grid.toRows)
private def box36653_2_gram183_run0 : Option (Grid 11) := box36653_2_gram183_run0Rows.map Grid.ofRows
private theorem box36653_2_gram183_run0_eq : (box36653_2_gram182_left.bind (run row36653Orientation.signs 8 0xa380a34080a5a083a3804380a085a08340515480)) = box36653_2_gram183_run0 := by decide +kernel

private def box36653_2_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram183_run0.bind (run row36653Orientation.signs 2 0xa380a340))).map Grid.toRows)
private def box36653_2_gram183_run8 : Option (Grid 11) := box36653_2_gram183_run8Rows.map Grid.ofRows
private theorem box36653_2_gram183_run8_eq : (box36653_2_gram183_run0.bind (run row36653Orientation.signs 2 0xa380a340)) = box36653_2_gram183_run8 := by decide +kernel

private theorem box36653_2_gram183_run : box36653_2_gram182_left.bind (run row36653Orientation.signs 10 0xa380a34080a5a083a3804380a085a08340515480) = box36653_2_gram183_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa380a34080a5a083a3804380a085a08340515480 box36653_2_gram183_run0_eq (box36653_2_gram183_run8_eq)

def box36653_2_gram183 : Tree 11 := .close 10 0xa380a34080a5a083a3804380a085a08340515480
private theorem box36653_2_gram183_checked : box36653_2_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram182_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram183_run (by decide +kernel)

private def box36653_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram182_right.bind (run row36653Orientation.signs 8 0xa853a3805380a340853053a8a085a384a0524380a285a0834051548053808250))).map Grid.toRows)
private def box36653_2_gram184_run0 : Option (Grid 11) := box36653_2_gram184_run0Rows.map Grid.ofRows
private theorem box36653_2_gram184_run0_eq : (box36653_2_gram182_right.bind (run row36653Orientation.signs 8 0xa853a3805380a340853053a8a085a384a0524380a285a0834051548053808250)) = box36653_2_gram184_run0 := by decide +kernel

private def box36653_2_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram184_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a340853053a8a085a384))).map Grid.toRows)
private def box36653_2_gram184_run8 : Option (Grid 11) := box36653_2_gram184_run8Rows.map Grid.ofRows
private theorem box36653_2_gram184_run8_eq : (box36653_2_gram184_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a340853053a8a085a384)) = box36653_2_gram184_run8 := by decide +kernel

private theorem box36653_2_gram184_run : box36653_2_gram182_right.bind (run row36653Orientation.signs 16 0xa853a3805380a340853053a8a085a384a0524380a285a0834051548053808250) = box36653_2_gram184_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa853a3805380a340853053a8a085a384a0524380a285a0834051548053808250 box36653_2_gram184_run0_eq (box36653_2_gram184_run8_eq)

def box36653_2_gram184 : Tree 11 := .close 16 0xa853a3805380a340853053a8a085a384a0524380a285a0834051548053808250
private theorem box36653_2_gram184_checked : box36653_2_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram182_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram184_run (by decide +kernel)

def box36653_2_gram182 : Tree 11 := .split 6 0x5310a052a285318082508150 0 8 (66392500394353) box36653_2_gram183 box36653_2_gram184
private theorem box36653_2_gram182_checked : box36653_2_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram181_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram182_run box36653_2_gram182_left_eq box36653_2_gram182_right_eq box36653_2_gram183_checked box36653_2_gram184_checked

private def box36653_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram181_right.bind (run row36653Orientation.signs 8 0xa0525310a28540513180825081502150))).map Grid.toRows)
private def box36653_2_gram185_run0 : Option (Grid 11) := box36653_2_gram185_run0Rows.map Grid.ofRows
private theorem box36653_2_gram185_run0_eq : (box36653_2_gram181_right.bind (run row36653Orientation.signs 8 0xa0525310a28540513180825081502150)) = box36653_2_gram185_run0 := by decide +kernel

private theorem box36653_2_gram185_run : box36653_2_gram181_right.bind (run row36653Orientation.signs 8 0xa0525310a28540513180825081502150) = box36653_2_gram185_run0 :=
  box36653_2_gram185_run0_eq

private def box36653_2_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram185_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram185_left : Option (Grid 11) := box36653_2_gram185_leftRows.map Grid.ofRows
private theorem box36653_2_gram185_left_eq : splitChild? row36653Orientation.signs box36653_2_gram185_run0 0 0 0 8 (66392500394353) false = box36653_2_gram185_left := by decide +kernel

private def box36653_2_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram185_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram185_right : Option (Grid 11) := box36653_2_gram185_rightRows.map Grid.ofRows
private theorem box36653_2_gram185_right_eq : splitChild? row36653Orientation.signs box36653_2_gram185_run0 0 0 0 8 (66392500394353) true = box36653_2_gram185_right := by decide +kernel

private def box36653_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram185_left.bind (run row36653Orientation.signs 8 0x215454634263645365324380325053a8a38454a142514051a48054804380a1803210a085a0834051548053803180))).map Grid.toRows)
private def box36653_2_gram186_run0 : Option (Grid 11) := box36653_2_gram186_run0Rows.map Grid.ofRows
private theorem box36653_2_gram186_run0_eq : (box36653_2_gram185_left.bind (run row36653Orientation.signs 8 0x215454634263645365324380325053a8a38454a142514051a48054804380a1803210a085a0834051548053803180)) = box36653_2_gram186_run0 := by decide +kernel

private def box36653_2_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram186_run0.bind (run row36653Orientation.signs 8 0x215454634263645365324380325053a8a38454a142514051a48054804380))).map Grid.toRows)
private def box36653_2_gram186_run8 : Option (Grid 11) := box36653_2_gram186_run8Rows.map Grid.ofRows
private theorem box36653_2_gram186_run8_eq : (box36653_2_gram186_run0.bind (run row36653Orientation.signs 8 0x215454634263645365324380325053a8a38454a142514051a48054804380)) = box36653_2_gram186_run8 := by decide +kernel

private def box36653_2_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram186_run8.bind (run row36653Orientation.signs 7 0x2154546342636453653243803250))).map Grid.toRows)
private def box36653_2_gram186_run16 : Option (Grid 11) := box36653_2_gram186_run16Rows.map Grid.ofRows
private theorem box36653_2_gram186_run16_eq : (box36653_2_gram186_run8.bind (run row36653Orientation.signs 7 0x2154546342636453653243803250)) = box36653_2_gram186_run16 := by decide +kernel

private theorem box36653_2_gram186_run : box36653_2_gram185_left.bind (run row36653Orientation.signs 23 0x215454634263645365324380325053a8a38454a142514051a48054804380a1803210a085a0834051548053803180) = box36653_2_gram186_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x215454634263645365324380325053a8a38454a142514051a48054804380a1803210a085a0834051548053803180 box36653_2_gram186_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x215454634263645365324380325053a8a38454a142514051a48054804380 box36653_2_gram186_run8_eq (box36653_2_gram186_run16_eq))

def box36653_2_gram186 : Tree 11 := .close 23 0x215454634263645365324380325053a8a38454a142514051a48054804380a1803210a085a0834051548053803180
private theorem box36653_2_gram186_checked : box36653_2_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram185_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram186_run (by decide +kernel)

private def box36653_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram185_right.bind (run row36653Orientation.signs 8 0xa085a0835083a052a340853053a8a286a384a643405154804380a083405154805380))).map Grid.toRows)
private def box36653_2_gram187_run0 : Option (Grid 11) := box36653_2_gram187_run0Rows.map Grid.ofRows
private theorem box36653_2_gram187_run0_eq : (box36653_2_gram185_right.bind (run row36653Orientation.signs 8 0xa085a0835083a052a340853053a8a286a384a643405154804380a083405154805380)) = box36653_2_gram187_run0 := by decide +kernel

private def box36653_2_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram187_run0.bind (run row36653Orientation.signs 8 0xa085a0835083a052a340853053a8a286a384))).map Grid.toRows)
private def box36653_2_gram187_run8 : Option (Grid 11) := box36653_2_gram187_run8Rows.map Grid.ofRows
private theorem box36653_2_gram187_run8_eq : (box36653_2_gram187_run0.bind (run row36653Orientation.signs 8 0xa085a0835083a052a340853053a8a286a384)) = box36653_2_gram187_run8 := by decide +kernel

private def box36653_2_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram187_run8.bind (run row36653Orientation.signs 1 0xa085))).map Grid.toRows)
private def box36653_2_gram187_run16 : Option (Grid 11) := box36653_2_gram187_run16Rows.map Grid.ofRows
private theorem box36653_2_gram187_run16_eq : (box36653_2_gram187_run8.bind (run row36653Orientation.signs 1 0xa085)) = box36653_2_gram187_run16 := by decide +kernel

private theorem box36653_2_gram187_run : box36653_2_gram185_right.bind (run row36653Orientation.signs 17 0xa085a0835083a052a340853053a8a286a384a643405154804380a083405154805380) = box36653_2_gram187_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa085a0835083a052a340853053a8a286a384a643405154804380a083405154805380 box36653_2_gram187_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa085a0835083a052a340853053a8a286a384 box36653_2_gram187_run8_eq (box36653_2_gram187_run16_eq))

def box36653_2_gram187 : Tree 11 := .close 17 0xa085a0835083a052a340853053a8a286a384a643405154804380a083405154805380
private theorem box36653_2_gram187_checked : box36653_2_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram185_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram187_run (by decide +kernel)

def box36653_2_gram185 : Tree 11 := .split 8 0xa0525310a28540513180825081502150 0 8 (66392500394353) box36653_2_gram186 box36653_2_gram187
private theorem box36653_2_gram185_checked : box36653_2_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram181_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram185_run box36653_2_gram185_left_eq box36653_2_gram185_right_eq box36653_2_gram186_checked box36653_2_gram187_checked

def box36653_2_gram181 : Tree 11 := .split 0 0x0 0 5 (118038431887946) box36653_2_gram182 box36653_2_gram185
private theorem box36653_2_gram181_checked : box36653_2_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram179_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram181_run box36653_2_gram181_left_eq box36653_2_gram181_right_eq box36653_2_gram182_checked box36653_2_gram185_checked

def box36653_2_gram179 : Tree 11 := .split 0 0x0 0 8 (40569534647557) box36653_2_gram180 box36653_2_gram181
private theorem box36653_2_gram179_checked : box36653_2_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram179_run box36653_2_gram179_left_eq box36653_2_gram179_right_eq box36653_2_gram180_checked box36653_2_gram181_checked

private def box36653_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram178_right.bind (run row36653Orientation.signs 8 0x3210a1546032314042514051548040515480405154a8))).map Grid.toRows)
private def box36653_2_gram188_run0 : Option (Grid 11) := box36653_2_gram188_run0Rows.map Grid.ofRows
private theorem box36653_2_gram188_run0_eq : (box36653_2_gram178_right.bind (run row36653Orientation.signs 8 0x3210a1546032314042514051548040515480405154a8)) = box36653_2_gram188_run0 := by decide +kernel

private def box36653_2_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram188_run0.bind (run row36653Orientation.signs 3 0x3210a1546032))).map Grid.toRows)
private def box36653_2_gram188_run8 : Option (Grid 11) := box36653_2_gram188_run8Rows.map Grid.ofRows
private theorem box36653_2_gram188_run8_eq : (box36653_2_gram188_run0.bind (run row36653Orientation.signs 3 0x3210a1546032)) = box36653_2_gram188_run8 := by decide +kernel

private theorem box36653_2_gram188_run : box36653_2_gram178_right.bind (run row36653Orientation.signs 11 0x3210a1546032314042514051548040515480405154a8) = box36653_2_gram188_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x3210a1546032314042514051548040515480405154a8 box36653_2_gram188_run0_eq (box36653_2_gram188_run8_eq)

private def box36653_2_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram188_run8 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram188_left : Option (Grid 11) := box36653_2_gram188_leftRows.map Grid.ofRows
private theorem box36653_2_gram188_left_eq : splitChild? row36653Orientation.signs box36653_2_gram188_run8 0 0 0 8 (40569534647557) false = box36653_2_gram188_left := by decide +kernel

private def box36653_2_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram188_run8 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram188_right : Option (Grid 11) := box36653_2_gram188_rightRows.map Grid.ofRows
private theorem box36653_2_gram188_right_eq : splitChild? row36653Orientation.signs box36653_2_gram188_run8 0 0 0 8 (40569534647557) true = box36653_2_gram188_right := by decide +kernel

private def box36653_2_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram188_left.bind (run row36653Orientation.signs 8 0x84606420428682656084603264504230652032106085658254a1405154804380318082508150))).map Grid.toRows)
private def box36653_2_gram189_run0 : Option (Grid 11) := box36653_2_gram189_run0Rows.map Grid.ofRows
private theorem box36653_2_gram189_run0_eq : (box36653_2_gram188_left.bind (run row36653Orientation.signs 8 0x84606420428682656084603264504230652032106085658254a1405154804380318082508150)) = box36653_2_gram189_run0 := by decide +kernel

private def box36653_2_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram189_run0.bind (run row36653Orientation.signs 8 0x84606420428682656084603264504230652032106085))).map Grid.toRows)
private def box36653_2_gram189_run8 : Option (Grid 11) := box36653_2_gram189_run8Rows.map Grid.ofRows
private theorem box36653_2_gram189_run8_eq : (box36653_2_gram189_run0.bind (run row36653Orientation.signs 8 0x84606420428682656084603264504230652032106085)) = box36653_2_gram189_run8 := by decide +kernel

private def box36653_2_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram189_run8.bind (run row36653Orientation.signs 3 0x846064204286))).map Grid.toRows)
private def box36653_2_gram189_run16 : Option (Grid 11) := box36653_2_gram189_run16Rows.map Grid.ofRows
private theorem box36653_2_gram189_run16_eq : (box36653_2_gram189_run8.bind (run row36653Orientation.signs 3 0x846064204286)) = box36653_2_gram189_run16 := by decide +kernel

private theorem box36653_2_gram189_run : box36653_2_gram188_left.bind (run row36653Orientation.signs 19 0x84606420428682656084603264504230652032106085658254a1405154804380318082508150) = box36653_2_gram189_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x84606420428682656084603264504230652032106085658254a1405154804380318082508150 box36653_2_gram189_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x84606420428682656084603264504230652032106085 box36653_2_gram189_run8_eq (box36653_2_gram189_run16_eq))

def box36653_2_gram189 : Tree 11 := .close 19 0x84606420428682656084603264504230652032106085658254a1405154804380318082508150
private theorem box36653_2_gram189_checked : box36653_2_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram188_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram189_run (by decide +kernel)

private def box36653_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram188_right.bind (run row36653Orientation.signs 8 0x421021a521a4a154426340524051a24032405420a0834263a052643254a14380425032404286a285a384a154648354a140515480438082504250))).map Grid.toRows)
private def box36653_2_gram190_run0 : Option (Grid 11) := box36653_2_gram190_run0Rows.map Grid.ofRows
private theorem box36653_2_gram190_run0_eq : (box36653_2_gram188_right.bind (run row36653Orientation.signs 8 0x421021a521a4a154426340524051a24032405420a0834263a052643254a14380425032404286a285a384a154648354a140515480438082504250)) = box36653_2_gram190_run0 := by decide +kernel

private def box36653_2_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram190_run0.bind (run row36653Orientation.signs 8 0x421021a521a4a154426340524051a24032405420a0834263a052643254a14380425032404286a285a384))).map Grid.toRows)
private def box36653_2_gram190_run8 : Option (Grid 11) := box36653_2_gram190_run8Rows.map Grid.ofRows
private theorem box36653_2_gram190_run8_eq : (box36653_2_gram190_run0.bind (run row36653Orientation.signs 8 0x421021a521a4a154426340524051a24032405420a0834263a052643254a14380425032404286a285a384)) = box36653_2_gram190_run8 := by decide +kernel

private def box36653_2_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram190_run8.bind (run row36653Orientation.signs 8 0x421021a521a4a154426340524051a24032405420a0834263a052))).map Grid.toRows)
private def box36653_2_gram190_run16 : Option (Grid 11) := box36653_2_gram190_run16Rows.map Grid.ofRows
private theorem box36653_2_gram190_run16_eq : (box36653_2_gram190_run8.bind (run row36653Orientation.signs 8 0x421021a521a4a154426340524051a24032405420a0834263a052)) = box36653_2_gram190_run16 := by decide +kernel

private def box36653_2_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram190_run16.bind (run row36653Orientation.signs 5 0x421021a521a4a1544263))).map Grid.toRows)
private def box36653_2_gram190_run24 : Option (Grid 11) := box36653_2_gram190_run24Rows.map Grid.ofRows
private theorem box36653_2_gram190_run24_eq : (box36653_2_gram190_run16.bind (run row36653Orientation.signs 5 0x421021a521a4a1544263)) = box36653_2_gram190_run24 := by decide +kernel

private theorem box36653_2_gram190_run : box36653_2_gram188_right.bind (run row36653Orientation.signs 29 0x421021a521a4a154426340524051a24032405420a0834263a052643254a14380425032404286a285a384a154648354a140515480438082504250) = box36653_2_gram190_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x421021a521a4a154426340524051a24032405420a0834263a052643254a14380425032404286a285a384a154648354a140515480438082504250 box36653_2_gram190_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x421021a521a4a154426340524051a24032405420a0834263a052643254a14380425032404286a285a384 box36653_2_gram190_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x421021a521a4a154426340524051a24032405420a0834263a052 box36653_2_gram190_run16_eq (box36653_2_gram190_run24_eq)))

def box36653_2_gram190 : Tree 11 := .close 29 0x421021a521a4a154426340524051a24032405420a0834263a052643254a14380425032404286a285a384a154648354a140515480438082504250
private theorem box36653_2_gram190_checked : box36653_2_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram188_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram190_run (by decide +kernel)

def box36653_2_gram188 : Tree 11 := .split 11 0x3210a1546032314042514051548040515480405154a8 0 8 (40569534647557) box36653_2_gram189 box36653_2_gram190
private theorem box36653_2_gram188_checked : box36653_2_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram178_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram188_run box36653_2_gram188_left_eq box36653_2_gram188_right_eq box36653_2_gram189_checked box36653_2_gram190_checked

def box36653_2_gram178 : Tree 11 := .split 1 0x2150 5 8 (-40569534647558) box36653_2_gram179 box36653_2_gram188
private theorem box36653_2_gram178_checked : box36653_2_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram177_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram178_run box36653_2_gram178_left_eq box36653_2_gram178_right_eq box36653_2_gram179_checked box36653_2_gram188_checked

private def box36653_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram177_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_2_gram191_run0 : Option (Grid 11) := box36653_2_gram191_run0Rows.map Grid.ofRows
private theorem box36653_2_gram191_run0_eq : (box36653_2_gram177_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_2_gram191_run0 := by decide +kernel

private theorem box36653_2_gram191_run : box36653_2_gram177_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_2_gram191_run0 :=
  box36653_2_gram191_run0_eq

private def box36653_2_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram191_run0 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram191_left : Option (Grid 11) := box36653_2_gram191_leftRows.map Grid.ofRows
private theorem box36653_2_gram191_left_eq : splitChild? row36653Orientation.signs box36653_2_gram191_run0 0 0 5 8 (-40569534647558) false = box36653_2_gram191_left := by decide +kernel

private def box36653_2_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram191_run0 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram191_right : Option (Grid 11) := box36653_2_gram191_rightRows.map Grid.ofRows
private theorem box36653_2_gram191_right_eq : splitChild? row36653Orientation.signs box36653_2_gram191_run0 0 0 5 8 (-40569534647558) true = box36653_2_gram191_right := by decide +kernel

private theorem box36653_2_gram192_run : box36653_2_gram191_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram191_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram191_left

private def box36653_2_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram191_left 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram192_left : Option (Grid 11) := box36653_2_gram192_leftRows.map Grid.ofRows
private theorem box36653_2_gram192_left_eq : splitChild? row36653Orientation.signs box36653_2_gram191_left 0 0 0 8 (40569534647557) false = box36653_2_gram192_left := by decide +kernel

private def box36653_2_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram191_left 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram192_right : Option (Grid 11) := box36653_2_gram192_rightRows.map Grid.ofRows
private theorem box36653_2_gram192_right_eq : splitChild? row36653Orientation.signs box36653_2_gram191_left 0 0 0 8 (40569534647557) true = box36653_2_gram192_right := by decide +kernel

private def box36653_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram192_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_2_gram193_run0 : Option (Grid 11) := box36653_2_gram193_run0Rows.map Grid.ofRows
private theorem box36653_2_gram193_run0_eq : (box36653_2_gram192_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_2_gram193_run0 := by decide +kernel

private theorem box36653_2_gram193_run : box36653_2_gram192_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_2_gram193_run0 :=
  box36653_2_gram193_run0_eq

private def box36653_2_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram193_run0 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram193_left : Option (Grid 11) := box36653_2_gram193_leftRows.map Grid.ofRows
private theorem box36653_2_gram193_left_eq : splitChild? row36653Orientation.signs box36653_2_gram193_run0 0 0 0 5 (169684363381540) false = box36653_2_gram193_left := by decide +kernel

private def box36653_2_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram193_run0 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram193_right : Option (Grid 11) := box36653_2_gram193_rightRows.map Grid.ofRows
private theorem box36653_2_gram193_right_eq : splitChild? row36653Orientation.signs box36653_2_gram193_run0 0 0 0 5 (169684363381540) true = box36653_2_gram193_right := by decide +kernel

private def box36653_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram193_left.bind (run row36653Orientation.signs 8 0x40866084405164a0a6805480a6856052405154806520a08560856582a0526052405154808250))).map Grid.toRows)
private def box36653_2_gram194_run0 : Option (Grid 11) := box36653_2_gram194_run0Rows.map Grid.ofRows
private theorem box36653_2_gram194_run0_eq : (box36653_2_gram193_left.bind (run row36653Orientation.signs 8 0x40866084405164a0a6805480a6856052405154806520a08560856582a0526052405154808250)) = box36653_2_gram194_run0 := by decide +kernel

private def box36653_2_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram194_run0.bind (run row36653Orientation.signs 8 0x40866084405164a0a6805480a6856052405154806520))).map Grid.toRows)
private def box36653_2_gram194_run8 : Option (Grid 11) := box36653_2_gram194_run8Rows.map Grid.ofRows
private theorem box36653_2_gram194_run8_eq : (box36653_2_gram194_run0.bind (run row36653Orientation.signs 8 0x40866084405164a0a6805480a6856052405154806520)) = box36653_2_gram194_run8 := by decide +kernel

private def box36653_2_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram194_run8.bind (run row36653Orientation.signs 3 0x408660844051))).map Grid.toRows)
private def box36653_2_gram194_run16 : Option (Grid 11) := box36653_2_gram194_run16Rows.map Grid.ofRows
private theorem box36653_2_gram194_run16_eq : (box36653_2_gram194_run8.bind (run row36653Orientation.signs 3 0x408660844051)) = box36653_2_gram194_run16 := by decide +kernel

private theorem box36653_2_gram194_run : box36653_2_gram193_left.bind (run row36653Orientation.signs 19 0x40866084405164a0a6805480a6856052405154806520a08560856582a0526052405154808250) = box36653_2_gram194_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x40866084405164a0a6805480a6856052405154806520a08560856582a0526052405154808250 box36653_2_gram194_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40866084405164a0a6805480a6856052405154806520 box36653_2_gram194_run8_eq (box36653_2_gram194_run16_eq))

def box36653_2_gram194 : Tree 11 := .close 19 0x40866084405164a0a6805480a6856052405154806520a08560856582a0526052405154808250
private theorem box36653_2_gram194_checked : box36653_2_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram193_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram194_run (by decide +kernel)

private def box36653_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram193_right.bind (run row36653Orientation.signs 8 0xa6856085a36560526520a685608560526520608560526520605265206085605265206085652060526520a05260525310a2856085658240813180825081502150))).map Grid.toRows)
private def box36653_2_gram195_run0 : Option (Grid 11) := box36653_2_gram195_run0Rows.map Grid.ofRows
private theorem box36653_2_gram195_run0_eq : (box36653_2_gram193_right.bind (run row36653Orientation.signs 8 0xa6856085a36560526520a685608560526520608560526520605265206085605265206085652060526520a05260525310a2856085658240813180825081502150)) = box36653_2_gram195_run0 := by decide +kernel

private def box36653_2_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram195_run0.bind (run row36653Orientation.signs 8 0xa6856085a36560526520a685608560526520608560526520605265206085605265206085652060526520a05260525310))).map Grid.toRows)
private def box36653_2_gram195_run8 : Option (Grid 11) := box36653_2_gram195_run8Rows.map Grid.ofRows
private theorem box36653_2_gram195_run8_eq : (box36653_2_gram195_run0.bind (run row36653Orientation.signs 8 0xa6856085a36560526520a685608560526520608560526520605265206085605265206085652060526520a05260525310)) = box36653_2_gram195_run8 := by decide +kernel

private def box36653_2_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram195_run8.bind (run row36653Orientation.signs 8 0xa6856085a36560526520a6856085605265206085605265206052652060856052))).map Grid.toRows)
private def box36653_2_gram195_run16 : Option (Grid 11) := box36653_2_gram195_run16Rows.map Grid.ofRows
private theorem box36653_2_gram195_run16_eq : (box36653_2_gram195_run8.bind (run row36653Orientation.signs 8 0xa6856085a36560526520a6856085605265206085605265206052652060856052)) = box36653_2_gram195_run16 := by decide +kernel

private def box36653_2_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram195_run16.bind (run row36653Orientation.signs 8 0xa6856085a36560526520a68560856052))).map Grid.toRows)
private def box36653_2_gram195_run24 : Option (Grid 11) := box36653_2_gram195_run24Rows.map Grid.ofRows
private theorem box36653_2_gram195_run24_eq : (box36653_2_gram195_run16.bind (run row36653Orientation.signs 8 0xa6856085a36560526520a68560856052)) = box36653_2_gram195_run24 := by decide +kernel

private theorem box36653_2_gram195_run : box36653_2_gram193_right.bind (run row36653Orientation.signs 32 0xa6856085a36560526520a685608560526520608560526520605265206085605265206085652060526520a05260525310a2856085658240813180825081502150) = box36653_2_gram195_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0xa6856085a36560526520a685608560526520608560526520605265206085605265206085652060526520a05260525310a2856085658240813180825081502150 box36653_2_gram195_run0_eq (run_from_eq row36653Orientation.signs 8 16 0xa6856085a36560526520a685608560526520608560526520605265206085605265206085652060526520a05260525310 box36653_2_gram195_run8_eq (run_from_eq row36653Orientation.signs 8 8 0xa6856085a36560526520a6856085605265206085605265206052652060856052 box36653_2_gram195_run16_eq (box36653_2_gram195_run24_eq)))

private def box36653_2_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram195_run24 0 0 0 8 (14746568900760) false).map Grid.toRows)
private def box36653_2_gram195_left : Option (Grid 11) := box36653_2_gram195_leftRows.map Grid.ofRows
private theorem box36653_2_gram195_left_eq : splitChild? row36653Orientation.signs box36653_2_gram195_run24 0 0 0 8 (14746568900760) false = box36653_2_gram195_left := by decide +kernel

private def box36653_2_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram195_run24 0 0 0 8 (14746568900760) true).map Grid.toRows)
private def box36653_2_gram195_right : Option (Grid 11) := box36653_2_gram195_rightRows.map Grid.ofRows
private theorem box36653_2_gram195_right_eq : splitChild? row36653Orientation.signs box36653_2_gram195_run24 0 0 0 8 (14746568900760) true = box36653_2_gram195_right := by decide +kernel

private def box36653_2_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram195_left.bind (run row36653Orientation.signs 8 0x61a56184a164613264a0a680658032606130a085618460836052408164a0a680658081508130))).map Grid.toRows)
private def box36653_2_gram196_run0 : Option (Grid 11) := box36653_2_gram196_run0Rows.map Grid.ofRows
private theorem box36653_2_gram196_run0_eq : (box36653_2_gram195_left.bind (run row36653Orientation.signs 8 0x61a56184a164613264a0a680658032606130a085618460836052408164a0a680658081508130)) = box36653_2_gram196_run0 := by decide +kernel

private def box36653_2_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram196_run0.bind (run row36653Orientation.signs 8 0x61a56184a164613264a0a680658032606130a0856184))).map Grid.toRows)
private def box36653_2_gram196_run8 : Option (Grid 11) := box36653_2_gram196_run8Rows.map Grid.ofRows
private theorem box36653_2_gram196_run8_eq : (box36653_2_gram196_run0.bind (run row36653Orientation.signs 8 0x61a56184a164613264a0a680658032606130a0856184)) = box36653_2_gram196_run8 := by decide +kernel

private def box36653_2_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram196_run8.bind (run row36653Orientation.signs 3 0x61a56184a164))).map Grid.toRows)
private def box36653_2_gram196_run16 : Option (Grid 11) := box36653_2_gram196_run16Rows.map Grid.ofRows
private theorem box36653_2_gram196_run16_eq : (box36653_2_gram196_run8.bind (run row36653Orientation.signs 3 0x61a56184a164)) = box36653_2_gram196_run16 := by decide +kernel

private theorem box36653_2_gram196_run : box36653_2_gram195_left.bind (run row36653Orientation.signs 19 0x61a56184a164613264a0a680658032606130a085618460836052408164a0a680658081508130) = box36653_2_gram196_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x61a56184a164613264a0a680658032606130a085618460836052408164a0a680658081508130 box36653_2_gram196_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x61a56184a164613264a0a680658032606130a0856184 box36653_2_gram196_run8_eq (box36653_2_gram196_run16_eq))

def box36653_2_gram196 : Tree 11 := .close 19 0x61a56184a164613264a0a680658032606130a085618460836052408164a0a680658081508130
private theorem box36653_2_gram196_checked : box36653_2_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram195_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram196_run (by decide +kernel)

private def box36653_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram195_right.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a054806520a685a285a1856085a365a08360524051548053803180825081506520))).map Grid.toRows)
private def box36653_2_gram197_run0 : Option (Grid 11) := box36653_2_gram197_run0Rows.map Grid.ofRows
private theorem box36653_2_gram197_run0_eq : (box36653_2_gram195_right.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a054806520a685a285a1856085a365a08360524051548053803180825081506520)) = box36653_2_gram197_run0 := by decide +kernel

private def box36653_2_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram197_run0.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a054806520a685a285a1856085a365a083))).map Grid.toRows)
private def box36653_2_gram197_run8 : Option (Grid 11) := box36653_2_gram197_run8Rows.map Grid.ofRows
private theorem box36653_2_gram197_run8_eq : (box36653_2_gram197_run0.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a054806520a685a285a1856085a365a083)) = box36653_2_gram197_run8 := by decide +kernel

private def box36653_2_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram197_run8.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a0))).map Grid.toRows)
private def box36653_2_gram197_run16 : Option (Grid 11) := box36653_2_gram197_run16Rows.map Grid.ofRows
private theorem box36653_2_gram197_run16_eq : (box36653_2_gram197_run8.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a0)) = box36653_2_gram197_run16 := by decide +kernel

private def box36653_2_gram197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram197_run16.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520618460846052405164a05480814065206120))).map Grid.toRows)
private def box36653_2_gram197_run24 : Option (Grid 11) := box36653_2_gram197_run24Rows.map Grid.ofRows
private theorem box36653_2_gram197_run24_eq : (box36653_2_gram197_run16.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520618460846052405164a05480814065206120)) = box36653_2_gram197_run24 := by decide +kernel

private def box36653_2_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram197_run24.bind (run row36653Orientation.signs 8 0x6052653232615061605163213260615065206184))).map Grid.toRows)
private def box36653_2_gram197_run32 : Option (Grid 11) := box36653_2_gram197_run32Rows.map Grid.ofRows
private theorem box36653_2_gram197_run32_eq : (box36653_2_gram197_run24.bind (run row36653Orientation.signs 8 0x6052653232615061605163213260615065206184)) = box36653_2_gram197_run32 := by decide +kernel

private def box36653_2_gram197_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram197_run32.bind (run row36653Orientation.signs 2 0x60526532))).map Grid.toRows)
private def box36653_2_gram197_run40 : Option (Grid 11) := box36653_2_gram197_run40Rows.map Grid.ofRows
private theorem box36653_2_gram197_run40_eq : (box36653_2_gram197_run32.bind (run row36653Orientation.signs 2 0x60526532)) = box36653_2_gram197_run40 := by decide +kernel

private theorem box36653_2_gram197_run : box36653_2_gram195_right.bind (run row36653Orientation.signs 42 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a054806520a685a285a1856085a365a08360524051548053803180825081506520) = box36653_2_gram197_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a054806520a685a285a1856085a365a08360524051548053803180825081506520 box36653_2_gram197_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a054806520a685a285a1856085a365a083 box36653_2_gram197_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a0 box36653_2_gram197_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x605265323261506160516321326061506520618460846052405164a05480814065206120 box36653_2_gram197_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x6052653232615061605163213260615065206184 box36653_2_gram197_run32_eq (box36653_2_gram197_run40_eq)))))

def box36653_2_gram197 : Tree 11 := .close 42 0x605265323261506160516321326061506520618460846052405164a05480814065206120a6856084a083a052605254a1405164a054806520a685a285a1856085a365a08360524051548053803180825081506520
private theorem box36653_2_gram197_checked : box36653_2_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram195_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram197_run (by decide +kernel)

def box36653_2_gram195 : Tree 11 := .split 32 0xa6856085a36560526520a685608560526520608560526520605265206085605265206085652060526520a05260525310a2856085658240813180825081502150 0 8 (14746568900760) box36653_2_gram196 box36653_2_gram197
private theorem box36653_2_gram195_checked : box36653_2_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram193_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram195_run box36653_2_gram195_left_eq box36653_2_gram195_right_eq box36653_2_gram196_checked box36653_2_gram197_checked

def box36653_2_gram193 : Tree 11 := .split 2 0xa2858250 0 5 (169684363381540) box36653_2_gram194 box36653_2_gram195
private theorem box36653_2_gram193_checked : box36653_2_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram192_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram193_run box36653_2_gram193_left_eq box36653_2_gram193_right_eq box36653_2_gram194_checked box36653_2_gram195_checked

private theorem box36653_2_gram198_run : box36653_2_gram192_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram192_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram192_right

private def box36653_2_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram192_right 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram198_left : Option (Grid 11) := box36653_2_gram198_leftRows.map Grid.ofRows
private theorem box36653_2_gram198_left_eq : splitChild? row36653Orientation.signs box36653_2_gram192_right 0 0 0 5 (169684363381540) false = box36653_2_gram198_left := by decide +kernel

private def box36653_2_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram192_right 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram198_right : Option (Grid 11) := box36653_2_gram198_rightRows.map Grid.ofRows
private theorem box36653_2_gram198_right_eq : splitChild? row36653Orientation.signs box36653_2_gram192_right 0 0 0 5 (169684363381540) true = box36653_2_gram198_right := by decide +kernel

private def box36653_2_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram198_left.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_2_gram199_run0 : Option (Grid 11) := box36653_2_gram199_run0Rows.map Grid.ofRows
private theorem box36653_2_gram199_run0_eq : (box36653_2_gram198_left.bind (run row36653Orientation.signs 1 0x4051)) = box36653_2_gram199_run0 := by decide +kernel

private theorem box36653_2_gram199_run : box36653_2_gram198_left.bind (run row36653Orientation.signs 1 0x4051) = box36653_2_gram199_run0 :=
  box36653_2_gram199_run0_eq

private def box36653_2_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram199_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram199_left : Option (Grid 11) := box36653_2_gram199_leftRows.map Grid.ofRows
private theorem box36653_2_gram199_left_eq : splitChild? row36653Orientation.signs box36653_2_gram199_run0 0 0 0 8 (66392500394353) false = box36653_2_gram199_left := by decide +kernel

private def box36653_2_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram199_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram199_right : Option (Grid 11) := box36653_2_gram199_rightRows.map Grid.ofRows
private theorem box36653_2_gram199_right_eq : splitChild? row36653Orientation.signs box36653_2_gram199_run0 0 0 0 8 (66392500394353) true = box36653_2_gram199_right := by decide +kernel

private def box36653_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram199_left.bind (run row36653Orientation.signs 8 0x605260516520612065a8618460846453a6434380652053a8a3846043605240515480538043805310658240515480318082508150))).map Grid.toRows)
private def box36653_2_gram200_run0 : Option (Grid 11) := box36653_2_gram200_run0Rows.map Grid.ofRows
private theorem box36653_2_gram200_run0_eq : (box36653_2_gram199_left.bind (run row36653Orientation.signs 8 0x605260516520612065a8618460846453a6434380652053a8a3846043605240515480538043805310658240515480318082508150)) = box36653_2_gram200_run0 := by decide +kernel

private def box36653_2_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram200_run0.bind (run row36653Orientation.signs 8 0x605260516520612065a8618460846453a6434380652053a8a38460436052405154805380))).map Grid.toRows)
private def box36653_2_gram200_run8 : Option (Grid 11) := box36653_2_gram200_run8Rows.map Grid.ofRows
private theorem box36653_2_gram200_run8_eq : (box36653_2_gram200_run0.bind (run row36653Orientation.signs 8 0x605260516520612065a8618460846453a6434380652053a8a38460436052405154805380)) = box36653_2_gram200_run8 := by decide +kernel

private def box36653_2_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram200_run8.bind (run row36653Orientation.signs 8 0x605260516520612065a8618460846453a6434380))).map Grid.toRows)
private def box36653_2_gram200_run16 : Option (Grid 11) := box36653_2_gram200_run16Rows.map Grid.ofRows
private theorem box36653_2_gram200_run16_eq : (box36653_2_gram200_run8.bind (run row36653Orientation.signs 8 0x605260516520612065a8618460846453a6434380)) = box36653_2_gram200_run16 := by decide +kernel

private def box36653_2_gram200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram200_run16.bind (run row36653Orientation.signs 2 0x60526051))).map Grid.toRows)
private def box36653_2_gram200_run24 : Option (Grid 11) := box36653_2_gram200_run24Rows.map Grid.ofRows
private theorem box36653_2_gram200_run24_eq : (box36653_2_gram200_run16.bind (run row36653Orientation.signs 2 0x60526051)) = box36653_2_gram200_run24 := by decide +kernel

private theorem box36653_2_gram200_run : box36653_2_gram199_left.bind (run row36653Orientation.signs 26 0x605260516520612065a8618460846453a6434380652053a8a3846043605240515480538043805310658240515480318082508150) = box36653_2_gram200_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x605260516520612065a8618460846453a6434380652053a8a3846043605240515480538043805310658240515480318082508150 box36653_2_gram200_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x605260516520612065a8618460846453a6434380652053a8a38460436052405154805380 box36653_2_gram200_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x605260516520612065a8618460846453a6434380 box36653_2_gram200_run16_eq (box36653_2_gram200_run24_eq)))

def box36653_2_gram200 : Tree 11 := .close 26 0x605260516520612065a8618460846453a6434380652053a8a3846043605240515480538043805310658240515480318082508150
private theorem box36653_2_gram200_checked : box36653_2_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram199_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram200_run (by decide +kernel)

private def box36653_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram199_right.bind (run row36653Orientation.signs 8 0xa083a3844380405154a15310a18531808150))).map Grid.toRows)
private def box36653_2_gram201_run0 : Option (Grid 11) := box36653_2_gram201_run0Rows.map Grid.ofRows
private theorem box36653_2_gram201_run0_eq : (box36653_2_gram199_right.bind (run row36653Orientation.signs 8 0xa083a3844380405154a15310a18531808150)) = box36653_2_gram201_run0 := by decide +kernel

private def box36653_2_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram201_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_2_gram201_run8 : Option (Grid 11) := box36653_2_gram201_run8Rows.map Grid.ofRows
private theorem box36653_2_gram201_run8_eq : (box36653_2_gram201_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_2_gram201_run8 := by decide +kernel

private theorem box36653_2_gram201_run : box36653_2_gram199_right.bind (run row36653Orientation.signs 9 0xa083a3844380405154a15310a18531808150) = box36653_2_gram201_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a3844380405154a15310a18531808150 box36653_2_gram201_run0_eq (box36653_2_gram201_run8_eq)

private def box36653_2_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram201_run8 0 0 5 8 (-66392500394355) false).map Grid.toRows)
private def box36653_2_gram201_left : Option (Grid 11) := box36653_2_gram201_leftRows.map Grid.ofRows
private theorem box36653_2_gram201_left_eq : splitChild? row36653Orientation.signs box36653_2_gram201_run8 0 0 5 8 (-66392500394355) false = box36653_2_gram201_left := by decide +kernel

private def box36653_2_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram201_run8 0 0 5 8 (-66392500394355) true).map Grid.toRows)
private def box36653_2_gram201_right : Option (Grid 11) := box36653_2_gram201_rightRows.map Grid.ofRows
private theorem box36653_2_gram201_right_eq : splitChild? row36653Orientation.signs box36653_2_gram201_run8 0 0 5 8 (-66392500394355) true = box36653_2_gram201_right := by decide +kernel

private def box36653_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram201_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_2_gram202_run0 : Option (Grid 11) := box36653_2_gram202_run0Rows.map Grid.ofRows
private theorem box36653_2_gram202_run0_eq : (box36653_2_gram201_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_2_gram202_run0 := by decide +kernel

private theorem box36653_2_gram202_run : box36653_2_gram201_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_2_gram202_run0 :=
  box36653_2_gram202_run0_eq

def box36653_2_gram202 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_2_gram202_checked : box36653_2_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram201_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram202_run (by decide +kernel)

private def box36653_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram201_right.bind (run row36653Orientation.signs 8 0x65323250324065a853a84286a3846453a643438053a8658242514051548053808250))).map Grid.toRows)
private def box36653_2_gram203_run0 : Option (Grid 11) := box36653_2_gram203_run0Rows.map Grid.ofRows
private theorem box36653_2_gram203_run0_eq : (box36653_2_gram201_right.bind (run row36653Orientation.signs 8 0x65323250324065a853a84286a3846453a643438053a8658242514051548053808250)) = box36653_2_gram203_run0 := by decide +kernel

private def box36653_2_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram203_run0.bind (run row36653Orientation.signs 8 0x65323250324065a853a84286a3846453a643))).map Grid.toRows)
private def box36653_2_gram203_run8 : Option (Grid 11) := box36653_2_gram203_run8Rows.map Grid.ofRows
private theorem box36653_2_gram203_run8_eq : (box36653_2_gram203_run0.bind (run row36653Orientation.signs 8 0x65323250324065a853a84286a3846453a643)) = box36653_2_gram203_run8 := by decide +kernel

private def box36653_2_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram203_run8.bind (run row36653Orientation.signs 1 0x6532))).map Grid.toRows)
private def box36653_2_gram203_run16 : Option (Grid 11) := box36653_2_gram203_run16Rows.map Grid.ofRows
private theorem box36653_2_gram203_run16_eq : (box36653_2_gram203_run8.bind (run row36653Orientation.signs 1 0x6532)) = box36653_2_gram203_run16 := by decide +kernel

private theorem box36653_2_gram203_run : box36653_2_gram201_right.bind (run row36653Orientation.signs 17 0x65323250324065a853a84286a3846453a643438053a8658242514051548053808250) = box36653_2_gram203_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x65323250324065a853a84286a3846453a643438053a8658242514051548053808250 box36653_2_gram203_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x65323250324065a853a84286a3846453a643 box36653_2_gram203_run8_eq (box36653_2_gram203_run16_eq))

def box36653_2_gram203 : Tree 11 := .close 17 0x65323250324065a853a84286a3846453a643438053a8658242514051548053808250
private theorem box36653_2_gram203_checked : box36653_2_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram201_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram203_run (by decide +kernel)

def box36653_2_gram201 : Tree 11 := .split 9 0xa083a3844380405154a15310a18531808150 5 8 (-66392500394355) box36653_2_gram202 box36653_2_gram203
private theorem box36653_2_gram201_checked : box36653_2_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram199_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram201_run box36653_2_gram201_left_eq box36653_2_gram201_right_eq box36653_2_gram202_checked box36653_2_gram203_checked

def box36653_2_gram199 : Tree 11 := .split 1 0x4051 0 8 (66392500394353) box36653_2_gram200 box36653_2_gram201
private theorem box36653_2_gram199_checked : box36653_2_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram198_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram199_run box36653_2_gram199_left_eq box36653_2_gram199_right_eq box36653_2_gram200_checked box36653_2_gram201_checked

private def box36653_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram198_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_2_gram204_run0 : Option (Grid 11) := box36653_2_gram204_run0Rows.map Grid.ofRows
private theorem box36653_2_gram204_run0_eq : (box36653_2_gram198_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_2_gram204_run0 := by decide +kernel

private theorem box36653_2_gram204_run : box36653_2_gram198_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_2_gram204_run0 :=
  box36653_2_gram204_run0_eq

private def box36653_2_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram204_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram204_left : Option (Grid 11) := box36653_2_gram204_leftRows.map Grid.ofRows
private theorem box36653_2_gram204_left_eq : splitChild? row36653Orientation.signs box36653_2_gram204_run0 0 0 0 8 (66392500394353) false = box36653_2_gram204_left := by decide +kernel

private def box36653_2_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram204_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram204_right : Option (Grid 11) := box36653_2_gram204_rightRows.map Grid.ofRows
private theorem box36653_2_gram204_right_eq : splitChild? row36653Orientation.signs box36653_2_gram204_run0 0 0 0 8 (66392500394353) true = box36653_2_gram204_right := by decide +kernel

private def box36653_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram204_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_2_gram205_run0 : Option (Grid 11) := box36653_2_gram205_run0Rows.map Grid.ofRows
private theorem box36653_2_gram205_run0_eq : (box36653_2_gram204_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_2_gram205_run0 := by decide +kernel

private theorem box36653_2_gram205_run : box36653_2_gram204_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_2_gram205_run0 :=
  box36653_2_gram205_run0_eq

private def box36653_2_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram205_run0 0 0 5 8 (-66392500394355) false).map Grid.toRows)
private def box36653_2_gram205_left : Option (Grid 11) := box36653_2_gram205_leftRows.map Grid.ofRows
private theorem box36653_2_gram205_left_eq : splitChild? row36653Orientation.signs box36653_2_gram205_run0 0 0 5 8 (-66392500394355) false = box36653_2_gram205_left := by decide +kernel

private def box36653_2_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram205_run0 0 0 5 8 (-66392500394355) true).map Grid.toRows)
private def box36653_2_gram205_right : Option (Grid 11) := box36653_2_gram205_rightRows.map Grid.ofRows
private theorem box36653_2_gram205_right_eq : splitChild? row36653Orientation.signs box36653_2_gram205_run0 0 0 5 8 (-66392500394355) true = box36653_2_gram205_right := by decide +kernel

private def box36653_2_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram205_left.bind (run row36653Orientation.signs 8 0x326061204210428660a46184a08364a0a360a0834051a36554a1a18053a8a085a365a0526052a685a285658253808250))).map Grid.toRows)
private def box36653_2_gram206_run0 : Option (Grid 11) := box36653_2_gram206_run0Rows.map Grid.ofRows
private theorem box36653_2_gram206_run0_eq : (box36653_2_gram205_left.bind (run row36653Orientation.signs 8 0x326061204210428660a46184a08364a0a360a0834051a36554a1a18053a8a085a365a0526052a685a285658253808250)) = box36653_2_gram206_run0 := by decide +kernel

private def box36653_2_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram206_run0.bind (run row36653Orientation.signs 8 0x326061204210428660a46184a08364a0a360a0834051a36554a1a18053a8a085))).map Grid.toRows)
private def box36653_2_gram206_run8 : Option (Grid 11) := box36653_2_gram206_run8Rows.map Grid.ofRows
private theorem box36653_2_gram206_run8_eq : (box36653_2_gram206_run0.bind (run row36653Orientation.signs 8 0x326061204210428660a46184a08364a0a360a0834051a36554a1a18053a8a085)) = box36653_2_gram206_run8 := by decide +kernel

private def box36653_2_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram206_run8.bind (run row36653Orientation.signs 8 0x326061204210428660a46184a08364a0))).map Grid.toRows)
private def box36653_2_gram206_run16 : Option (Grid 11) := box36653_2_gram206_run16Rows.map Grid.ofRows
private theorem box36653_2_gram206_run16_eq : (box36653_2_gram206_run8.bind (run row36653Orientation.signs 8 0x326061204210428660a46184a08364a0)) = box36653_2_gram206_run16 := by decide +kernel

private theorem box36653_2_gram206_run : box36653_2_gram205_left.bind (run row36653Orientation.signs 24 0x326061204210428660a46184a08364a0a360a0834051a36554a1a18053a8a085a365a0526052a685a285658253808250) = box36653_2_gram206_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x326061204210428660a46184a08364a0a360a0834051a36554a1a18053a8a085a365a0526052a685a285658253808250 box36653_2_gram206_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x326061204210428660a46184a08364a0a360a0834051a36554a1a18053a8a085 box36653_2_gram206_run8_eq (box36653_2_gram206_run16_eq))

private def box36653_2_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram206_run16 0 0 0 5 (182595846254938) false).map Grid.toRows)
private def box36653_2_gram206_left : Option (Grid 11) := box36653_2_gram206_leftRows.map Grid.ofRows
private theorem box36653_2_gram206_left_eq : splitChild? row36653Orientation.signs box36653_2_gram206_run16 0 0 0 5 (182595846254938) false = box36653_2_gram206_left := by decide +kernel

private def box36653_2_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram206_run16 0 0 0 5 (182595846254938) true).map Grid.toRows)
private def box36653_2_gram206_right : Option (Grid 11) := box36653_2_gram206_rightRows.map Grid.ofRows
private theorem box36653_2_gram206_right_eq : splitChild? row36653Orientation.signs box36653_2_gram206_run16 0 0 0 5 (182595846254938) true = box36653_2_gram206_right := by decide +kernel

private def box36653_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram206_left.bind (run row36653Orientation.signs 8 0x4321438031804310321040a681a580a5a685a085658231626052a142408132808250815021506520))).map Grid.toRows)
private def box36653_2_gram207_run0 : Option (Grid 11) := box36653_2_gram207_run0Rows.map Grid.ofRows
private theorem box36653_2_gram207_run0_eq : (box36653_2_gram206_left.bind (run row36653Orientation.signs 8 0x4321438031804310321040a681a580a5a685a085658231626052a142408132808250815021506520)) = box36653_2_gram207_run0 := by decide +kernel

private def box36653_2_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram207_run0.bind (run row36653Orientation.signs 8 0x4321438031804310321040a681a580a5a685a08565823162))).map Grid.toRows)
private def box36653_2_gram207_run8 : Option (Grid 11) := box36653_2_gram207_run8Rows.map Grid.ofRows
private theorem box36653_2_gram207_run8_eq : (box36653_2_gram207_run0.bind (run row36653Orientation.signs 8 0x4321438031804310321040a681a580a5a685a08565823162)) = box36653_2_gram207_run8 := by decide +kernel

private def box36653_2_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram207_run8.bind (run row36653Orientation.signs 4 0x4321438031804310))).map Grid.toRows)
private def box36653_2_gram207_run16 : Option (Grid 11) := box36653_2_gram207_run16Rows.map Grid.ofRows
private theorem box36653_2_gram207_run16_eq : (box36653_2_gram207_run8.bind (run row36653Orientation.signs 4 0x4321438031804310)) = box36653_2_gram207_run16 := by decide +kernel

private theorem box36653_2_gram207_run : box36653_2_gram206_left.bind (run row36653Orientation.signs 20 0x4321438031804310321040a681a580a5a685a085658231626052a142408132808250815021506520) = box36653_2_gram207_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x4321438031804310321040a681a580a5a685a085658231626052a142408132808250815021506520 box36653_2_gram207_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x4321438031804310321040a681a580a5a685a08565823162 box36653_2_gram207_run8_eq (box36653_2_gram207_run16_eq))

def box36653_2_gram207 : Tree 11 := .close 20 0x4321438031804310321040a681a580a5a685a085658231626052a142408132808250815021506520
private theorem box36653_2_gram207_checked : box36653_2_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram206_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram207_run (by decide +kernel)

private def box36653_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram206_right.bind (run row36653Orientation.signs 8 0x632131806120321081a53162a1422150))).map Grid.toRows)
private def box36653_2_gram208_run0 : Option (Grid 11) := box36653_2_gram208_run0Rows.map Grid.ofRows
private theorem box36653_2_gram208_run0_eq : (box36653_2_gram206_right.bind (run row36653Orientation.signs 8 0x632131806120321081a53162a1422150)) = box36653_2_gram208_run0 := by decide +kernel

private theorem box36653_2_gram208_run : box36653_2_gram206_right.bind (run row36653Orientation.signs 8 0x632131806120321081a53162a1422150) = box36653_2_gram208_run0 :=
  box36653_2_gram208_run0_eq

def box36653_2_gram208 : Tree 11 := .close 8 0x632131806120321081a53162a1422150
private theorem box36653_2_gram208_checked : box36653_2_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram206_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram208_run (by decide +kernel)

def box36653_2_gram206 : Tree 11 := .split 24 0x326061204210428660a46184a08364a0a360a0834051a36554a1a18053a8a085a365a0526052a685a285658253808250 0 5 (182595846254938) box36653_2_gram207 box36653_2_gram208
private theorem box36653_2_gram206_checked : box36653_2_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram205_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram206_run box36653_2_gram206_left_eq box36653_2_gram206_right_eq box36653_2_gram207_checked box36653_2_gram208_checked

private def box36653_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram205_right.bind (run row36653Orientation.signs 8 0x40866052653264326051405143803240652054206120421053a84286a3656184608464536052405154804380a6853285658240515480538082508150))).map Grid.toRows)
private def box36653_2_gram209_run0 : Option (Grid 11) := box36653_2_gram209_run0Rows.map Grid.ofRows
private theorem box36653_2_gram209_run0_eq : (box36653_2_gram205_right.bind (run row36653Orientation.signs 8 0x40866052653264326051405143803240652054206120421053a84286a3656184608464536052405154804380a6853285658240515480538082508150)) = box36653_2_gram209_run0 := by decide +kernel

private def box36653_2_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram209_run0.bind (run row36653Orientation.signs 8 0x40866052653264326051405143803240652054206120421053a84286a3656184608464536052405154804380))).map Grid.toRows)
private def box36653_2_gram209_run8 : Option (Grid 11) := box36653_2_gram209_run8Rows.map Grid.ofRows
private theorem box36653_2_gram209_run8_eq : (box36653_2_gram209_run0.bind (run row36653Orientation.signs 8 0x40866052653264326051405143803240652054206120421053a84286a3656184608464536052405154804380)) = box36653_2_gram209_run8 := by decide +kernel

private def box36653_2_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram209_run8.bind (run row36653Orientation.signs 8 0x40866052653264326051405143803240652054206120421053a84286))).map Grid.toRows)
private def box36653_2_gram209_run16 : Option (Grid 11) := box36653_2_gram209_run16Rows.map Grid.ofRows
private theorem box36653_2_gram209_run16_eq : (box36653_2_gram209_run8.bind (run row36653Orientation.signs 8 0x40866052653264326051405143803240652054206120421053a84286)) = box36653_2_gram209_run16 := by decide +kernel

private def box36653_2_gram209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram209_run16.bind (run row36653Orientation.signs 6 0x408660526532643260514051))).map Grid.toRows)
private def box36653_2_gram209_run24 : Option (Grid 11) := box36653_2_gram209_run24Rows.map Grid.ofRows
private theorem box36653_2_gram209_run24_eq : (box36653_2_gram209_run16.bind (run row36653Orientation.signs 6 0x408660526532643260514051)) = box36653_2_gram209_run24 := by decide +kernel

private theorem box36653_2_gram209_run : box36653_2_gram205_right.bind (run row36653Orientation.signs 30 0x40866052653264326051405143803240652054206120421053a84286a3656184608464536052405154804380a6853285658240515480538082508150) = box36653_2_gram209_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x40866052653264326051405143803240652054206120421053a84286a3656184608464536052405154804380a6853285658240515480538082508150 box36653_2_gram209_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x40866052653264326051405143803240652054206120421053a84286a3656184608464536052405154804380 box36653_2_gram209_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x40866052653264326051405143803240652054206120421053a84286 box36653_2_gram209_run16_eq (box36653_2_gram209_run24_eq)))

def box36653_2_gram209 : Tree 11 := .close 30 0x40866052653264326051405143803240652054206120421053a84286a3656184608464536052405154804380a6853285658240515480538082508150
private theorem box36653_2_gram209_checked : box36653_2_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram205_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram209_run (by decide +kernel)

def box36653_2_gram205 : Tree 11 := .split 3 0x531031808150 5 8 (-66392500394355) box36653_2_gram206 box36653_2_gram209
private theorem box36653_2_gram205_checked : box36653_2_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram204_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram205_run box36653_2_gram205_left_eq box36653_2_gram205_right_eq box36653_2_gram206_checked box36653_2_gram209_checked

private def box36653_2_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram204_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_2_gram210_run0 : Option (Grid 11) := box36653_2_gram210_run0Rows.map Grid.ofRows
private theorem box36653_2_gram210_run0_eq : (box36653_2_gram204_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_2_gram210_run0 := by decide +kernel

private theorem box36653_2_gram210_run : box36653_2_gram204_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_2_gram210_run0 :=
  box36653_2_gram210_run0_eq

private def box36653_2_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram210_run0 0 0 5 8 (-66392500394355) false).map Grid.toRows)
private def box36653_2_gram210_left : Option (Grid 11) := box36653_2_gram210_leftRows.map Grid.ofRows
private theorem box36653_2_gram210_left_eq : splitChild? row36653Orientation.signs box36653_2_gram210_run0 0 0 5 8 (-66392500394355) false = box36653_2_gram210_left := by decide +kernel

private def box36653_2_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram210_run0 0 0 5 8 (-66392500394355) true).map Grid.toRows)
private def box36653_2_gram210_right : Option (Grid 11) := box36653_2_gram210_rightRows.map Grid.ofRows
private theorem box36653_2_gram210_right_eq : splitChild? row36653Orientation.signs box36653_2_gram210_run0 0 0 5 8 (-66392500394355) true = box36653_2_gram210_right := by decide +kernel

private theorem box36653_2_gram211_run : box36653_2_gram210_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram210_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram210_left

private def box36653_2_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram210_left 0 0 0 5 (182595846254938) false).map Grid.toRows)
private def box36653_2_gram211_left : Option (Grid 11) := box36653_2_gram211_leftRows.map Grid.ofRows
private theorem box36653_2_gram211_left_eq : splitChild? row36653Orientation.signs box36653_2_gram210_left 0 0 0 5 (182595846254938) false = box36653_2_gram211_left := by decide +kernel

private def box36653_2_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram210_left 0 0 0 5 (182595846254938) true).map Grid.toRows)
private def box36653_2_gram211_right : Option (Grid 11) := box36653_2_gram211_rightRows.map Grid.ofRows
private theorem box36653_2_gram211_right_eq : splitChild? row36653Orientation.signs box36653_2_gram210_left 0 0 0 5 (182595846254938) true = box36653_2_gram211_right := by decide +kernel

private def box36653_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram211_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285408182508150))).map Grid.toRows)
private def box36653_2_gram212_run0 : Option (Grid 11) := box36653_2_gram212_run0Rows.map Grid.ofRows
private theorem box36653_2_gram212_run0_eq : (box36653_2_gram211_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285408182508150)) = box36653_2_gram212_run0 := by decide +kernel

private def box36653_2_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram212_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_2_gram212_run8 : Option (Grid 11) := box36653_2_gram212_run8Rows.map Grid.ofRows
private theorem box36653_2_gram212_run8_eq : (box36653_2_gram212_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_2_gram212_run8 := by decide +kernel

private theorem box36653_2_gram212_run : box36653_2_gram211_left.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a0524380a285408182508150) = box36653_2_gram212_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a0524380a285408182508150 box36653_2_gram212_run0_eq (box36653_2_gram212_run8_eq)

def box36653_2_gram212 : Tree 11 := .close 10 0x80a5a083a340a085a0524380a285408182508150
private theorem box36653_2_gram212_checked : box36653_2_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram211_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram212_run (by decide +kernel)

private def box36653_2_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram211_right.bind (run row36653Orientation.signs 5 0x421054a1a18581502150))).map Grid.toRows)
private def box36653_2_gram213_run0 : Option (Grid 11) := box36653_2_gram213_run0Rows.map Grid.ofRows
private theorem box36653_2_gram213_run0_eq : (box36653_2_gram211_right.bind (run row36653Orientation.signs 5 0x421054a1a18581502150)) = box36653_2_gram213_run0 := by decide +kernel

private theorem box36653_2_gram213_run : box36653_2_gram211_right.bind (run row36653Orientation.signs 5 0x421054a1a18581502150) = box36653_2_gram213_run0 :=
  box36653_2_gram213_run0_eq

private def box36653_2_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram213_run0 0 0 0 8 (79303983267751) false).map Grid.toRows)
private def box36653_2_gram213_left : Option (Grid 11) := box36653_2_gram213_leftRows.map Grid.ofRows
private theorem box36653_2_gram213_left_eq : splitChild? row36653Orientation.signs box36653_2_gram213_run0 0 0 0 8 (79303983267751) false = box36653_2_gram213_left := by decide +kernel

private def box36653_2_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram213_run0 0 0 0 8 (79303983267751) true).map Grid.toRows)
private def box36653_2_gram213_right : Option (Grid 11) := box36653_2_gram213_rightRows.map Grid.ofRows
private theorem box36653_2_gram213_right_eq : splitChild? row36653Orientation.signs box36653_2_gram213_run0 0 0 0 8 (79303983267751) true = box36653_2_gram213_right := by decide +kernel

private def box36653_2_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram213_left.bind (run row36653Orientation.signs 8 0x4086608440636453603232614051548043806120321061845463645365826032408153804380318082508150))).map Grid.toRows)
private def box36653_2_gram214_run0 : Option (Grid 11) := box36653_2_gram214_run0Rows.map Grid.ofRows
private theorem box36653_2_gram214_run0_eq : (box36653_2_gram213_left.bind (run row36653Orientation.signs 8 0x4086608440636453603232614051548043806120321061845463645365826032408153804380318082508150)) = box36653_2_gram214_run0 := by decide +kernel

private def box36653_2_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram214_run0.bind (run row36653Orientation.signs 8 0x40866084406364536032326140515480438061203210618454636453))).map Grid.toRows)
private def box36653_2_gram214_run8 : Option (Grid 11) := box36653_2_gram214_run8Rows.map Grid.ofRows
private theorem box36653_2_gram214_run8_eq : (box36653_2_gram214_run0.bind (run row36653Orientation.signs 8 0x40866084406364536032326140515480438061203210618454636453)) = box36653_2_gram214_run8 := by decide +kernel

private def box36653_2_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram214_run8.bind (run row36653Orientation.signs 6 0x408660844063645360323261))).map Grid.toRows)
private def box36653_2_gram214_run16 : Option (Grid 11) := box36653_2_gram214_run16Rows.map Grid.ofRows
private theorem box36653_2_gram214_run16_eq : (box36653_2_gram214_run8.bind (run row36653Orientation.signs 6 0x408660844063645360323261)) = box36653_2_gram214_run16 := by decide +kernel

private theorem box36653_2_gram214_run : box36653_2_gram213_left.bind (run row36653Orientation.signs 22 0x4086608440636453603232614051548043806120321061845463645365826032408153804380318082508150) = box36653_2_gram214_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4086608440636453603232614051548043806120321061845463645365826032408153804380318082508150 box36653_2_gram214_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x40866084406364536032326140515480438061203210618454636453 box36653_2_gram214_run8_eq (box36653_2_gram214_run16_eq))

def box36653_2_gram214 : Tree 11 := .close 22 0x4086608440636453603232614051548043806120321061845463645365826032408153804380318082508150
private theorem box36653_2_gram214_checked : box36653_2_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram213_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram214_run (by decide +kernel)

private def box36653_2_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram213_right.bind (run row36653Orientation.signs 8 0x4321321042863165618464536582615282414231548043803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_2_gram215_run0 : Option (Grid 11) := box36653_2_gram215_run0Rows.map Grid.ofRows
private theorem box36653_2_gram215_run0_eq : (box36653_2_gram213_right.bind (run row36653Orientation.signs 8 0x4321321042863165618464536582615282414231548043803210428664536582408153804380318082508150)) = box36653_2_gram215_run0 := by decide +kernel

private def box36653_2_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram215_run0.bind (run row36653Orientation.signs 8 0x43213210428631656184645365826152824142315480438032104286))).map Grid.toRows)
private def box36653_2_gram215_run8 : Option (Grid 11) := box36653_2_gram215_run8Rows.map Grid.ofRows
private theorem box36653_2_gram215_run8_eq : (box36653_2_gram215_run0.bind (run row36653Orientation.signs 8 0x43213210428631656184645365826152824142315480438032104286)) = box36653_2_gram215_run8 := by decide +kernel

private def box36653_2_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram215_run8.bind (run row36653Orientation.signs 6 0x432132104286316561846453))).map Grid.toRows)
private def box36653_2_gram215_run16 : Option (Grid 11) := box36653_2_gram215_run16Rows.map Grid.ofRows
private theorem box36653_2_gram215_run16_eq : (box36653_2_gram215_run8.bind (run row36653Orientation.signs 6 0x432132104286316561846453)) = box36653_2_gram215_run16 := by decide +kernel

private theorem box36653_2_gram215_run : box36653_2_gram213_right.bind (run row36653Orientation.signs 22 0x4321321042863165618464536582615282414231548043803210428664536582408153804380318082508150) = box36653_2_gram215_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4321321042863165618464536582615282414231548043803210428664536582408153804380318082508150 box36653_2_gram215_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x43213210428631656184645365826152824142315480438032104286 box36653_2_gram215_run8_eq (box36653_2_gram215_run16_eq))

def box36653_2_gram215 : Tree 11 := .close 22 0x4321321042863165618464536582615282414231548043803210428664536582408153804380318082508150
private theorem box36653_2_gram215_checked : box36653_2_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram213_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram215_run (by decide +kernel)

def box36653_2_gram213 : Tree 11 := .split 5 0x421054a1a18581502150 0 8 (79303983267751) box36653_2_gram214 box36653_2_gram215
private theorem box36653_2_gram213_checked : box36653_2_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram211_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram213_run box36653_2_gram213_left_eq box36653_2_gram213_right_eq box36653_2_gram214_checked box36653_2_gram215_checked

def box36653_2_gram211 : Tree 11 := .split 0 0x0 0 5 (182595846254938) box36653_2_gram212 box36653_2_gram213
private theorem box36653_2_gram211_checked : box36653_2_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram210_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram211_run box36653_2_gram211_left_eq box36653_2_gram211_right_eq box36653_2_gram212_checked box36653_2_gram213_checked

private def box36653_2_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram210_right.bind (run row36653Orientation.signs 8 0x53a8a38454a14380a1856582408182508150))).map Grid.toRows)
private def box36653_2_gram216_run0 : Option (Grid 11) := box36653_2_gram216_run0Rows.map Grid.ofRows
private theorem box36653_2_gram216_run0_eq : (box36653_2_gram210_right.bind (run row36653Orientation.signs 8 0x53a8a38454a14380a1856582408182508150)) = box36653_2_gram216_run0 := by decide +kernel

private def box36653_2_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram216_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram216_run8 : Option (Grid 11) := box36653_2_gram216_run8Rows.map Grid.ofRows
private theorem box36653_2_gram216_run8_eq : (box36653_2_gram216_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram216_run8 := by decide +kernel

private theorem box36653_2_gram216_run : box36653_2_gram210_right.bind (run row36653Orientation.signs 9 0x53a8a38454a14380a1856582408182508150) = box36653_2_gram216_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a38454a14380a1856582408182508150 box36653_2_gram216_run0_eq (box36653_2_gram216_run8_eq)

private def box36653_2_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram216_run8 0 0 0 5 (182595846254938) false).map Grid.toRows)
private def box36653_2_gram216_left : Option (Grid 11) := box36653_2_gram216_leftRows.map Grid.ofRows
private theorem box36653_2_gram216_left_eq : splitChild? row36653Orientation.signs box36653_2_gram216_run8 0 0 0 5 (182595846254938) false = box36653_2_gram216_left := by decide +kernel

private def box36653_2_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram216_run8 0 0 0 5 (182595846254938) true).map Grid.toRows)
private def box36653_2_gram216_right : Option (Grid 11) := box36653_2_gram216_rightRows.map Grid.ofRows
private theorem box36653_2_gram216_right_eq : splitChild? row36653Orientation.signs box36653_2_gram216_run8 0 0 0 5 (182595846254938) true = box36653_2_gram216_right := by decide +kernel

private def box36653_2_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram216_left.bind (run row36653Orientation.signs 8 0x215331626132326132406120421032104286608561846453658260524051548053803180825081502150))).map Grid.toRows)
private def box36653_2_gram217_run0 : Option (Grid 11) := box36653_2_gram217_run0Rows.map Grid.ofRows
private theorem box36653_2_gram217_run0_eq : (box36653_2_gram216_left.bind (run row36653Orientation.signs 8 0x215331626132326132406120421032104286608561846453658260524051548053803180825081502150)) = box36653_2_gram217_run0 := by decide +kernel

private def box36653_2_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram217_run0.bind (run row36653Orientation.signs 8 0x2153316261323261324061204210321042866085618464536582))).map Grid.toRows)
private def box36653_2_gram217_run8 : Option (Grid 11) := box36653_2_gram217_run8Rows.map Grid.ofRows
private theorem box36653_2_gram217_run8_eq : (box36653_2_gram217_run0.bind (run row36653Orientation.signs 8 0x2153316261323261324061204210321042866085618464536582)) = box36653_2_gram217_run8 := by decide +kernel

private def box36653_2_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram217_run8.bind (run row36653Orientation.signs 5 0x21533162613232613240))).map Grid.toRows)
private def box36653_2_gram217_run16 : Option (Grid 11) := box36653_2_gram217_run16Rows.map Grid.ofRows
private theorem box36653_2_gram217_run16_eq : (box36653_2_gram217_run8.bind (run row36653Orientation.signs 5 0x21533162613232613240)) = box36653_2_gram217_run16 := by decide +kernel

private theorem box36653_2_gram217_run : box36653_2_gram216_left.bind (run row36653Orientation.signs 21 0x215331626132326132406120421032104286608561846453658260524051548053803180825081502150) = box36653_2_gram217_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x215331626132326132406120421032104286608561846453658260524051548053803180825081502150 box36653_2_gram217_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x2153316261323261324061204210321042866085618464536582 box36653_2_gram217_run8_eq (box36653_2_gram217_run16_eq))

def box36653_2_gram217 : Tree 11 := .close 21 0x215331626132326132406120421032104286608561846453658260524051548053803180825081502150
private theorem box36653_2_gram217_checked : box36653_2_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram216_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram217_run (by decide +kernel)

private def box36653_2_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram216_right.bind (run row36653Orientation.signs 8 0x3261324143214380324061204286618464536043658254a140518241423143805310421032104286a185546364536582408153803180825081502150))).map Grid.toRows)
private def box36653_2_gram218_run0 : Option (Grid 11) := box36653_2_gram218_run0Rows.map Grid.ofRows
private theorem box36653_2_gram218_run0_eq : (box36653_2_gram216_right.bind (run row36653Orientation.signs 8 0x3261324143214380324061204286618464536043658254a140518241423143805310421032104286a185546364536582408153803180825081502150)) = box36653_2_gram218_run0 := by decide +kernel

private def box36653_2_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram218_run0.bind (run row36653Orientation.signs 8 0x3261324143214380324061204286618464536043658254a140518241423143805310421032104286a1855463))).map Grid.toRows)
private def box36653_2_gram218_run8 : Option (Grid 11) := box36653_2_gram218_run8Rows.map Grid.ofRows
private theorem box36653_2_gram218_run8_eq : (box36653_2_gram218_run0.bind (run row36653Orientation.signs 8 0x3261324143214380324061204286618464536043658254a140518241423143805310421032104286a1855463)) = box36653_2_gram218_run8 := by decide +kernel

private def box36653_2_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram218_run8.bind (run row36653Orientation.signs 8 0x3261324143214380324061204286618464536043658254a140518241))).map Grid.toRows)
private def box36653_2_gram218_run16 : Option (Grid 11) := box36653_2_gram218_run16Rows.map Grid.ofRows
private theorem box36653_2_gram218_run16_eq : (box36653_2_gram218_run8.bind (run row36653Orientation.signs 8 0x3261324143214380324061204286618464536043658254a140518241)) = box36653_2_gram218_run16 := by decide +kernel

private def box36653_2_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram218_run16.bind (run row36653Orientation.signs 6 0x326132414321438032406120))).map Grid.toRows)
private def box36653_2_gram218_run24 : Option (Grid 11) := box36653_2_gram218_run24Rows.map Grid.ofRows
private theorem box36653_2_gram218_run24_eq : (box36653_2_gram218_run16.bind (run row36653Orientation.signs 6 0x326132414321438032406120)) = box36653_2_gram218_run24 := by decide +kernel

private theorem box36653_2_gram218_run : box36653_2_gram216_right.bind (run row36653Orientation.signs 30 0x3261324143214380324061204286618464536043658254a140518241423143805310421032104286a185546364536582408153803180825081502150) = box36653_2_gram218_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x3261324143214380324061204286618464536043658254a140518241423143805310421032104286a185546364536582408153803180825081502150 box36653_2_gram218_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x3261324143214380324061204286618464536043658254a140518241423143805310421032104286a1855463 box36653_2_gram218_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x3261324143214380324061204286618464536043658254a140518241 box36653_2_gram218_run16_eq (box36653_2_gram218_run24_eq)))

def box36653_2_gram218 : Tree 11 := .close 30 0x3261324143214380324061204286618464536043658254a140518241423143805310421032104286a185546364536582408153803180825081502150
private theorem box36653_2_gram218_checked : box36653_2_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram216_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram218_run (by decide +kernel)

def box36653_2_gram216 : Tree 11 := .split 9 0x53a8a38454a14380a1856582408182508150 0 5 (182595846254938) box36653_2_gram217 box36653_2_gram218
private theorem box36653_2_gram216_checked : box36653_2_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram210_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram216_run box36653_2_gram216_left_eq box36653_2_gram216_right_eq box36653_2_gram217_checked box36653_2_gram218_checked

def box36653_2_gram210 : Tree 11 := .split 3 0x531031808150 5 8 (-66392500394355) box36653_2_gram211 box36653_2_gram216
private theorem box36653_2_gram210_checked : box36653_2_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram204_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram210_run box36653_2_gram210_left_eq box36653_2_gram210_right_eq box36653_2_gram211_checked box36653_2_gram216_checked

def box36653_2_gram204 : Tree 11 := .split 1 0x2150 0 8 (66392500394353) box36653_2_gram205 box36653_2_gram210
private theorem box36653_2_gram204_checked : box36653_2_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram198_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram204_run box36653_2_gram204_left_eq box36653_2_gram204_right_eq box36653_2_gram205_checked box36653_2_gram210_checked

def box36653_2_gram198 : Tree 11 := .split 0 0x0 0 5 (169684363381540) box36653_2_gram199 box36653_2_gram204
private theorem box36653_2_gram198_checked : box36653_2_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram192_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram198_run box36653_2_gram198_left_eq box36653_2_gram198_right_eq box36653_2_gram199_checked box36653_2_gram204_checked

def box36653_2_gram192 : Tree 11 := .split 0 0x0 0 8 (40569534647557) box36653_2_gram193 box36653_2_gram198
private theorem box36653_2_gram192_checked : box36653_2_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram191_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram192_run box36653_2_gram192_left_eq box36653_2_gram192_right_eq box36653_2_gram193_checked box36653_2_gram198_checked

private def box36653_2_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram191_right.bind (run row36653Orientation.signs 2 0x405154a8))).map Grid.toRows)
private def box36653_2_gram219_run0 : Option (Grid 11) := box36653_2_gram219_run0Rows.map Grid.ofRows
private theorem box36653_2_gram219_run0_eq : (box36653_2_gram191_right.bind (run row36653Orientation.signs 2 0x405154a8)) = box36653_2_gram219_run0 := by decide +kernel

private theorem box36653_2_gram219_run : box36653_2_gram191_right.bind (run row36653Orientation.signs 2 0x405154a8) = box36653_2_gram219_run0 :=
  box36653_2_gram219_run0_eq

private def box36653_2_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram219_run0 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram219_left : Option (Grid 11) := box36653_2_gram219_leftRows.map Grid.ofRows
private theorem box36653_2_gram219_left_eq : splitChild? row36653Orientation.signs box36653_2_gram219_run0 0 0 0 8 (40569534647557) false = box36653_2_gram219_left := by decide +kernel

private def box36653_2_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram219_run0 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram219_right : Option (Grid 11) := box36653_2_gram219_rightRows.map Grid.ofRows
private theorem box36653_2_gram219_right_eq : splitChild? row36653Orientation.signs box36653_2_gram219_run0 0 0 0 8 (40569534647557) true = box36653_2_gram219_right := by decide +kernel

private def box36653_2_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram219_left.bind (run row36653Orientation.signs 8 0x40636043605265416480438064306130618460524051548043808140658240515480318082508150))).map Grid.toRows)
private def box36653_2_gram220_run0 : Option (Grid 11) := box36653_2_gram220_run0Rows.map Grid.ofRows
private theorem box36653_2_gram220_run0_eq : (box36653_2_gram219_left.bind (run row36653Orientation.signs 8 0x40636043605265416480438064306130618460524051548043808140658240515480318082508150)) = box36653_2_gram220_run0 := by decide +kernel

private def box36653_2_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram220_run0.bind (run row36653Orientation.signs 8 0x406360436052654164804380643061306184605240515480))).map Grid.toRows)
private def box36653_2_gram220_run8 : Option (Grid 11) := box36653_2_gram220_run8Rows.map Grid.ofRows
private theorem box36653_2_gram220_run8_eq : (box36653_2_gram220_run0.bind (run row36653Orientation.signs 8 0x406360436052654164804380643061306184605240515480)) = box36653_2_gram220_run8 := by decide +kernel

private def box36653_2_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram220_run8.bind (run row36653Orientation.signs 4 0x4063604360526541))).map Grid.toRows)
private def box36653_2_gram220_run16 : Option (Grid 11) := box36653_2_gram220_run16Rows.map Grid.ofRows
private theorem box36653_2_gram220_run16_eq : (box36653_2_gram220_run8.bind (run row36653Orientation.signs 4 0x4063604360526541)) = box36653_2_gram220_run16 := by decide +kernel

private theorem box36653_2_gram220_run : box36653_2_gram219_left.bind (run row36653Orientation.signs 20 0x40636043605265416480438064306130618460524051548043808140658240515480318082508150) = box36653_2_gram220_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x40636043605265416480438064306130618460524051548043808140658240515480318082508150 box36653_2_gram220_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x406360436052654164804380643061306184605240515480 box36653_2_gram220_run8_eq (box36653_2_gram220_run16_eq))

def box36653_2_gram220 : Tree 11 := .close 20 0x40636043605265416480438064306130618460524051548043808140658240515480318082508150
private theorem box36653_2_gram220_checked : box36653_2_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram219_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram220_run (by decide +kernel)

private def box36653_2_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram219_right.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043605240514380a340a05254a1405154804380a285a18565824051548082508150))).map Grid.toRows)
private def box36653_2_gram221_run0 : Option (Grid 11) := box36653_2_gram221_run0Rows.map Grid.ofRows
private theorem box36653_2_gram221_run0_eq : (box36653_2_gram219_right.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043605240514380a340a05254a1405154804380a285a18565824051548082508150)) = box36653_2_gram221_run0 := by decide +kernel

private def box36653_2_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_run0.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043605240514380a340a05254a140515480))).map Grid.toRows)
private def box36653_2_gram221_run8 : Option (Grid 11) := box36653_2_gram221_run8Rows.map Grid.ofRows
private theorem box36653_2_gram221_run8_eq : (box36653_2_gram221_run0.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043605240514380a340a05254a140515480)) = box36653_2_gram221_run8 := by decide +kernel

private def box36653_2_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_run8.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043))).map Grid.toRows)
private def box36653_2_gram221_run16 : Option (Grid 11) := box36653_2_gram221_run16Rows.map Grid.ofRows
private theorem box36653_2_gram221_run16_eq : (box36653_2_gram221_run8.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043)) = box36653_2_gram221_run16 := by decide +kernel

private def box36653_2_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_run16.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340))).map Grid.toRows)
private def box36653_2_gram221_run24 : Option (Grid 11) := box36653_2_gram221_run24Rows.map Grid.ofRows
private theorem box36653_2_gram221_run24_eq : (box36653_2_gram221_run16.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340)) = box36653_2_gram221_run24 := by decide +kernel

private def box36653_2_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_run24.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a240))).map Grid.toRows)
private def box36653_2_gram221_run32 : Option (Grid 11) := box36653_2_gram221_run32Rows.map Grid.ofRows
private theorem box36653_2_gram221_run32_eq : (box36653_2_gram221_run24.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a240)) = box36653_2_gram221_run32 := by decide +kernel

private def box36653_2_gram221_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_run32.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286))).map Grid.toRows)
private def box36653_2_gram221_run40 : Option (Grid 11) := box36653_2_gram221_run40Rows.map Grid.ofRows
private theorem box36653_2_gram221_run40_eq : (box36653_2_gram221_run32.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286)) = box36653_2_gram221_run40 := by decide +kernel

private def box36653_2_gram221_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_run40.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286))).map Grid.toRows)
private def box36653_2_gram221_run48 : Option (Grid 11) := box36653_2_gram221_run48Rows.map Grid.ofRows
private theorem box36653_2_gram221_run48_eq : (box36653_2_gram221_run40.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286)) = box36653_2_gram221_run48 := by decide +kernel

private def box36653_2_gram221_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_run48.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340))).map Grid.toRows)
private def box36653_2_gram221_run56 : Option (Grid 11) := box36653_2_gram221_run56Rows.map Grid.ofRows
private theorem box36653_2_gram221_run56_eq : (box36653_2_gram221_run48.bind (run row36653Orientation.signs 8 0xa083a052a340a2404286a083a052605264a0a340)) = box36653_2_gram221_run56 := by decide +kernel

private def box36653_2_gram221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_run56.bind (run row36653Orientation.signs 2 0xa083a052))).map Grid.toRows)
private def box36653_2_gram221_run64 : Option (Grid 11) := box36653_2_gram221_run64Rows.map Grid.ofRows
private theorem box36653_2_gram221_run64_eq : (box36653_2_gram221_run56.bind (run row36653Orientation.signs 2 0xa083a052)) = box36653_2_gram221_run64 := by decide +kernel

private theorem box36653_2_gram221_run : box36653_2_gram219_right.bind (run row36653Orientation.signs 66 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043605240514380a340a05254a1405154804380a285a18565824051548082508150) = box36653_2_gram221_run64 :=
  run_from_eq row36653Orientation.signs 8 58 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043605240514380a340a05254a1405154804380a285a18565824051548082508150 box36653_2_gram221_run0_eq (run_from_eq row36653Orientation.signs 8 50 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043605240514380a340a05254a140515480 box36653_2_gram221_run8_eq (run_from_eq row36653Orientation.signs 8 42 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043 box36653_2_gram221_run16_eq (run_from_eq row36653Orientation.signs 8 34 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340 box36653_2_gram221_run24_eq (run_from_eq row36653Orientation.signs 8 26 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a240 box36653_2_gram221_run32_eq (run_from_eq row36653Orientation.signs 8 18 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286 box36653_2_gram221_run40_eq (run_from_eq row36653Orientation.signs 8 10 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286 box36653_2_gram221_run48_eq (run_from_eq row36653Orientation.signs 8 2 0xa083a052a340a2404286a083a052605264a0a340 box36653_2_gram221_run56_eq (box36653_2_gram221_run64_eq))))))))

private def box36653_2_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram221_run64 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram221_left : Option (Grid 11) := box36653_2_gram221_leftRows.map Grid.ofRows
private theorem box36653_2_gram221_left_eq : splitChild? row36653Orientation.signs box36653_2_gram221_run64 0 0 0 5 (169684363381540) false = box36653_2_gram221_left := by decide +kernel

private def box36653_2_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram221_run64 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram221_right : Option (Grid 11) := box36653_2_gram221_rightRows.map Grid.ofRows
private theorem box36653_2_gram221_right_eq : splitChild? row36653Orientation.signs box36653_2_gram221_run64 0 0 0 5 (169684363381540) true = box36653_2_gram221_right := by decide +kernel

private def box36653_2_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_left.bind (run row36653Orientation.signs 8 0x804343624051438032405420421042864051548082502150))).map Grid.toRows)
private def box36653_2_gram222_run0 : Option (Grid 11) := box36653_2_gram222_run0Rows.map Grid.ofRows
private theorem box36653_2_gram222_run0_eq : (box36653_2_gram221_left.bind (run row36653Orientation.signs 8 0x804343624051438032405420421042864051548082502150)) = box36653_2_gram222_run0 := by decide +kernel

private def box36653_2_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram222_run0.bind (run row36653Orientation.signs 4 0x8043436240514380))).map Grid.toRows)
private def box36653_2_gram222_run8 : Option (Grid 11) := box36653_2_gram222_run8Rows.map Grid.ofRows
private theorem box36653_2_gram222_run8_eq : (box36653_2_gram222_run0.bind (run row36653Orientation.signs 4 0x8043436240514380)) = box36653_2_gram222_run8 := by decide +kernel

private theorem box36653_2_gram222_run : box36653_2_gram221_left.bind (run row36653Orientation.signs 12 0x804343624051438032405420421042864051548082502150) = box36653_2_gram222_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x804343624051438032405420421042864051548082502150 box36653_2_gram222_run0_eq (box36653_2_gram222_run8_eq)

def box36653_2_gram222 : Tree 11 := .close 12 0x804343624051438032405420421042864051548082502150
private theorem box36653_2_gram222_checked : box36653_2_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram221_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram222_run (by decide +kernel)

private def box36653_2_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram221_right.bind (run row36653Orientation.signs 8 0x5041542042636432405143803240542054104286405164a082505410))).map Grid.toRows)
private def box36653_2_gram223_run0 : Option (Grid 11) := box36653_2_gram223_run0Rows.map Grid.ofRows
private theorem box36653_2_gram223_run0_eq : (box36653_2_gram221_right.bind (run row36653Orientation.signs 8 0x5041542042636432405143803240542054104286405164a082505410)) = box36653_2_gram223_run0 := by decide +kernel

private def box36653_2_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram223_run0.bind (run row36653Orientation.signs 6 0x504154204263643240514380))).map Grid.toRows)
private def box36653_2_gram223_run8 : Option (Grid 11) := box36653_2_gram223_run8Rows.map Grid.ofRows
private theorem box36653_2_gram223_run8_eq : (box36653_2_gram223_run0.bind (run row36653Orientation.signs 6 0x504154204263643240514380)) = box36653_2_gram223_run8 := by decide +kernel

private theorem box36653_2_gram223_run : box36653_2_gram221_right.bind (run row36653Orientation.signs 14 0x5041542042636432405143803240542054104286405164a082505410) = box36653_2_gram223_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x5041542042636432405143803240542054104286405164a082505410 box36653_2_gram223_run0_eq (box36653_2_gram223_run8_eq)

def box36653_2_gram223 : Tree 11 := .close 14 0x5041542042636432405143803240542054104286405164a082505410
private theorem box36653_2_gram223_checked : box36653_2_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram221_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram223_run (by decide +kernel)

def box36653_2_gram221 : Tree 11 := .split 66 0xa083a052a340a2404286a083a052605264a0a340a2404286a083a05264a0a340a2404286a083a05264a03260a340a24065204286a05264a0a2404286a052605264a0a24065204286605264a06520a0836052a340652060436052438065204210a0836043605240514380a340a05254a1405154804380a285a18565824051548082508150 0 5 (169684363381540) box36653_2_gram222 box36653_2_gram223
private theorem box36653_2_gram221_checked : box36653_2_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram219_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram221_run box36653_2_gram221_left_eq box36653_2_gram221_right_eq box36653_2_gram222_checked box36653_2_gram223_checked

def box36653_2_gram219 : Tree 11 := .split 2 0x405154a8 0 8 (40569534647557) box36653_2_gram220 box36653_2_gram221
private theorem box36653_2_gram219_checked : box36653_2_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram191_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram219_run box36653_2_gram219_left_eq box36653_2_gram219_right_eq box36653_2_gram220_checked box36653_2_gram221_checked

def box36653_2_gram191 : Tree 11 := .split 2 0x40512150 5 8 (-40569534647558) box36653_2_gram192 box36653_2_gram219
private theorem box36653_2_gram191_checked : box36653_2_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram177_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram191_run box36653_2_gram191_left_eq box36653_2_gram191_right_eq box36653_2_gram192_checked box36653_2_gram219_checked

def box36653_2_gram177 : Tree 11 := .split 0 0x0 0 5 (143861397634743) box36653_2_gram178 box36653_2_gram191
theorem box36653_2_gram177_checked : box36653_2_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram103_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram177_run box36653_2_gram177_left_eq box36653_2_gram177_right_eq box36653_2_gram178_checked box36653_2_gram191_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
