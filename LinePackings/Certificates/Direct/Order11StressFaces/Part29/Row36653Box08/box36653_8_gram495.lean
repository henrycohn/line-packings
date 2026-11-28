module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_8_gram495_run : box36653_8_gram449_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram449_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram449_right

private def box36653_8_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram449_right 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram495_left : Option (Grid 11) := box36653_8_gram495_leftRows.map Grid.ofRows
private theorem box36653_8_gram495_left_eq : splitChild? row36653Orientation.signs box36653_8_gram449_right 0 0 0 5 (172840822932959) false = box36653_8_gram495_left := by decide +kernel

private def box36653_8_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram449_right 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram495_right : Option (Grid 11) := box36653_8_gram495_rightRows.map Grid.ofRows
private theorem box36653_8_gram495_right_eq : splitChild? row36653Orientation.signs box36653_8_gram449_right 0 0 0 5 (172840822932959) true = box36653_8_gram495_right := by decide +kernel

private def box36653_8_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram495_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_8_gram496_run0 : Option (Grid 11) := box36653_8_gram496_run0Rows.map Grid.ofRows
private theorem box36653_8_gram496_run0_eq : (box36653_8_gram495_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_8_gram496_run0 := by decide +kernel

private theorem box36653_8_gram496_run : box36653_8_gram495_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_8_gram496_run0 :=
  box36653_8_gram496_run0_eq

private def box36653_8_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram496_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram496_left : Option (Grid 11) := box36653_8_gram496_leftRows.map Grid.ofRows
private theorem box36653_8_gram496_left_eq : splitChild? row36653Orientation.signs box36653_8_gram496_run0 0 0 0 8 (122349429750258) false = box36653_8_gram496_left := by decide +kernel

private def box36653_8_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram496_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram496_right : Option (Grid 11) := box36653_8_gram496_rightRows.map Grid.ofRows
private theorem box36653_8_gram496_right_eq : splitChild? row36653Orientation.signs box36653_8_gram496_run0 0 0 0 8 (122349429750258) true = box36653_8_gram496_right := by decide +kernel

private def box36653_8_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram496_left.bind (run row36653Orientation.signs 8 0xa0834051a340a05254a143805310a285a18540515480318082508150))).map Grid.toRows)
private def box36653_8_gram497_run0 : Option (Grid 11) := box36653_8_gram497_run0Rows.map Grid.ofRows
private theorem box36653_8_gram497_run0_eq : (box36653_8_gram496_left.bind (run row36653Orientation.signs 8 0xa0834051a340a05254a143805310a285a18540515480318082508150)) = box36653_8_gram497_run0 := by decide +kernel

private def box36653_8_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram497_run0.bind (run row36653Orientation.signs 6 0xa0834051a340a05254a14380))).map Grid.toRows)
private def box36653_8_gram497_run8 : Option (Grid 11) := box36653_8_gram497_run8Rows.map Grid.ofRows
private theorem box36653_8_gram497_run8_eq : (box36653_8_gram497_run0.bind (run row36653Orientation.signs 6 0xa0834051a340a05254a14380)) = box36653_8_gram497_run8 := by decide +kernel

private theorem box36653_8_gram497_run : box36653_8_gram496_left.bind (run row36653Orientation.signs 14 0xa0834051a340a05254a143805310a285a18540515480318082508150) = box36653_8_gram497_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa0834051a340a05254a143805310a285a18540515480318082508150 box36653_8_gram497_run0_eq (box36653_8_gram497_run8_eq)

private def box36653_8_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram497_run8 0 0 5 8 (-21366643384857) false).map Grid.toRows)
private def box36653_8_gram497_left : Option (Grid 11) := box36653_8_gram497_leftRows.map Grid.ofRows
private theorem box36653_8_gram497_left_eq : splitChild? row36653Orientation.signs box36653_8_gram497_run8 0 0 5 8 (-21366643384857) false = box36653_8_gram497_left := by decide +kernel

private def box36653_8_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram497_run8 0 0 5 8 (-21366643384857) true).map Grid.toRows)
private def box36653_8_gram497_right : Option (Grid 11) := box36653_8_gram497_rightRows.map Grid.ofRows
private theorem box36653_8_gram497_right_eq : splitChild? row36653Orientation.signs box36653_8_gram497_run8 0 0 5 8 (-21366643384857) true = box36653_8_gram497_right := by decide +kernel

private def box36653_8_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram497_left.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a18550835463658253808250815053a85083a34053a84051a3404385a05254a153a8a285a18553808250))).map Grid.toRows)
private def box36653_8_gram498_run0 : Option (Grid 11) := box36653_8_gram498_run0Rows.map Grid.ofRows
private theorem box36653_8_gram498_run0_eq : (box36653_8_gram497_left.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a18550835463658253808250815053a85083a34053a84051a3404385a05254a153a8a285a18553808250)) = box36653_8_gram498_run0 := by decide +kernel

private def box36653_8_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run0.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a18550835463658253808250815053a85083a34053a84051a340))).map Grid.toRows)
private def box36653_8_gram498_run8 : Option (Grid 11) := box36653_8_gram498_run8Rows.map Grid.ofRows
private theorem box36653_8_gram498_run8_eq : (box36653_8_gram498_run0.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a18550835463658253808250815053a85083a34053a84051a340)) = box36653_8_gram498_run8 := by decide +kernel

private def box36653_8_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run8.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a1855083546365825380))).map Grid.toRows)
private def box36653_8_gram498_run16 : Option (Grid 11) := box36653_8_gram498_run16Rows.map Grid.ofRows
private theorem box36653_8_gram498_run16_eq : (box36653_8_gram498_run8.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a1855083546365825380)) = box36653_8_gram498_run16 := by decide +kernel

private def box36653_8_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run16.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a140515380))).map Grid.toRows)
private def box36653_8_gram498_run24 : Option (Grid 11) := box36653_8_gram498_run24Rows.map Grid.ofRows
private theorem box36653_8_gram498_run24_eq : (box36653_8_gram498_run16.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a140515380)) = box36653_8_gram498_run24 := by decide +kernel

private def box36653_8_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run24.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a85083546365434051))).map Grid.toRows)
private def box36653_8_gram498_run32 : Option (Grid 11) := box36653_8_gram498_run32Rows.map Grid.ofRows
private theorem box36653_8_gram498_run32_eq : (box36653_8_gram498_run24.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a85083546365434051)) = box36653_8_gram498_run32 := by decide +kernel

private def box36653_8_gram498_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run32.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a083508354636543658260524051))).map Grid.toRows)
private def box36653_8_gram498_run40 : Option (Grid 11) := box36653_8_gram498_run40Rows.map Grid.ofRows
private theorem box36653_8_gram498_run40_eq : (box36653_8_gram498_run32.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a083508354636543658260524051)) = box36653_8_gram498_run40 := by decide +kernel

private def box36653_8_gram498_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run40.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a340))).map Grid.toRows)
private def box36653_8_gram498_run48 : Option (Grid 11) := box36653_8_gram498_run48Rows.map Grid.ofRows
private theorem box36653_8_gram498_run48_eq : (box36653_8_gram498_run40.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a340)) = box36653_8_gram498_run48 := by decide +kernel

private def box36653_8_gram498_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run48.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a842866184508340636043605240515431))).map Grid.toRows)
private def box36653_8_gram498_run56 : Option (Grid 11) := box36653_8_gram498_run56Rows.map Grid.ofRows
private theorem box36653_8_gram498_run56_eq : (box36653_8_gram498_run48.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a842866184508340636043605240515431)) = box36653_8_gram498_run56 := by decide +kernel

private def box36653_8_gram498_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run56.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a8))).map Grid.toRows)
private def box36653_8_gram498_run64 : Option (Grid 11) := box36653_8_gram498_run64Rows.map Grid.ofRows
private theorem box36653_8_gram498_run64_eq : (box36653_8_gram498_run56.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a8)) = box36653_8_gram498_run64 := by decide +kernel

private def box36653_8_gram498_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run64.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180))).map Grid.toRows)
private def box36653_8_gram498_run72 : Option (Grid 11) := box36653_8_gram498_run72Rows.map Grid.ofRows
private theorem box36653_8_gram498_run72_eq : (box36653_8_gram498_run64.bind (run row36653Orientation.signs 8 0x604360525042653240323261405165315431632143803180)) = box36653_8_gram498_run72 := by decide +kernel

private def box36653_8_gram498_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram498_run72.bind (run row36653Orientation.signs 4 0x6043605250426532))).map Grid.toRows)
private def box36653_8_gram498_run80 : Option (Grid 11) := box36653_8_gram498_run80Rows.map Grid.ofRows
private theorem box36653_8_gram498_run80_eq : (box36653_8_gram498_run72.bind (run row36653Orientation.signs 4 0x6043605250426532)) = box36653_8_gram498_run80 := by decide +kernel

private theorem box36653_8_gram498_run : box36653_8_gram497_left.bind (run row36653Orientation.signs 84 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a18550835463658253808250815053a85083a34053a84051a3404385a05254a153a8a285a18553808250) = box36653_8_gram498_run80 :=
  run_from_eq row36653Orientation.signs 8 76 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a18550835463658253808250815053a85083a34053a84051a3404385a05254a153a8a285a18553808250 box36653_8_gram498_run0_eq (run_from_eq row36653Orientation.signs 8 68 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a18550835463658253808250815053a85083a34053a84051a340 box36653_8_gram498_run8_eq (run_from_eq row36653Orientation.signs 8 60 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a1855083546365825380 box36653_8_gram498_run16_eq (run_from_eq row36653Orientation.signs 8 52 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a140515380 box36653_8_gram498_run24_eq (run_from_eq row36653Orientation.signs 8 44 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a85083546365434051 box36653_8_gram498_run32_eq (run_from_eq row36653Orientation.signs 8 36 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a083508354636543658260524051 box36653_8_gram498_run40_eq (run_from_eq row36653Orientation.signs 8 28 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a340 box36653_8_gram498_run48_eq (run_from_eq row36653Orientation.signs 8 20 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a842866184508340636043605240515431 box36653_8_gram498_run56_eq (run_from_eq row36653Orientation.signs 8 12 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a8 box36653_8_gram498_run64_eq (run_from_eq row36653Orientation.signs 8 4 0x604360525042653240323261405165315431632143803180 box36653_8_gram498_run72_eq (box36653_8_gram498_run80_eq))))))))))

def box36653_8_gram498 : Tree 11 := .close 84 0x604360525042653240323261405165315431632143803180316081502150324054206120421053a84286618450834063604360524051543164a0538043803180825081502150a34053a8a08350835463654365826052405143808250a34053a850835463654340514380a34054636582a05254a14051538082504385a285a18550835463658253808250815053a85083a34053a84051a3404385a05254a153a8a285a18553808250
private theorem box36653_8_gram498_checked : box36653_8_gram498.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram497_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram498_run (by decide +kernel)

private def box36653_8_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram497_right.bind (run row36653Orientation.signs 8 0x63213240618432644263216361436432423143803240428643856184645365824251405154805380318082508150))).map Grid.toRows)
private def box36653_8_gram499_run0 : Option (Grid 11) := box36653_8_gram499_run0Rows.map Grid.ofRows
private theorem box36653_8_gram499_run0_eq : (box36653_8_gram497_right.bind (run row36653Orientation.signs 8 0x63213240618432644263216361436432423143803240428643856184645365824251405154805380318082508150)) = box36653_8_gram499_run0 := by decide +kernel

private def box36653_8_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram499_run0.bind (run row36653Orientation.signs 8 0x632132406184326442632163614364324231438032404286438561846453))).map Grid.toRows)
private def box36653_8_gram499_run8 : Option (Grid 11) := box36653_8_gram499_run8Rows.map Grid.ofRows
private theorem box36653_8_gram499_run8_eq : (box36653_8_gram499_run0.bind (run row36653Orientation.signs 8 0x632132406184326442632163614364324231438032404286438561846453)) = box36653_8_gram499_run8 := by decide +kernel

private def box36653_8_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram499_run8.bind (run row36653Orientation.signs 7 0x6321324061843264426321636143))).map Grid.toRows)
private def box36653_8_gram499_run16 : Option (Grid 11) := box36653_8_gram499_run16Rows.map Grid.ofRows
private theorem box36653_8_gram499_run16_eq : (box36653_8_gram499_run8.bind (run row36653Orientation.signs 7 0x6321324061843264426321636143)) = box36653_8_gram499_run16 := by decide +kernel

private theorem box36653_8_gram499_run : box36653_8_gram497_right.bind (run row36653Orientation.signs 23 0x63213240618432644263216361436432423143803240428643856184645365824251405154805380318082508150) = box36653_8_gram499_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x63213240618432644263216361436432423143803240428643856184645365824251405154805380318082508150 box36653_8_gram499_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x632132406184326442632163614364324231438032404286438561846453 box36653_8_gram499_run8_eq (box36653_8_gram499_run16_eq))

def box36653_8_gram499 : Tree 11 := .close 23 0x63213240618432644263216361436432423143803240428643856184645365824251405154805380318082508150
private theorem box36653_8_gram499_checked : box36653_8_gram499.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram497_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram499_run (by decide +kernel)

def box36653_8_gram497 : Tree 11 := .split 14 0xa0834051a340a05254a143805310a285a18540515480318082508150 5 8 (-21366643384857) box36653_8_gram498 box36653_8_gram499
private theorem box36653_8_gram497_checked : box36653_8_gram497.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram496_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram497_run box36653_8_gram497_left_eq box36653_8_gram497_right_eq box36653_8_gram498_checked box36653_8_gram499_checked

private def box36653_8_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram496_right.bind (run row36653Orientation.signs 8 0x54104210a3844051438054105320321040833180))).map Grid.toRows)
private def box36653_8_gram500_run0 : Option (Grid 11) := box36653_8_gram500_run0Rows.map Grid.ofRows
private theorem box36653_8_gram500_run0_eq : (box36653_8_gram496_right.bind (run row36653Orientation.signs 8 0x54104210a3844051438054105320321040833180)) = box36653_8_gram500_run0 := by decide +kernel

private def box36653_8_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram500_run0.bind (run row36653Orientation.signs 2 0x54104210))).map Grid.toRows)
private def box36653_8_gram500_run8 : Option (Grid 11) := box36653_8_gram500_run8Rows.map Grid.ofRows
private theorem box36653_8_gram500_run8_eq : (box36653_8_gram500_run0.bind (run row36653Orientation.signs 2 0x54104210)) = box36653_8_gram500_run8 := by decide +kernel

private theorem box36653_8_gram500_run : box36653_8_gram496_right.bind (run row36653Orientation.signs 10 0x54104210a3844051438054105320321040833180) = box36653_8_gram500_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x54104210a3844051438054105320321040833180 box36653_8_gram500_run0_eq (box36653_8_gram500_run8_eq)

private def box36653_8_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram500_run8 0 0 5 8 (-21366643384857) false).map Grid.toRows)
private def box36653_8_gram500_left : Option (Grid 11) := box36653_8_gram500_leftRows.map Grid.ofRows
private theorem box36653_8_gram500_left_eq : splitChild? row36653Orientation.signs box36653_8_gram500_run8 0 0 5 8 (-21366643384857) false = box36653_8_gram500_left := by decide +kernel

private def box36653_8_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram500_run8 0 0 5 8 (-21366643384857) true).map Grid.toRows)
private def box36653_8_gram500_right : Option (Grid 11) := box36653_8_gram500_rightRows.map Grid.ofRows
private theorem box36653_8_gram500_right_eq : splitChild? row36653Orientation.signs box36653_8_gram500_run8 0 0 5 8 (-21366643384857) true = box36653_8_gram500_right := by decide +kernel

private def box36653_8_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram500_left.bind (run row36653Orientation.signs 5 0x53a8a384438553a85380))).map Grid.toRows)
private def box36653_8_gram501_run0 : Option (Grid 11) := box36653_8_gram501_run0Rows.map Grid.ofRows
private theorem box36653_8_gram501_run0_eq : (box36653_8_gram500_left.bind (run row36653Orientation.signs 5 0x53a8a384438553a85380)) = box36653_8_gram501_run0 := by decide +kernel

private theorem box36653_8_gram501_run : box36653_8_gram500_left.bind (run row36653Orientation.signs 5 0x53a8a384438553a85380) = box36653_8_gram501_run0 :=
  box36653_8_gram501_run0_eq

private def box36653_8_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram501_run0 0 0 0 8 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram501_left : Option (Grid 11) := box36653_8_gram501_leftRows.map Grid.ofRows
private theorem box36653_8_gram501_left_eq : splitChild? row36653Orientation.signs box36653_8_gram501_run0 0 0 0 8 (134972278045933) false = box36653_8_gram501_left := by decide +kernel

private def box36653_8_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram501_run0 0 0 0 8 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram501_right : Option (Grid 11) := box36653_8_gram501_rightRows.map Grid.ofRows
private theorem box36653_8_gram501_right_eq : splitChild? row36653Orientation.signs box36653_8_gram501_run0 0 0 0 8 (134972278045933) true = box36653_8_gram501_right := by decide +kernel

private def box36653_8_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram501_left.bind (run row36653Orientation.signs 8 0x105450835463406365828562605282415431423182502150324053a84286648543856584a3545083645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_8_gram502_run0 : Option (Grid 11) := box36653_8_gram502_run0Rows.map Grid.ofRows
private theorem box36653_8_gram502_run0_eq : (box36653_8_gram501_left.bind (run row36653Orientation.signs 8 0x105450835463406365828562605282415431423182502150324053a84286648543856584a3545083645365824081543153804380318082508150)) = box36653_8_gram502_run0 := by decide +kernel

private def box36653_8_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram502_run0.bind (run row36653Orientation.signs 8 0x105450835463406365828562605282415431423182502150324053a84286648543856584a35450836453))).map Grid.toRows)
private def box36653_8_gram502_run8 : Option (Grid 11) := box36653_8_gram502_run8Rows.map Grid.ofRows
private theorem box36653_8_gram502_run8_eq : (box36653_8_gram502_run0.bind (run row36653Orientation.signs 8 0x105450835463406365828562605282415431423182502150324053a84286648543856584a35450836453)) = box36653_8_gram502_run8 := by decide +kernel

private def box36653_8_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram502_run8.bind (run row36653Orientation.signs 8 0x1054508354634063658285626052824154314231825021503240))).map Grid.toRows)
private def box36653_8_gram502_run16 : Option (Grid 11) := box36653_8_gram502_run16Rows.map Grid.ofRows
private theorem box36653_8_gram502_run16_eq : (box36653_8_gram502_run8.bind (run row36653Orientation.signs 8 0x1054508354634063658285626052824154314231825021503240)) = box36653_8_gram502_run16 := by decide +kernel

private def box36653_8_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram502_run16.bind (run row36653Orientation.signs 5 0x10545083546340636582))).map Grid.toRows)
private def box36653_8_gram502_run24 : Option (Grid 11) := box36653_8_gram502_run24Rows.map Grid.ofRows
private theorem box36653_8_gram502_run24_eq : (box36653_8_gram502_run16.bind (run row36653Orientation.signs 5 0x10545083546340636582)) = box36653_8_gram502_run24 := by decide +kernel

private theorem box36653_8_gram502_run : box36653_8_gram501_left.bind (run row36653Orientation.signs 29 0x105450835463406365828562605282415431423182502150324053a84286648543856584a3545083645365824081543153804380318082508150) = box36653_8_gram502_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x105450835463406365828562605282415431423182502150324053a84286648543856584a3545083645365824081543153804380318082508150 box36653_8_gram502_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x105450835463406365828562605282415431423182502150324053a84286648543856584a35450836453 box36653_8_gram502_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x1054508354634063658285626052824154314231825021503240 box36653_8_gram502_run16_eq (box36653_8_gram502_run24_eq)))

def box36653_8_gram502 : Tree 11 := .close 29 0x105450835463406365828562605282415431423182502150324053a84286648543856584a3545083645365824081543153804380318082508150
private theorem box36653_8_gram502_checked : box36653_8_gram502.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram501_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram502_run (by decide +kernel)

private def box36653_8_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram501_right.bind (run row36653Orientation.signs 8 0x40864063605240856584645365825431318082508150))).map Grid.toRows)
private def box36653_8_gram503_run0 : Option (Grid 11) := box36653_8_gram503_run0Rows.map Grid.ofRows
private theorem box36653_8_gram503_run0_eq : (box36653_8_gram501_right.bind (run row36653Orientation.signs 8 0x40864063605240856584645365825431318082508150)) = box36653_8_gram503_run0 := by decide +kernel

private def box36653_8_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram503_run0.bind (run row36653Orientation.signs 3 0x408640636052))).map Grid.toRows)
private def box36653_8_gram503_run8 : Option (Grid 11) := box36653_8_gram503_run8Rows.map Grid.ofRows
private theorem box36653_8_gram503_run8_eq : (box36653_8_gram503_run0.bind (run row36653Orientation.signs 3 0x408640636052)) = box36653_8_gram503_run8 := by decide +kernel

private theorem box36653_8_gram503_run : box36653_8_gram501_right.bind (run row36653Orientation.signs 11 0x40864063605240856584645365825431318082508150) = box36653_8_gram503_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40864063605240856584645365825431318082508150 box36653_8_gram503_run0_eq (box36653_8_gram503_run8_eq)

def box36653_8_gram503 : Tree 11 := .close 11 0x40864063605240856584645365825431318082508150
private theorem box36653_8_gram503_checked : box36653_8_gram503.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram501_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram503_run (by decide +kernel)

def box36653_8_gram501 : Tree 11 := .split 5 0x53a8a384438553a85380 0 8 (134972278045933) box36653_8_gram502 box36653_8_gram503
private theorem box36653_8_gram501_checked : box36653_8_gram501.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram500_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram501_run box36653_8_gram501_left_eq box36653_8_gram501_right_eq box36653_8_gram502_checked box36653_8_gram503_checked

private def box36653_8_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram500_right.bind (run row36653Orientation.signs 8 0x54205410428664856453654340514380541054a853a86582405154808250))).map Grid.toRows)
private def box36653_8_gram504_run0 : Option (Grid 11) := box36653_8_gram504_run0Rows.map Grid.ofRows
private theorem box36653_8_gram504_run0_eq : (box36653_8_gram500_right.bind (run row36653Orientation.signs 8 0x54205410428664856453654340514380541054a853a86582405154808250)) = box36653_8_gram504_run0 := by decide +kernel

private def box36653_8_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram504_run0.bind (run row36653Orientation.signs 7 0x5420541042866485645365434051))).map Grid.toRows)
private def box36653_8_gram504_run8 : Option (Grid 11) := box36653_8_gram504_run8Rows.map Grid.ofRows
private theorem box36653_8_gram504_run8_eq : (box36653_8_gram504_run0.bind (run row36653Orientation.signs 7 0x5420541042866485645365434051)) = box36653_8_gram504_run8 := by decide +kernel

private theorem box36653_8_gram504_run : box36653_8_gram500_right.bind (run row36653Orientation.signs 15 0x54205410428664856453654340514380541054a853a86582405154808250) = box36653_8_gram504_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x54205410428664856453654340514380541054a853a86582405154808250 box36653_8_gram504_run0_eq (box36653_8_gram504_run8_eq)

def box36653_8_gram504 : Tree 11 := .close 15 0x54205410428664856453654340514380541054a853a86582405154808250
private theorem box36653_8_gram504_checked : box36653_8_gram504.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram500_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram504_run (by decide +kernel)

def box36653_8_gram500 : Tree 11 := .split 10 0x54104210a3844051438054105320321040833180 5 8 (-21366643384857) box36653_8_gram501 box36653_8_gram504
private theorem box36653_8_gram500_checked : box36653_8_gram500.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram496_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram500_run box36653_8_gram500_left_eq box36653_8_gram500_right_eq box36653_8_gram501_checked box36653_8_gram504_checked

def box36653_8_gram496 : Tree 11 := .split 2 0x40512150 0 8 (122349429750258) box36653_8_gram497 box36653_8_gram500
private theorem box36653_8_gram496_checked : box36653_8_gram496.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram495_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram496_run box36653_8_gram496_left_eq box36653_8_gram496_right_eq box36653_8_gram497_checked box36653_8_gram500_checked

private def box36653_8_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram495_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram505_run0 : Option (Grid 11) := box36653_8_gram505_run0Rows.map Grid.ofRows
private theorem box36653_8_gram505_run0_eq : (box36653_8_gram495_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram505_run0 := by decide +kernel

private theorem box36653_8_gram505_run : box36653_8_gram495_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram505_run0 :=
  box36653_8_gram505_run0_eq

private def box36653_8_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram505_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram505_left : Option (Grid 11) := box36653_8_gram505_leftRows.map Grid.ofRows
private theorem box36653_8_gram505_left_eq : splitChild? row36653Orientation.signs box36653_8_gram505_run0 0 0 0 8 (122349429750258) false = box36653_8_gram505_left := by decide +kernel

private def box36653_8_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram505_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram505_right : Option (Grid 11) := box36653_8_gram505_rightRows.map Grid.ofRows
private theorem box36653_8_gram505_right_eq : splitChild? row36653Orientation.signs box36653_8_gram505_run0 0 0 0 8 (122349429750258) true = box36653_8_gram505_right := by decide +kernel

private def box36653_8_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram505_left.bind (run row36653Orientation.signs 4 0x5310438031808150))).map Grid.toRows)
private def box36653_8_gram506_run0 : Option (Grid 11) := box36653_8_gram506_run0Rows.map Grid.ofRows
private theorem box36653_8_gram506_run0_eq : (box36653_8_gram505_left.bind (run row36653Orientation.signs 4 0x5310438031808150)) = box36653_8_gram506_run0 := by decide +kernel

private theorem box36653_8_gram506_run : box36653_8_gram505_left.bind (run row36653Orientation.signs 4 0x5310438031808150) = box36653_8_gram506_run0 :=
  box36653_8_gram506_run0_eq

private def box36653_8_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram506_run0 0 0 5 8 (-21366643384857) false).map Grid.toRows)
private def box36653_8_gram506_left : Option (Grid 11) := box36653_8_gram506_leftRows.map Grid.ofRows
private theorem box36653_8_gram506_left_eq : splitChild? row36653Orientation.signs box36653_8_gram506_run0 0 0 5 8 (-21366643384857) false = box36653_8_gram506_left := by decide +kernel

private def box36653_8_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram506_run0 0 0 5 8 (-21366643384857) true).map Grid.toRows)
private def box36653_8_gram506_right : Option (Grid 11) := box36653_8_gram506_rightRows.map Grid.ofRows
private theorem box36653_8_gram506_right_eq : splitChild? row36653Orientation.signs box36653_8_gram506_run0 0 0 5 8 (-21366643384857) true = box36653_8_gram506_right := by decide +kernel

private def box36653_8_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram506_left.bind (run row36653Orientation.signs 7 0x53a8a38443804210405154a1a185))).map Grid.toRows)
private def box36653_8_gram507_run0 : Option (Grid 11) := box36653_8_gram507_run0Rows.map Grid.ofRows
private theorem box36653_8_gram507_run0_eq : (box36653_8_gram506_left.bind (run row36653Orientation.signs 7 0x53a8a38443804210405154a1a185)) = box36653_8_gram507_run0 := by decide +kernel

private theorem box36653_8_gram507_run : box36653_8_gram506_left.bind (run row36653Orientation.signs 7 0x53a8a38443804210405154a1a185) = box36653_8_gram507_run0 :=
  box36653_8_gram507_run0_eq

private def box36653_8_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram507_run0 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram507_left : Option (Grid 11) := box36653_8_gram507_leftRows.map Grid.ofRows
private theorem box36653_8_gram507_left_eq : splitChild? row36653Orientation.signs box36653_8_gram507_run0 0 0 0 5 (185463671228634) false = box36653_8_gram507_left := by decide +kernel

private def box36653_8_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram507_run0 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram507_right : Option (Grid 11) := box36653_8_gram507_rightRows.map Grid.ofRows
private theorem box36653_8_gram507_right_eq : splitChild? row36653Orientation.signs box36653_8_gram507_run0 0 0 0 5 (185463671228634) true = box36653_8_gram507_right := by decide +kernel

private def box36653_8_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram507_left.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a285645365828241423143804286a18564536582408153803180825081502150))).map Grid.toRows)
private def box36653_8_gram508_run0 : Option (Grid 11) := box36653_8_gram508_run0Rows.map Grid.ofRows
private theorem box36653_8_gram508_run0_eq : (box36653_8_gram507_left.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a285645365828241423143804286a18564536582408153803180825081502150)) = box36653_8_gram508_run0 := by decide +kernel

private def box36653_8_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram508_run0.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a285645365828241423143804286a185))).map Grid.toRows)
private def box36653_8_gram508_run8 : Option (Grid 11) := box36653_8_gram508_run8Rows.map Grid.ofRows
private theorem box36653_8_gram508_run8_eq : (box36653_8_gram508_run0.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a285645365828241423143804286a185)) = box36653_8_gram508_run8 := by decide +kernel

private def box36653_8_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram508_run8.bind (run row36653Orientation.signs 5 0x21a4a152a142a2414286))).map Grid.toRows)
private def box36653_8_gram508_run16 : Option (Grid 11) := box36653_8_gram508_run16Rows.map Grid.ofRows
private theorem box36653_8_gram508_run16_eq : (box36653_8_gram508_run8.bind (run row36653Orientation.signs 5 0x21a4a152a142a2414286)) = box36653_8_gram508_run16 := by decide +kernel

private theorem box36653_8_gram508_run : box36653_8_gram507_left.bind (run row36653Orientation.signs 21 0x21a4a152a142a2414286a285645365828241423143804286a18564536582408153803180825081502150) = box36653_8_gram508_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x21a4a152a142a2414286a285645365828241423143804286a18564536582408153803180825081502150 box36653_8_gram508_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x21a4a152a142a2414286a285645365828241423143804286a185 box36653_8_gram508_run8_eq (box36653_8_gram508_run16_eq))

def box36653_8_gram508 : Tree 11 := .close 21 0x21a4a152a142a2414286a285645365828241423143804286a18564536582408153803180825081502150
private theorem box36653_8_gram508_checked : box36653_8_gram508.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram507_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram508_run (by decide +kernel)

private def box36653_8_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram507_right.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414286645354a142314380531042103210a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_8_gram509_run0 : Option (Grid 11) := box36653_8_gram509_run0Rows.map Grid.ofRows
private theorem box36653_8_gram509_run0_eq : (box36653_8_gram507_right.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414286645354a142314380531042103210a1856582408153803180825081502150)) = box36653_8_gram509_run0 := by decide +kernel

private def box36653_8_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram509_run0.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414286645354a142314380531042103210))).map Grid.toRows)
private def box36653_8_gram509_run8 : Option (Grid 11) := box36653_8_gram509_run8Rows.map Grid.ofRows
private theorem box36653_8_gram509_run8_eq : (box36653_8_gram509_run0.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414286645354a142314380531042103210)) = box36653_8_gram509_run8 := by decide +kernel

private def box36653_8_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram509_run8.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a285645365828241))).map Grid.toRows)
private def box36653_8_gram509_run16 : Option (Grid 11) := box36653_8_gram509_run16Rows.map Grid.ofRows
private theorem box36653_8_gram509_run16_eq : (box36653_8_gram509_run8.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a285645365828241)) = box36653_8_gram509_run16 := by decide +kernel

private def box36653_8_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram509_run16.bind (run row36653Orientation.signs 1 0x21a4))).map Grid.toRows)
private def box36653_8_gram509_run24 : Option (Grid 11) := box36653_8_gram509_run24Rows.map Grid.ofRows
private theorem box36653_8_gram509_run24_eq : (box36653_8_gram509_run16.bind (run row36653Orientation.signs 1 0x21a4)) = box36653_8_gram509_run24 := by decide +kernel

private theorem box36653_8_gram509_run : box36653_8_gram507_right.bind (run row36653Orientation.signs 25 0x21a4a152a142a2414286a2856453658282414286645354a142314380531042103210a1856582408153803180825081502150) = box36653_8_gram509_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x21a4a152a142a2414286a2856453658282414286645354a142314380531042103210a1856582408153803180825081502150 box36653_8_gram509_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x21a4a152a142a2414286a2856453658282414286645354a142314380531042103210 box36653_8_gram509_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x21a4a152a142a2414286a285645365828241 box36653_8_gram509_run16_eq (box36653_8_gram509_run24_eq)))

def box36653_8_gram509 : Tree 11 := .close 25 0x21a4a152a142a2414286a2856453658282414286645354a142314380531042103210a1856582408153803180825081502150
private theorem box36653_8_gram509_checked : box36653_8_gram509.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram507_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram509_run (by decide +kernel)

def box36653_8_gram507 : Tree 11 := .split 7 0x53a8a38443804210405154a1a185 0 5 (185463671228634) box36653_8_gram508 box36653_8_gram509
private theorem box36653_8_gram507_checked : box36653_8_gram507.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram506_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram507_run box36653_8_gram507_left_eq box36653_8_gram507_right_eq box36653_8_gram508_checked box36653_8_gram509_checked

private def box36653_8_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram506_right.bind (run row36653Orientation.signs 8 0x21545463426321636143436242314380324065206120421042864385618464536043658254a1405154a882a54385a1855380318082508150))).map Grid.toRows)
private def box36653_8_gram510_run0 : Option (Grid 11) := box36653_8_gram510_run0Rows.map Grid.ofRows
private theorem box36653_8_gram510_run0_eq : (box36653_8_gram506_right.bind (run row36653Orientation.signs 8 0x21545463426321636143436242314380324065206120421042864385618464536043658254a1405154a882a54385a1855380318082508150)) = box36653_8_gram510_run0 := by decide +kernel

private def box36653_8_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram510_run0.bind (run row36653Orientation.signs 8 0x21545463426321636143436242314380324065206120421042864385618464536043658254a14051))).map Grid.toRows)
private def box36653_8_gram510_run8 : Option (Grid 11) := box36653_8_gram510_run8Rows.map Grid.ofRows
private theorem box36653_8_gram510_run8_eq : (box36653_8_gram510_run0.bind (run row36653Orientation.signs 8 0x21545463426321636143436242314380324065206120421042864385618464536043658254a14051)) = box36653_8_gram510_run8 := by decide +kernel

private def box36653_8_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram510_run8.bind (run row36653Orientation.signs 8 0x215454634263216361434362423143803240652061204210))).map Grid.toRows)
private def box36653_8_gram510_run16 : Option (Grid 11) := box36653_8_gram510_run16Rows.map Grid.ofRows
private theorem box36653_8_gram510_run16_eq : (box36653_8_gram510_run8.bind (run row36653Orientation.signs 8 0x215454634263216361434362423143803240652061204210)) = box36653_8_gram510_run16 := by decide +kernel

private def box36653_8_gram510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram510_run16.bind (run row36653Orientation.signs 4 0x2154546342632163))).map Grid.toRows)
private def box36653_8_gram510_run24 : Option (Grid 11) := box36653_8_gram510_run24Rows.map Grid.ofRows
private theorem box36653_8_gram510_run24_eq : (box36653_8_gram510_run16.bind (run row36653Orientation.signs 4 0x2154546342632163)) = box36653_8_gram510_run24 := by decide +kernel

private theorem box36653_8_gram510_run : box36653_8_gram506_right.bind (run row36653Orientation.signs 28 0x21545463426321636143436242314380324065206120421042864385618464536043658254a1405154a882a54385a1855380318082508150) = box36653_8_gram510_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x21545463426321636143436242314380324065206120421042864385618464536043658254a1405154a882a54385a1855380318082508150 box36653_8_gram510_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x21545463426321636143436242314380324065206120421042864385618464536043658254a14051 box36653_8_gram510_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x215454634263216361434362423143803240652061204210 box36653_8_gram510_run16_eq (box36653_8_gram510_run24_eq)))

def box36653_8_gram510 : Tree 11 := .close 28 0x21545463426321636143436242314380324065206120421042864385618464536043658254a1405154a882a54385a1855380318082508150
private theorem box36653_8_gram510_checked : box36653_8_gram510.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram506_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram510_run (by decide +kernel)

def box36653_8_gram506 : Tree 11 := .split 4 0x5310438031808150 5 8 (-21366643384857) box36653_8_gram507 box36653_8_gram510
private theorem box36653_8_gram506_checked : box36653_8_gram506.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram505_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram506_run box36653_8_gram506_left_eq box36653_8_gram506_right_eq box36653_8_gram507_checked box36653_8_gram510_checked

private def box36653_8_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram505_right.bind (run row36653Orientation.signs 8 0xa38443804051532054104051321040833180))).map Grid.toRows)
private def box36653_8_gram511_run0 : Option (Grid 11) := box36653_8_gram511_run0Rows.map Grid.ofRows
private theorem box36653_8_gram511_run0_eq : (box36653_8_gram505_right.bind (run row36653Orientation.signs 8 0xa38443804051532054104051321040833180)) = box36653_8_gram511_run0 := by decide +kernel

private def box36653_8_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram511_run0.bind (run row36653Orientation.signs 1 0xa384))).map Grid.toRows)
private def box36653_8_gram511_run8 : Option (Grid 11) := box36653_8_gram511_run8Rows.map Grid.ofRows
private theorem box36653_8_gram511_run8_eq : (box36653_8_gram511_run0.bind (run row36653Orientation.signs 1 0xa384)) = box36653_8_gram511_run8 := by decide +kernel

private theorem box36653_8_gram511_run : box36653_8_gram505_right.bind (run row36653Orientation.signs 9 0xa38443804051532054104051321040833180) = box36653_8_gram511_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa38443804051532054104051321040833180 box36653_8_gram511_run0_eq (box36653_8_gram511_run8_eq)

private def box36653_8_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram511_run8 0 0 5 8 (-21366643384857) false).map Grid.toRows)
private def box36653_8_gram511_left : Option (Grid 11) := box36653_8_gram511_leftRows.map Grid.ofRows
private theorem box36653_8_gram511_left_eq : splitChild? row36653Orientation.signs box36653_8_gram511_run8 0 0 5 8 (-21366643384857) false = box36653_8_gram511_left := by decide +kernel

private def box36653_8_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram511_run8 0 0 5 8 (-21366643384857) true).map Grid.toRows)
private def box36653_8_gram511_right : Option (Grid 11) := box36653_8_gram511_rightRows.map Grid.ofRows
private theorem box36653_8_gram511_right_eq : splitChild? row36653Orientation.signs box36653_8_gram511_run8 0 0 5 8 (-21366643384857) true = box36653_8_gram511_right := by decide +kernel

private def box36653_8_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram511_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram512_run0 : Option (Grid 11) := box36653_8_gram512_run0Rows.map Grid.ofRows
private theorem box36653_8_gram512_run0_eq : (box36653_8_gram511_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram512_run0 := by decide +kernel

private theorem box36653_8_gram512_run : box36653_8_gram511_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram512_run0 :=
  box36653_8_gram512_run0_eq

private def box36653_8_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram512_run0 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram512_left : Option (Grid 11) := box36653_8_gram512_leftRows.map Grid.ofRows
private theorem box36653_8_gram512_left_eq : splitChild? row36653Orientation.signs box36653_8_gram512_run0 0 0 0 5 (185463671228634) false = box36653_8_gram512_left := by decide +kernel

private def box36653_8_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram512_run0 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram512_right : Option (Grid 11) := box36653_8_gram512_rightRows.map Grid.ofRows
private theorem box36653_8_gram512_right_eq : splitChild? row36653Orientation.signs box36653_8_gram512_run0 0 0 0 5 (185463671228634) true = box36653_8_gram512_right := by decide +kernel

private def box36653_8_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram512_left.bind (run row36653Orientation.signs 8 0x1065658461845463645365826052824154314231421053a842864385a354645365436582538031808250815021505410))).map Grid.toRows)
private def box36653_8_gram513_run0 : Option (Grid 11) := box36653_8_gram513_run0Rows.map Grid.ofRows
private theorem box36653_8_gram513_run0_eq : (box36653_8_gram512_left.bind (run row36653Orientation.signs 8 0x1065658461845463645365826052824154314231421053a842864385a354645365436582538031808250815021505410)) = box36653_8_gram513_run0 := by decide +kernel

private def box36653_8_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram513_run0.bind (run row36653Orientation.signs 8 0x1065658461845463645365826052824154314231421053a842864385a3546453))).map Grid.toRows)
private def box36653_8_gram513_run8 : Option (Grid 11) := box36653_8_gram513_run8Rows.map Grid.ofRows
private theorem box36653_8_gram513_run8_eq : (box36653_8_gram513_run0.bind (run row36653Orientation.signs 8 0x1065658461845463645365826052824154314231421053a842864385a3546453)) = box36653_8_gram513_run8 := by decide +kernel

private def box36653_8_gram513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram513_run8.bind (run row36653Orientation.signs 8 0x10656584618454636453658260528241))).map Grid.toRows)
private def box36653_8_gram513_run16 : Option (Grid 11) := box36653_8_gram513_run16Rows.map Grid.ofRows
private theorem box36653_8_gram513_run16_eq : (box36653_8_gram513_run8.bind (run row36653Orientation.signs 8 0x10656584618454636453658260528241)) = box36653_8_gram513_run16 := by decide +kernel

private theorem box36653_8_gram513_run : box36653_8_gram512_left.bind (run row36653Orientation.signs 24 0x1065658461845463645365826052824154314231421053a842864385a354645365436582538031808250815021505410) = box36653_8_gram513_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x1065658461845463645365826052824154314231421053a842864385a354645365436582538031808250815021505410 box36653_8_gram513_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x1065658461845463645365826052824154314231421053a842864385a3546453 box36653_8_gram513_run8_eq (box36653_8_gram513_run16_eq))

def box36653_8_gram513 : Tree 11 := .close 24 0x1065658461845463645365826052824154314231421053a842864385a354645365436582538031808250815021505410
private theorem box36653_8_gram513_checked : box36653_8_gram513.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram512_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram513_run (by decide +kernel)

private def box36653_8_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram512_right.bind (run row36653Orientation.signs 8 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453654360525431438081508130312053a8a3546543658240515380825021505410))).map Grid.toRows)
private def box36653_8_gram514_run0 : Option (Grid 11) := box36653_8_gram514_run0Rows.map Grid.ofRows
private theorem box36653_8_gram514_run0_eq : (box36653_8_gram512_right.bind (run row36653Orientation.signs 8 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453654360525431438081508130312053a8a3546543658240515380825021505410)) = box36653_8_gram514_run0 := by decide +kernel

private def box36653_8_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram514_run0.bind (run row36653Orientation.signs 8 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453654360525431438081508130312053a8))).map Grid.toRows)
private def box36653_8_gram514_run8 : Option (Grid 11) := box36653_8_gram514_run8Rows.map Grid.ofRows
private theorem box36653_8_gram514_run8_eq : (box36653_8_gram514_run0.bind (run row36653Orientation.signs 8 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453654360525431438081508130312053a8)) = box36653_8_gram514_run8 := by decide +kernel

private def box36653_8_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram514_run8.bind (run row36653Orientation.signs 8 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453))).map Grid.toRows)
private def box36653_8_gram514_run16 : Option (Grid 11) := box36653_8_gram514_run16Rows.map Grid.ofRows
private theorem box36653_8_gram514_run16_eq : (box36653_8_gram514_run8.bind (run row36653Orientation.signs 8 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453)) = box36653_8_gram514_run16 := by decide +kernel

private def box36653_8_gram514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram514_run16.bind (run row36653Orientation.signs 8 0x6341632143803260316061203120618440636052643132606520612043856584654360523261))).map Grid.toRows)
private def box36653_8_gram514_run24 : Option (Grid 11) := box36653_8_gram514_run24Rows.map Grid.ofRows
private theorem box36653_8_gram514_run24_eq : (box36653_8_gram514_run16.bind (run row36653Orientation.signs 8 0x6341632143803260316061203120618440636052643132606520612043856584654360523261)) = box36653_8_gram514_run24 := by decide +kernel

private def box36653_8_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram514_run24.bind (run row36653Orientation.signs 8 0x63416321438032603160612031206184406360526431))).map Grid.toRows)
private def box36653_8_gram514_run32 : Option (Grid 11) := box36653_8_gram514_run32Rows.map Grid.ofRows
private theorem box36653_8_gram514_run32_eq : (box36653_8_gram514_run24.bind (run row36653Orientation.signs 8 0x63416321438032603160612031206184406360526431)) = box36653_8_gram514_run32 := by decide +kernel

private def box36653_8_gram514_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram514_run32.bind (run row36653Orientation.signs 3 0x634163214380))).map Grid.toRows)
private def box36653_8_gram514_run40 : Option (Grid 11) := box36653_8_gram514_run40Rows.map Grid.ofRows
private theorem box36653_8_gram514_run40_eq : (box36653_8_gram514_run32.bind (run row36653Orientation.signs 3 0x634163214380)) = box36653_8_gram514_run40 := by decide +kernel

private theorem box36653_8_gram514_run : box36653_8_gram512_right.bind (run row36653Orientation.signs 43 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453654360525431438081508130312053a8a3546543658240515380825021505410) = box36653_8_gram514_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453654360525431438081508130312053a8a3546543658240515380825021505410 box36653_8_gram514_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453654360525431438081508130312053a8 box36653_8_gram514_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453 box36653_8_gram514_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x6341632143803260316061203120618440636052643132606520612043856584654360523261 box36653_8_gram514_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x63416321438032603160612031206184406360526431 box36653_8_gram514_run32_eq (box36653_8_gram514_run40_eq)))))

def box36653_8_gram514 : Tree 11 := .close 43 0x634163214380326031606120312061844063605264313260652061204385658465436052326164315431612053a843856184a3546453654360525431438081508130312053a8a3546543658240515380825021505410
private theorem box36653_8_gram514_checked : box36653_8_gram514.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram512_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram514_run (by decide +kernel)

def box36653_8_gram512 : Tree 11 := .split 1 0x53a8 0 5 (185463671228634) box36653_8_gram513 box36653_8_gram514
private theorem box36653_8_gram512_checked : box36653_8_gram512.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram511_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram512_run box36653_8_gram512_left_eq box36653_8_gram512_right_eq box36653_8_gram513_checked box36653_8_gram514_checked

private def box36653_8_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram511_right.bind (run row36653Orientation.signs 8 0x6540643065205410608460434051504154a843855380))).map Grid.toRows)
private def box36653_8_gram515_run0 : Option (Grid 11) := box36653_8_gram515_run0Rows.map Grid.ofRows
private theorem box36653_8_gram515_run0_eq : (box36653_8_gram511_right.bind (run row36653Orientation.signs 8 0x6540643065205410608460434051504154a843855380)) = box36653_8_gram515_run0 := by decide +kernel

private def box36653_8_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram515_run0.bind (run row36653Orientation.signs 3 0x654064306520))).map Grid.toRows)
private def box36653_8_gram515_run8 : Option (Grid 11) := box36653_8_gram515_run8Rows.map Grid.ofRows
private theorem box36653_8_gram515_run8_eq : (box36653_8_gram515_run0.bind (run row36653Orientation.signs 3 0x654064306520)) = box36653_8_gram515_run8 := by decide +kernel

private theorem box36653_8_gram515_run : box36653_8_gram511_right.bind (run row36653Orientation.signs 11 0x6540643065205410608460434051504154a843855380) = box36653_8_gram515_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6540643065205410608460434051504154a843855380 box36653_8_gram515_run0_eq (box36653_8_gram515_run8_eq)

def box36653_8_gram515 : Tree 11 := .close 11 0x6540643065205410608460434051504154a843855380
private theorem box36653_8_gram515_checked : box36653_8_gram515.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram511_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram515_run (by decide +kernel)

def box36653_8_gram511 : Tree 11 := .split 9 0xa38443804051532054104051321040833180 5 8 (-21366643384857) box36653_8_gram512 box36653_8_gram515
private theorem box36653_8_gram511_checked : box36653_8_gram511.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram505_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram511_run box36653_8_gram511_left_eq box36653_8_gram511_right_eq box36653_8_gram512_checked box36653_8_gram515_checked

def box36653_8_gram505 : Tree 11 := .split 1 0x2150 0 8 (122349429750258) box36653_8_gram506 box36653_8_gram511
private theorem box36653_8_gram505_checked : box36653_8_gram505.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram495_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram505_run box36653_8_gram505_left_eq box36653_8_gram505_right_eq box36653_8_gram506_checked box36653_8_gram511_checked

def box36653_8_gram495 : Tree 11 := .split 0 0x0 0 5 (172840822932959) box36653_8_gram496 box36653_8_gram505
theorem box36653_8_gram495_checked : box36653_8_gram495.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram449_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram495_run box36653_8_gram495_left_eq box36653_8_gram495_right_eq box36653_8_gram496_checked box36653_8_gram505_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
