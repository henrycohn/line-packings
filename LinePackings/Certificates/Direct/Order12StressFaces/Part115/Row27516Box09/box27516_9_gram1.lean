module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box09.Bounds

/-! # Gram checks for row 27516 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_9_gram1_run : box27516_9_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram0_left

private def box27516_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram0_left 0 0 1 9 (97682605788735) false).map Grid.toRows)
private def box27516_9_gram1_left : Option (Grid 12) := box27516_9_gram1_leftRows.map Grid.ofRows
private theorem box27516_9_gram1_left_eq : splitChild? row27516Orientation.signs box27516_9_gram0_left 0 0 1 9 (97682605788735) false = box27516_9_gram1_left := by decide +kernel

private def box27516_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram0_left 0 0 1 9 (97682605788735) true).map Grid.toRows)
private def box27516_9_gram1_right : Option (Grid 12) := box27516_9_gram1_rightRows.map Grid.ofRows
private theorem box27516_9_gram1_right_eq : splitChild? row27516Orientation.signs box27516_9_gram0_left 0 0 1 9 (97682605788735) true = box27516_9_gram1_right := by decide +kernel

private def box27516_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram1_left.bind (run row27516Orientation.signs 4 0x4031719443919641))).map Grid.toRows)
private def box27516_9_gram2_run0 : Option (Grid 12) := box27516_9_gram2_run0Rows.map Grid.ofRows
private theorem box27516_9_gram2_run0_eq : (box27516_9_gram1_left.bind (run row27516Orientation.signs 4 0x4031719443919641)) = box27516_9_gram2_run0 := by decide +kernel

private theorem box27516_9_gram2_run : box27516_9_gram1_left.bind (run row27516Orientation.signs 4 0x4031719443919641) = box27516_9_gram2_run0 :=
  box27516_9_gram2_run0_eq

private def box27516_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram2_run0 0 0 5 9 (-143642523921315) false).map Grid.toRows)
private def box27516_9_gram2_left : Option (Grid 12) := box27516_9_gram2_leftRows.map Grid.ofRows
private theorem box27516_9_gram2_left_eq : splitChild? row27516Orientation.signs box27516_9_gram2_run0 0 0 5 9 (-143642523921315) false = box27516_9_gram2_left := by decide +kernel

private def box27516_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram2_run0 0 0 5 9 (-143642523921315) true).map Grid.toRows)
private def box27516_9_gram2_right : Option (Grid 12) := box27516_9_gram2_rightRows.map Grid.ofRows
private theorem box27516_9_gram2_right_eq : splitChild? row27516Orientation.signs box27516_9_gram2_run0 0 0 5 9 (-143642523921315) true = box27516_9_gram2_right := by decide +kernel

private def box27516_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram2_left.bind (run row27516Orientation.signs 32 0x93a8a3b7b3a7b79696b5ba956574b76496547654735465b375a3a983b4537591549153917341764071409510a39891a5a195639491848493a98370627691504140319510a398439560949654a95354915091))).map Grid.toRows)
private def box27516_9_gram3_run0 : Option (Grid 12) := box27516_9_gram3_run0Rows.map Grid.ofRows
private theorem box27516_9_gram3_run0_eq : (box27516_9_gram2_left.bind (run row27516Orientation.signs 32 0x93a8a3b7b3a7b79696b5ba956574b76496547654735465b375a3a983b4537591549153917341764071409510a39891a5a195639491848493a98370627691504140319510a398439560949654a95354915091)) = box27516_9_gram3_run0 := by decide +kernel

private def box27516_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram3_run0.bind (run row27516Orientation.signs 9 0x93a8a3b7b3a7b79696b5ba956574b7649654))).map Grid.toRows)
private def box27516_9_gram3_run32 : Option (Grid 12) := box27516_9_gram3_run32Rows.map Grid.ofRows
private theorem box27516_9_gram3_run32_eq : (box27516_9_gram3_run0.bind (run row27516Orientation.signs 9 0x93a8a3b7b3a7b79696b5ba956574b7649654)) = box27516_9_gram3_run32 := by decide +kernel

private theorem box27516_9_gram3_run : box27516_9_gram2_left.bind (run row27516Orientation.signs 41 0x93a8a3b7b3a7b79696b5ba956574b76496547654735465b375a3a983b4537591549153917341764071409510a39891a5a195639491848493a98370627691504140319510a398439560949654a95354915091) = box27516_9_gram3_run32 :=
  run_from_eq row27516Orientation.signs 32 9 0x93a8a3b7b3a7b79696b5ba956574b76496547654735465b375a3a983b4537591549153917341764071409510a39891a5a195639491848493a98370627691504140319510a398439560949654a95354915091 box27516_9_gram3_run0_eq (box27516_9_gram3_run32_eq)

def box27516_9_gram3 : Tree 12 := .close 41 0x93a8a3b7b3a7b79696b5ba956574b76496547654735465b375a3a983b4537591549153917341764071409510a39891a5a195639491848493a98370627691504140319510a398439560949654a95354915091
private theorem box27516_9_gram3_checked : box27516_9_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram3_run (by decide +kernel)

private def box27516_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram2_right.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_9_gram4_run0 : Option (Grid 12) := box27516_9_gram4_run0Rows.map Grid.ofRows
private theorem box27516_9_gram4_run0_eq : (box27516_9_gram2_right.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_9_gram4_run0 := by decide +kernel

private theorem box27516_9_gram4_run : box27516_9_gram2_right.bind (run row27516Orientation.signs 1 0x65b9) = box27516_9_gram4_run0 :=
  box27516_9_gram4_run0_eq

private def box27516_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram4_run0 0 0 1 9 (75103387572506) false).map Grid.toRows)
private def box27516_9_gram4_left : Option (Grid 12) := box27516_9_gram4_leftRows.map Grid.ofRows
private theorem box27516_9_gram4_left_eq : splitChild? row27516Orientation.signs box27516_9_gram4_run0 0 0 1 9 (75103387572506) false = box27516_9_gram4_left := by decide +kernel

private def box27516_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram4_run0 0 0 1 9 (75103387572506) true).map Grid.toRows)
private def box27516_9_gram4_right : Option (Grid 12) := box27516_9_gram4_rightRows.map Grid.ofRows
private theorem box27516_9_gram4_right_eq : splitChild? row27516Orientation.signs box27516_9_gram4_run0 0 0 1 9 (75103387572506) true = box27516_9_gram4_right := by decide +kernel

private def box27516_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram4_left.bind (run row27516Orientation.signs 32 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b7537062769185615361826132618741964173414031862171902190974092306120321075a873a86394609465b3b7637563706276914391856192618261874196417190219092709740734092306120321073a863946094918465b38493706286917691439196414031719082702160612063946094918484934391809170918741964161208194719460949184849196419041))).map Grid.toRows)
private def box27516_9_gram5_run0 : Option (Grid 12) := box27516_9_gram5_run0Rows.map Grid.ofRows
private theorem box27516_9_gram5_run0_eq : (box27516_9_gram4_left.bind (run row27516Orientation.signs 32 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b7537062769185615361826132618741964173414031862171902190974092306120321075a873a86394609465b3b7637563706276914391856192618261874196417190219092709740734092306120321073a863946094918465b38493706286917691439196414031719082702160612063946094918484934391809170918741964161208194719460949184849196419041)) = box27516_9_gram5_run0 := by decide +kernel

private def box27516_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram5_run0.bind (run row27516Orientation.signs 32 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b7537062769185615361826132618741964173414031862171902190974092306120321075a873a86394609465b3b7637563706276914391856192618261874196417190219092709740734092306120321073a8))).map Grid.toRows)
private def box27516_9_gram5_run32 : Option (Grid 12) := box27516_9_gram5_run32Rows.map Grid.ofRows
private theorem box27516_9_gram5_run32_eq : (box27516_9_gram5_run0.bind (run row27516Orientation.signs 32 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b7537062769185615361826132618741964173414031862171902190974092306120321075a873a86394609465b3b7637563706276914391856192618261874196417190219092709740734092306120321073a8)) = box27516_9_gram5_run32 := by decide +kernel

private def box27516_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram5_run32.bind (run row27516Orientation.signs 32 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b753706276918561536182613261874196417341))).map Grid.toRows)
private def box27516_9_gram5_run64 : Option (Grid 12) := box27516_9_gram5_run64Rows.map Grid.ofRows
private theorem box27516_9_gram5_run64_eq : (box27516_9_gram5_run32.bind (run row27516Orientation.signs 32 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b753706276918561536182613261874196417341)) = box27516_9_gram5_run64 := by decide +kernel

private def box27516_9_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram5_run64.bind (run row27516Orientation.signs 12 0x5372526121306120321075a873a885a787a5609475b365b3))).map Grid.toRows)
private def box27516_9_gram5_run96 : Option (Grid 12) := box27516_9_gram5_run96Rows.map Grid.ofRows
private theorem box27516_9_gram5_run96_eq : (box27516_9_gram5_run64.bind (run row27516Orientation.signs 12 0x5372526121306120321075a873a885a787a5609475b365b3)) = box27516_9_gram5_run96 := by decide +kernel

private theorem box27516_9_gram5_run : box27516_9_gram4_left.bind (run row27516Orientation.signs 108 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b7537062769185615361826132618741964173414031862171902190974092306120321075a873a86394609465b3b7637563706276914391856192618261874196417190219092709740734092306120321073a863946094918465b38493706286917691439196414031719082702160612063946094918484934391809170918741964161208194719460949184849196419041) = box27516_9_gram5_run96 :=
  run_from_eq row27516Orientation.signs 32 76 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b7537062769185615361826132618741964173414031862171902190974092306120321075a873a86394609465b3b7637563706276914391856192618261874196417190219092709740734092306120321073a863946094918465b38493706286917691439196414031719082702160612063946094918484934391809170918741964161208194719460949184849196419041 box27516_9_gram5_run0_eq (run_from_eq row27516Orientation.signs 32 44 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b7537062769185615361826132618741964173414031862171902190974092306120321075a873a86394609465b3b7637563706276914391856192618261874196417190219092709740734092306120321073a8 box27516_9_gram5_run32_eq (run_from_eq row27516Orientation.signs 32 12 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b753706276918561536182613261874196417341 box27516_9_gram5_run64_eq (box27516_9_gram5_run96_eq)))

def box27516_9_gram5 : Tree 12 := .close 108 0x5372526121306120321075a873a885a787a5609475b365b3b763b753856153613261874196417341862163217190974021306120321075a873a885a7609475b365b3b763b7537062769185615361826132618741964173414031862171902190974092306120321075a873a86394609465b3b7637563706276914391856192618261874196417190219092709740734092306120321073a863946094918465b38493706286917691439196414031719082702160612063946094918484934391809170918741964161208194719460949184849196419041
private theorem box27516_9_gram5_checked : box27516_9_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram5_run (by decide +kernel)

private def box27516_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031))).map Grid.toRows)
private def box27516_9_gram6_run0 : Option (Grid 12) := box27516_9_gram6_run0Rows.map Grid.ofRows
private theorem box27516_9_gram6_run0_eq : (box27516_9_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031)) = box27516_9_gram6_run0 := by decide +kernel

private theorem box27516_9_gram6_run : box27516_9_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031) = box27516_9_gram6_run0 :=
  box27516_9_gram6_run0_eq

private def box27516_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram6_run0 0 0 5 9 (-124041071461575) false).map Grid.toRows)
private def box27516_9_gram6_left : Option (Grid 12) := box27516_9_gram6_leftRows.map Grid.ofRows
private theorem box27516_9_gram6_left_eq : splitChild? row27516Orientation.signs box27516_9_gram6_run0 0 0 5 9 (-124041071461575) false = box27516_9_gram6_left := by decide +kernel

private def box27516_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram6_run0 0 0 5 9 (-124041071461575) true).map Grid.toRows)
private def box27516_9_gram6_right : Option (Grid 12) := box27516_9_gram6_rightRows.map Grid.ofRows
private theorem box27516_9_gram6_right_eq : splitChild? row27516Orientation.signs box27516_9_gram6_run0 0 0 5 9 (-124041071461575) true = box27516_9_gram6_right := by decide +kernel

private def box27516_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram6_left.bind (run row27516Orientation.signs 18 0xa398a983706276917190a398a983706276917190a398b895b195609496548593a9535491))).map Grid.toRows)
private def box27516_9_gram7_run0 : Option (Grid 12) := box27516_9_gram7_run0Rows.map Grid.ofRows
private theorem box27516_9_gram7_run0_eq : (box27516_9_gram6_left.bind (run row27516Orientation.signs 18 0xa398a983706276917190a398a983706276917190a398b895b195609496548593a9535491)) = box27516_9_gram7_run0 := by decide +kernel

private theorem box27516_9_gram7_run : box27516_9_gram6_left.bind (run row27516Orientation.signs 18 0xa398a983706276917190a398a983706276917190a398b895b195609496548593a9535491) = box27516_9_gram7_run0 :=
  box27516_9_gram7_run0_eq

private def box27516_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram7_run0 0 0 1 9 (86392996680620) false).map Grid.toRows)
private def box27516_9_gram7_left : Option (Grid 12) := box27516_9_gram7_leftRows.map Grid.ofRows
private theorem box27516_9_gram7_left_eq : splitChild? row27516Orientation.signs box27516_9_gram7_run0 0 0 1 9 (86392996680620) false = box27516_9_gram7_left := by decide +kernel

private def box27516_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram7_run0 0 0 1 9 (86392996680620) true).map Grid.toRows)
private def box27516_9_gram7_right : Option (Grid 12) := box27516_9_gram7_rightRows.map Grid.ofRows
private theorem box27516_9_gram7_right_eq : splitChild? row27516Orientation.signs box27516_9_gram7_run0 0 0 1 9 (86392996680620) true = box27516_9_gram7_right := by decide +kernel

private def box27516_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram7_left.bind (run row27516Orientation.signs 32 0x906260919261964192316021219032709230321073baa39892b696b5ba956574617465b3b7a375a3a983ba73b7637062b261964173417190a9702160b7a873a8a398639460946174b764a98370627691b4818741964140317190a970a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190))).map Grid.toRows)
private def box27516_9_gram8_run0 : Option (Grid 12) := box27516_9_gram8_run0Rows.map Grid.ofRows
private theorem box27516_9_gram8_run0_eq : (box27516_9_gram7_left.bind (run row27516Orientation.signs 32 0x906260919261964192316021219032709230321073baa39892b696b5ba956574617465b3b7a375a3a983ba73b7637062b261964173417190a9702160b7a873a8a398639460946174b764a98370627691b4818741964140317190a970a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190)) = box27516_9_gram8_run0 := by decide +kernel

private def box27516_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram8_run0.bind (run row27516Orientation.signs 32 0x906260919261964192316021219032709230321073baa39892b696b5ba956574617465b3b7a375a3a983ba73b7637062b261964173417190a9702160b7a873a8))).map Grid.toRows)
private def box27516_9_gram8_run32 : Option (Grid 12) := box27516_9_gram8_run32Rows.map Grid.ofRows
private theorem box27516_9_gram8_run32_eq : (box27516_9_gram8_run0.bind (run row27516Orientation.signs 32 0x906260919261964192316021219032709230321073baa39892b696b5ba956574617465b3b7a375a3a983ba73b7637062b261964173417190a9702160b7a873a8)) = box27516_9_gram8_run32 := by decide +kernel

private theorem box27516_9_gram8_run : box27516_9_gram7_left.bind (run row27516Orientation.signs 64 0x906260919261964192316021219032709230321073baa39892b696b5ba956574617465b3b7a375a3a983ba73b7637062b261964173417190a9702160b7a873a8a398639460946174b764a98370627691b4818741964140317190a970a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190) = box27516_9_gram8_run32 :=
  run_from_eq row27516Orientation.signs 32 32 0x906260919261964192316021219032709230321073baa39892b696b5ba956574617465b3b7a375a3a983ba73b7637062b261964173417190a9702160b7a873a8a398639460946174b764a98370627691b4818741964140317190a970a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190 box27516_9_gram8_run0_eq (box27516_9_gram8_run32_eq)

def box27516_9_gram8 : Tree 12 := .close 64 0x906260919261964192316021219032709230321073baa39892b696b5ba956574617465b3b7a375a3a983ba73b7637062b261964173417190a9702160b7a873a8a398639460946174b764a98370627691b4818741964140317190a970a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190
private theorem box27516_9_gram8_checked : box27516_9_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram8_run (by decide +kernel)

private def box27516_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_9_gram9_run0 : Option (Grid 12) := box27516_9_gram9_run0Rows.map Grid.ofRows
private theorem box27516_9_gram9_run0_eq : (box27516_9_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_9_gram9_run0 := by decide +kernel

private theorem box27516_9_gram9_run : box27516_9_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_9_gram9_run0 :=
  box27516_9_gram9_run0_eq

def box27516_9_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_9_gram9_checked : box27516_9_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram9_run (by decide +kernel)

def box27516_9_gram7 : Tree 12 := .split 18 0xa398a983706276917190a398a983706276917190a398b895b195609496548593a9535491 1 9 (86392996680620) box27516_9_gram8 box27516_9_gram9
private theorem box27516_9_gram7_checked : box27516_9_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram7_run box27516_9_gram7_left_eq box27516_9_gram7_right_eq box27516_9_gram8_checked box27516_9_gram9_checked

private theorem box27516_9_gram10_run : box27516_9_gram6_right.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram6_right :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram6_right

private def box27516_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram6_right 0 0 1 9 (86392996680620) false).map Grid.toRows)
private def box27516_9_gram10_left : Option (Grid 12) := box27516_9_gram10_leftRows.map Grid.ofRows
private theorem box27516_9_gram10_left_eq : splitChild? row27516Orientation.signs box27516_9_gram6_right 0 0 1 9 (86392996680620) false = box27516_9_gram10_left := by decide +kernel

private def box27516_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram6_right 0 0 1 9 (86392996680620) true).map Grid.toRows)
private def box27516_9_gram10_right : Option (Grid 12) := box27516_9_gram10_rightRows.map Grid.ofRows
private theorem box27516_9_gram10_right_eq : splitChild? row27516Orientation.signs box27516_9_gram6_right 0 0 1 9 (86392996680620) true = box27516_9_gram10_right := by decide +kernel

private def box27516_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram10_left.bind (run row27516Orientation.signs 32 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a98370627691a970a47073a8a398ba9563946094a983a073874196417190a9709740a3986174a983a073706276917190a97073a8a3986094a054a9837062769187419641a4907190a970a39860946174a05470627691964173414031a4907190a970719460946174a0548193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_9_gram11_run0 : Option (Grid 12) := box27516_9_gram11_run0Rows.map Grid.ofRows
private theorem box27516_9_gram11_run0_eq : (box27516_9_gram10_left.bind (run row27516Orientation.signs 32 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a98370627691a970a47073a8a398ba9563946094a983a073874196417190a9709740a3986174a983a073706276917190a97073a8a3986094a054a9837062769187419641a4907190a970a39860946174a05470627691964173414031a4907190a970719460946174a0548193a0837062769154914391809150914091964190317190)) = box27516_9_gram11_run0 := by decide +kernel

private def box27516_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram11_run0.bind (run row27516Orientation.signs 32 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a98370627691a970a47073a8a398ba9563946094a983a073874196417190a9709740a3986174a983a073706276917190a97073a8a3986094a054a983706276918741))).map Grid.toRows)
private def box27516_9_gram11_run32 : Option (Grid 12) := box27516_9_gram11_run32Rows.map Grid.ofRows
private theorem box27516_9_gram11_run32_eq : (box27516_9_gram11_run0.bind (run row27516Orientation.signs 32 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a98370627691a970a47073a8a398ba9563946094a983a073874196417190a9709740a3986174a983a073706276917190a97073a8a3986094a054a983706276918741)) = box27516_9_gram11_run32 := by decide +kernel

private def box27516_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram11_run32.bind (run row27516Orientation.signs 14 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a983))).map Grid.toRows)
private def box27516_9_gram11_run64 : Option (Grid 12) := box27516_9_gram11_run64Rows.map Grid.ofRows
private theorem box27516_9_gram11_run64_eq : (box27516_9_gram11_run32.bind (run row27516Orientation.signs 14 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a983)) = box27516_9_gram11_run64 := by decide +kernel

private theorem box27516_9_gram11_run : box27516_9_gram10_left.bind (run row27516Orientation.signs 78 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a98370627691a970a47073a8a398ba9563946094a983a073874196417190a9709740a3986174a983a073706276917190a97073a8a3986094a054a9837062769187419641a4907190a970a39860946174a05470627691964173414031a4907190a970719460946174a0548193a0837062769154914391809150914091964190317190) = box27516_9_gram11_run64 :=
  run_from_eq row27516Orientation.signs 32 46 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a98370627691a970a47073a8a398ba9563946094a983a073874196417190a9709740a3986174a983a073706276917190a97073a8a3986094a054a9837062769187419641a4907190a970a39860946174a05470627691964173414031a4907190a970719460946174a0548193a0837062769154914391809150914091964190317190 box27516_9_gram11_run0_eq (run_from_eq row27516Orientation.signs 32 14 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a98370627691a970a47073a8a398ba9563946094a983a073874196417190a9709740a3986174a983a073706276917190a97073a8a3986094a054a983706276918741 box27516_9_gram11_run32_eq (box27516_9_gram11_run64_eq))

def box27516_9_gram11 : Tree 12 := .close 78 0xb3a6ba95a6b3a983a6737653734171909740a398a67465b375a3a98370627691a970a47073a8a398ba9563946094a983a073874196417190a9709740a3986174a983a073706276917190a97073a8a3986094a054a9837062769187419641a4907190a970a39860946174a05470627691964173414031a4907190a970719460946174a0548193a0837062769154914391809150914091964190317190
private theorem box27516_9_gram11_checked : box27516_9_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram11_run (by decide +kernel)

private def box27516_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram10_right.bind (run row27516Orientation.signs 32 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398a198b7a5ba956394609475a3a983706276918741964173417190a97021609740612075a873a8a3986094a98370627691874196417190a9709740a39860946174a9837062769196417190a9706120a3986094706276918591849140317190a970b1956094a0548193b093a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_9_gram12_run0 : Option (Grid 12) := box27516_9_gram12_run0Rows.map Grid.ofRows
private theorem box27516_9_gram12_run0_eq : (box27516_9_gram10_right.bind (run row27516Orientation.signs 32 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398a198b7a5ba956394609475a3a983706276918741964173417190a97021609740612075a873a8a3986094a98370627691874196417190a9709740a39860946174a9837062769196417190a9706120a3986094706276918591849140317190a970b1956094a0548193b093a0837062769154914391809150914091964190317190)) = box27516_9_gram12_run0 := by decide +kernel

private def box27516_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram12_run0.bind (run row27516Orientation.signs 32 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398a198b7a5ba956394609475a3a983706276918741964173417190a97021609740612075a873a8a3986094a98370627691874196417190a9709740a39860946174))).map Grid.toRows)
private def box27516_9_gram12_run32 : Option (Grid 12) := box27516_9_gram12_run32Rows.map Grid.ofRows
private theorem box27516_9_gram12_run32_eq : (box27516_9_gram12_run0.bind (run row27516Orientation.signs 32 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398a198b7a5ba956394609475a3a983706276918741964173417190a97021609740612075a873a8a3986094a98370627691874196417190a9709740a39860946174)) = box27516_9_gram12_run32 := by decide +kernel

private def box27516_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram12_run32.bind (run row27516Orientation.signs 32 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398))).map Grid.toRows)
private def box27516_9_gram12_run64 : Option (Grid 12) := box27516_9_gram12_run64Rows.map Grid.ofRows
private theorem box27516_9_gram12_run64_eq : (box27516_9_gram12_run32.bind (run row27516Orientation.signs 32 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398)) = box27516_9_gram12_run64 := by decide +kernel

private def box27516_9_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram12_run64.bind (run row27516Orientation.signs 9 0xb062b052b26152615061602121906120b210))).map Grid.toRows)
private def box27516_9_gram12_run96 : Option (Grid 12) := box27516_9_gram12_run96Rows.map Grid.ofRows
private theorem box27516_9_gram12_run96_eq : (box27516_9_gram12_run64.bind (run row27516Orientation.signs 9 0xb062b052b26152615061602121906120b210)) = box27516_9_gram12_run96 := by decide +kernel

private theorem box27516_9_gram12_run : box27516_9_gram10_right.bind (run row27516Orientation.signs 105 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398a198b7a5ba956394609475a3a983706276918741964173417190a97021609740612075a873a8a3986094a98370627691874196417190a9709740a39860946174a9837062769196417190a9706120a3986094706276918591849140317190a970b1956094a0548193b093a0837062769154914391809150914091964190317190) = box27516_9_gram12_run96 :=
  run_from_eq row27516Orientation.signs 32 73 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398a198b7a5ba956394609475a3a983706276918741964173417190a97021609740612075a873a8a3986094a98370627691874196417190a9709740a39860946174a9837062769196417190a9706120a3986094706276918591849140317190a970b1956094a0548193b093a0837062769154914391809150914091964190317190 box27516_9_gram12_run0_eq (run_from_eq row27516Orientation.signs 32 41 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398a198b7a5ba956394609475a3a983706276918741964173417190a97021609740612075a873a8a3986094a98370627691874196417190a9709740a39860946174 box27516_9_gram12_run32_eq (run_from_eq row27516Orientation.signs 32 9 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398 box27516_9_gram12_run64_eq (box27516_9_gram12_run96_eq)))

def box27516_9_gram12 : Tree 12 := .close 105 0xb062b052b26152615061602121906120b210521065b9b097509792b696b5b1a56094657475b365b3b7a375a3ba73b7637653b7627062b261964173416341719021909270974092306120321065b973a8a398a198b7a5ba956394609475a3a983706276918741964173417190a97021609740612075a873a8a3986094a98370627691874196417190a9709740a39860946174a9837062769196417190a9706120a3986094706276918591849140317190a970b1956094a0548193b093a0837062769154914391809150914091964190317190
private theorem box27516_9_gram12_checked : box27516_9_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram12_run (by decide +kernel)

def box27516_9_gram10 : Tree 12 := .split 0 0x0 1 9 (86392996680620) box27516_9_gram11 box27516_9_gram12
private theorem box27516_9_gram10_checked : box27516_9_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram10_run box27516_9_gram10_left_eq box27516_9_gram10_right_eq box27516_9_gram11_checked box27516_9_gram12_checked

def box27516_9_gram6 : Tree 12 := .split 5 0x70627691609496419031 5 9 (-124041071461575) box27516_9_gram7 box27516_9_gram10
private theorem box27516_9_gram6_checked : box27516_9_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram6_run box27516_9_gram6_left_eq box27516_9_gram6_right_eq box27516_9_gram7_checked box27516_9_gram10_checked

def box27516_9_gram4 : Tree 12 := .split 1 0x65b9 1 9 (75103387572506) box27516_9_gram5 box27516_9_gram6
private theorem box27516_9_gram4_checked : box27516_9_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram4_run box27516_9_gram4_left_eq box27516_9_gram4_right_eq box27516_9_gram5_checked box27516_9_gram6_checked

def box27516_9_gram2 : Tree 12 := .split 4 0x4031719443919641 5 9 (-143642523921315) box27516_9_gram3 box27516_9_gram4
private theorem box27516_9_gram2_checked : box27516_9_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram2_run box27516_9_gram2_left_eq box27516_9_gram2_right_eq box27516_9_gram3_checked box27516_9_gram4_checked

private theorem box27516_9_gram13_run : box27516_9_gram1_right.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram1_right :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram1_right

private def box27516_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram1_right 0 0 1 9 (120261824004964) false).map Grid.toRows)
private def box27516_9_gram13_left : Option (Grid 12) := box27516_9_gram13_leftRows.map Grid.ofRows
private theorem box27516_9_gram13_left_eq : splitChild? row27516Orientation.signs box27516_9_gram1_right 0 0 1 9 (120261824004964) false = box27516_9_gram13_left := by decide +kernel

private def box27516_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram1_right 0 0 1 9 (120261824004964) true).map Grid.toRows)
private def box27516_9_gram13_right : Option (Grid 12) := box27516_9_gram13_rightRows.map Grid.ofRows
private theorem box27516_9_gram13_right_eq : splitChild? row27516Orientation.signs box27516_9_gram1_right 0 0 1 9 (120261824004964) true = box27516_9_gram13_right := by decide +kernel

private def box27516_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram13_left.bind (run row27516Orientation.signs 4 0x2160819350919031))).map Grid.toRows)
private def box27516_9_gram14_run0 : Option (Grid 12) := box27516_9_gram14_run0Rows.map Grid.ofRows
private theorem box27516_9_gram14_run0_eq : (box27516_9_gram13_left.bind (run row27516Orientation.signs 4 0x2160819350919031)) = box27516_9_gram14_run0 := by decide +kernel

private theorem box27516_9_gram14_run : box27516_9_gram13_left.bind (run row27516Orientation.signs 4 0x2160819350919031) = box27516_9_gram14_run0 :=
  box27516_9_gram14_run0_eq

private def box27516_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram14_run0 0 0 5 9 (-120362789392553) false).map Grid.toRows)
private def box27516_9_gram14_left : Option (Grid 12) := box27516_9_gram14_leftRows.map Grid.ofRows
private theorem box27516_9_gram14_left_eq : splitChild? row27516Orientation.signs box27516_9_gram14_run0 0 0 5 9 (-120362789392553) false = box27516_9_gram14_left := by decide +kernel

private def box27516_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram14_run0 0 0 5 9 (-120362789392553) true).map Grid.toRows)
private def box27516_9_gram14_right : Option (Grid 12) := box27516_9_gram14_rightRows.map Grid.ofRows
private theorem box27516_9_gram14_right_eq : splitChild? row27516Orientation.signs box27516_9_gram14_run0 0 0 5 9 (-120362789392553) true = box27516_9_gram14_right := by decide +kernel

private def box27516_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_9_gram15_run0 : Option (Grid 12) := box27516_9_gram15_run0Rows.map Grid.ofRows
private theorem box27516_9_gram15_run0_eq : (box27516_9_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_9_gram15_run0 := by decide +kernel

private theorem box27516_9_gram15_run : box27516_9_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_9_gram15_run0 :=
  box27516_9_gram15_run0_eq

def box27516_9_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_9_gram15_checked : box27516_9_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram15_run (by decide +kernel)

private def box27516_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram14_right.bind (run row27516Orientation.signs 5 0xb095b481b895b1958591))).map Grid.toRows)
private def box27516_9_gram16_run0 : Option (Grid 12) := box27516_9_gram16_run0Rows.map Grid.ofRows
private theorem box27516_9_gram16_run0_eq : (box27516_9_gram14_right.bind (run row27516Orientation.signs 5 0xb095b481b895b1958591)) = box27516_9_gram16_run0 := by decide +kernel

private theorem box27516_9_gram16_run : box27516_9_gram14_right.bind (run row27516Orientation.signs 5 0xb095b481b895b1958591) = box27516_9_gram16_run0 :=
  box27516_9_gram16_run0_eq

private def box27516_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram16_run0 0 0 1 9 (108972214896849) false).map Grid.toRows)
private def box27516_9_gram16_left : Option (Grid 12) := box27516_9_gram16_leftRows.map Grid.ofRows
private theorem box27516_9_gram16_left_eq : splitChild? row27516Orientation.signs box27516_9_gram16_run0 0 0 1 9 (108972214896849) false = box27516_9_gram16_left := by decide +kernel

private def box27516_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram16_run0 0 0 1 9 (108972214896849) true).map Grid.toRows)
private def box27516_9_gram16_right : Option (Grid 12) := box27516_9_gram16_rightRows.map Grid.ofRows
private theorem box27516_9_gram16_right_eq : splitChild? row27516Orientation.signs box27516_9_gram16_run0 0 0 1 9 (108972214896849) true = box27516_9_gram16_right := by decide +kernel

private def box27516_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram16_left.bind (run row27516Orientation.signs 32 0x521052b921b692b5b295617452b3329192815281b26192317190219092809740824092306120321042b660947062764282b1b481964121904280923082306120b210321092b642b6b895b094609482b1b891859184918091b481403121608230b2105210b095b0946094965484938193b891549143918091509140919031))).map Grid.toRows)
private def box27516_9_gram17_run0 : Option (Grid 12) := box27516_9_gram17_run0Rows.map Grid.ofRows
private theorem box27516_9_gram17_run0_eq : (box27516_9_gram16_left.bind (run row27516Orientation.signs 32 0x521052b921b692b5b295617452b3329192815281b26192317190219092809740824092306120321042b660947062764282b1b481964121904280923082306120b210321092b642b6b895b094609482b1b891859184918091b481403121608230b2105210b095b0946094965484938193b891549143918091509140919031)) = box27516_9_gram17_run0 := by decide +kernel

private def box27516_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram17_run0.bind (run row27516Orientation.signs 31 0x521052b921b692b5b295617452b3329192815281b26192317190219092809740824092306120321042b660947062764282b1b48196412190428092308230))).map Grid.toRows)
private def box27516_9_gram17_run32 : Option (Grid 12) := box27516_9_gram17_run32Rows.map Grid.ofRows
private theorem box27516_9_gram17_run32_eq : (box27516_9_gram17_run0.bind (run row27516Orientation.signs 31 0x521052b921b692b5b295617452b3329192815281b26192317190219092809740824092306120321042b660947062764282b1b48196412190428092308230)) = box27516_9_gram17_run32 := by decide +kernel

private theorem box27516_9_gram17_run : box27516_9_gram16_left.bind (run row27516Orientation.signs 63 0x521052b921b692b5b295617452b3329192815281b26192317190219092809740824092306120321042b660947062764282b1b481964121904280923082306120b210321092b642b6b895b094609482b1b891859184918091b481403121608230b2105210b095b0946094965484938193b891549143918091509140919031) = box27516_9_gram17_run32 :=
  run_from_eq row27516Orientation.signs 32 31 0x521052b921b692b5b295617452b3329192815281b26192317190219092809740824092306120321042b660947062764282b1b481964121904280923082306120b210321092b642b6b895b094609482b1b891859184918091b481403121608230b2105210b095b0946094965484938193b891549143918091509140919031 box27516_9_gram17_run0_eq (box27516_9_gram17_run32_eq)

def box27516_9_gram17 : Tree 12 := .close 63 0x521052b921b692b5b295617452b3329192815281b26192317190219092809740824092306120321042b660947062764282b1b481964121904280923082306120b210321092b642b6b895b094609482b1b891859184918091b481403121608230b2105210b095b0946094965484938193b891549143918091509140919031
private theorem box27516_9_gram17_checked : box27516_9_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram17_run (by decide +kernel)

private def box27516_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_9_gram18_run0 : Option (Grid 12) := box27516_9_gram18_run0Rows.map Grid.ofRows
private theorem box27516_9_gram18_run0_eq : (box27516_9_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_9_gram18_run0 := by decide +kernel

private theorem box27516_9_gram18_run : box27516_9_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_9_gram18_run0 :=
  box27516_9_gram18_run0_eq

def box27516_9_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_9_gram18_checked : box27516_9_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram18_run (by decide +kernel)

def box27516_9_gram16 : Tree 12 := .split 5 0xb095b481b895b1958591 1 9 (108972214896849) box27516_9_gram17 box27516_9_gram18
private theorem box27516_9_gram16_checked : box27516_9_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram16_run box27516_9_gram16_left_eq box27516_9_gram16_right_eq box27516_9_gram17_checked box27516_9_gram18_checked

def box27516_9_gram14 : Tree 12 := .split 4 0x2160819350919031 5 9 (-120362789392553) box27516_9_gram15 box27516_9_gram16
private theorem box27516_9_gram14_checked : box27516_9_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram14_run box27516_9_gram14_left_eq box27516_9_gram14_right_eq box27516_9_gram15_checked box27516_9_gram16_checked

private def box27516_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_9_gram19_run0 : Option (Grid 12) := box27516_9_gram19_run0Rows.map Grid.ofRows
private theorem box27516_9_gram19_run0_eq : (box27516_9_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_9_gram19_run0 := by decide +kernel

private theorem box27516_9_gram19_run : box27516_9_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_9_gram19_run0 :=
  box27516_9_gram19_run0_eq

def box27516_9_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_9_gram19_checked : box27516_9_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram19_run (by decide +kernel)

def box27516_9_gram13 : Tree 12 := .split 0 0x0 1 9 (120261824004964) box27516_9_gram14 box27516_9_gram19
private theorem box27516_9_gram13_checked : box27516_9_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram13_run box27516_9_gram13_left_eq box27516_9_gram13_right_eq box27516_9_gram14_checked box27516_9_gram19_checked

def box27516_9_gram1 : Tree 12 := .split 0 0x0 1 9 (97682605788735) box27516_9_gram2 box27516_9_gram13
theorem box27516_9_gram1_checked : box27516_9_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram1_run box27516_9_gram1_left_eq box27516_9_gram1_right_eq box27516_9_gram2_checked box27516_9_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
