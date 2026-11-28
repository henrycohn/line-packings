module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1167_right.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a953a891a440a1a891a3919381a081a941a03191a4a194a94191a891a487a1a981))).map Grid.toRows)
private def box17503_13_gram1213_run0 : Option (Grid 11) := box17503_13_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1213_run0_eq : (box17503_13_gram1167_right.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a953a891a440a1a891a3919381a081a941a03191a4a194a94191a891a487a1a981)) = box17503_13_gram1213_run0 := by decide +kernel

private def box17503_13_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_run0.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a953a891a440a1a891a3919381a081a941))).map Grid.toRows)
private def box17503_13_gram1213_run8 : Option (Grid 11) := box17503_13_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1213_run8_eq : (box17503_13_gram1213_run0.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a953a891a440a1a891a3919381a081a941)) = box17503_13_gram1213_run8 := by decide +kernel

private def box17503_13_gram1213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_run8.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a9))).map Grid.toRows)
private def box17503_13_gram1213_run16 : Option (Grid 11) := box17503_13_gram1213_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1213_run16_eq : (box17503_13_gram1213_run8.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a9)) = box17503_13_gram1213_run16 := by decide +kernel

private def box17503_13_gram1213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_run16.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a3))).map Grid.toRows)
private def box17503_13_gram1213_run24 : Option (Grid 11) := box17503_13_gram1213_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1213_run24_eq : (box17503_13_gram1213_run16.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a3)) = box17503_13_gram1213_run24 := by decide +kernel

private def box17503_13_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_run24.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a94180315031))).map Grid.toRows)
private def box17503_13_gram1213_run32 : Option (Grid 11) := box17503_13_gram1213_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1213_run32_eq : (box17503_13_gram1213_run24.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a94180315031)) = box17503_13_gram1213_run32 := by decide +kernel

private def box17503_13_gram1213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_run32.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a1))).map Grid.toRows)
private def box17503_13_gram1213_run40 : Option (Grid 11) := box17503_13_gram1213_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1213_run40_eq : (box17503_13_gram1213_run32.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a1)) = box17503_13_gram1213_run40 := by decide +kernel

private def box17503_13_gram1213_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_run40.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9))).map Grid.toRows)
private def box17503_13_gram1213_run48 : Option (Grid 11) := box17503_13_gram1213_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1213_run48_eq : (box17503_13_gram1213_run40.bind (run row17503Orientation.signs 8 0x4296924342969243321042968671927172514251215064a9)) = box17503_13_gram1213_run48 := by decide +kernel

private def box17503_13_gram1213_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_run48.bind (run row17503Orientation.signs 4 0x4296924342969243))).map Grid.toRows)
private def box17503_13_gram1213_run56 : Option (Grid 11) := box17503_13_gram1213_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1213_run56_eq : (box17503_13_gram1213_run48.bind (run row17503Orientation.signs 4 0x4296924342969243)) = box17503_13_gram1213_run56 := by decide +kernel

private theorem box17503_13_gram1213_run : box17503_13_gram1167_right.bind (run row17503Orientation.signs 60 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a953a891a440a1a891a3919381a081a941a03191a4a194a94191a891a487a1a981) = box17503_13_gram1213_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a953a891a440a1a891a3919381a081a941a03191a4a194a94191a891a487a1a981 box17503_13_gram1213_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a953a891a440a1a891a3919381a081a941 box17503_13_gram1213_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a9 box17503_13_gram1213_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a3 box17503_13_gram1213_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a94180315031 box17503_13_gram1213_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a1 box17503_13_gram1213_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x4296924342969243321042968671927172514251215064a9 box17503_13_gram1213_run48_eq (box17503_13_gram1213_run56_eq)))))))

private def box17503_13_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1213_run56 0 0 8 10 (-121766952390779) false).map Grid.toRows)
private def box17503_13_gram1213_left : Option (Grid 11) := box17503_13_gram1213_leftRows.map Grid.ofRows
private theorem box17503_13_gram1213_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1213_run56 0 0 8 10 (-121766952390779) false = box17503_13_gram1213_left := by decide +kernel

private def box17503_13_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1213_run56 0 0 8 10 (-121766952390779) true).map Grid.toRows)
private def box17503_13_gram1213_right : Option (Grid 11) := box17503_13_gram1213_rightRows.map Grid.ofRows
private theorem box17503_13_gram1213_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1213_run56 0 0 8 10 (-121766952390779) true = box17503_13_gram1213_right := by decide +kernel

private def box17503_13_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_13_gram1214_run0 : Option (Grid 11) := box17503_13_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1214_run0_eq : (box17503_13_gram1213_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_13_gram1214_run0 := by decide +kernel

private theorem box17503_13_gram1214_run : box17503_13_gram1213_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_13_gram1214_run0 :=
  box17503_13_gram1214_run0_eq

def box17503_13_gram1214 : Tree 11 := .close 1 0xa081
private theorem box17503_13_gram1214_checked : box17503_13_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1213_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1214_run (by decide +kernel)

private def box17503_13_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1213_right.bind (run row17503Orientation.signs 8 0x609440936092608290626052927172614351725164802130659882956084325454a392436052657143519031503186a997a895a875a893a853a842969243a681))).map Grid.toRows)
private def box17503_13_gram1215_run0 : Option (Grid 11) := box17503_13_gram1215_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1215_run0_eq : (box17503_13_gram1213_right.bind (run row17503Orientation.signs 8 0x609440936092608290626052927172614351725164802130659882956084325454a392436052657143519031503186a997a895a875a893a853a842969243a681)) = box17503_13_gram1215_run0 := by decide +kernel

private def box17503_13_gram1215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1215_run0.bind (run row17503Orientation.signs 8 0x609440936092608290626052927172614351725164802130659882956084325454a392436052657143519031503186a9))).map Grid.toRows)
private def box17503_13_gram1215_run8 : Option (Grid 11) := box17503_13_gram1215_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1215_run8_eq : (box17503_13_gram1215_run0.bind (run row17503Orientation.signs 8 0x609440936092608290626052927172614351725164802130659882956084325454a392436052657143519031503186a9)) = box17503_13_gram1215_run8 := by decide +kernel

private def box17503_13_gram1215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1215_run8.bind (run row17503Orientation.signs 8 0x6094409360926082906260529271726143517251648021306598829560843254))).map Grid.toRows)
private def box17503_13_gram1215_run16 : Option (Grid 11) := box17503_13_gram1215_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1215_run16_eq : (box17503_13_gram1215_run8.bind (run row17503Orientation.signs 8 0x6094409360926082906260529271726143517251648021306598829560843254)) = box17503_13_gram1215_run16 := by decide +kernel

private def box17503_13_gram1215_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1215_run16.bind (run row17503Orientation.signs 8 0x60944093609260829062605292717261))).map Grid.toRows)
private def box17503_13_gram1215_run24 : Option (Grid 11) := box17503_13_gram1215_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1215_run24_eq : (box17503_13_gram1215_run16.bind (run row17503Orientation.signs 8 0x60944093609260829062605292717261)) = box17503_13_gram1215_run24 := by decide +kernel

private theorem box17503_13_gram1215_run : box17503_13_gram1213_right.bind (run row17503Orientation.signs 32 0x609440936092608290626052927172614351725164802130659882956084325454a392436052657143519031503186a997a895a875a893a853a842969243a681) = box17503_13_gram1215_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x609440936092608290626052927172614351725164802130659882956084325454a392436052657143519031503186a997a895a875a893a853a842969243a681 box17503_13_gram1215_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x609440936092608290626052927172614351725164802130659882956084325454a392436052657143519031503186a9 box17503_13_gram1215_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x6094409360926082906260529271726143517251648021306598829560843254 box17503_13_gram1215_run16_eq (box17503_13_gram1215_run24_eq)))

def box17503_13_gram1215 : Tree 11 := .close 32 0x609440936092608290626052927172614351725164802130659882956084325454a392436052657143519031503186a997a895a875a893a853a842969243a681
private theorem box17503_13_gram1215_checked : box17503_13_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1213_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1215_run (by decide +kernel)

def box17503_13_gram1213 : Tree 11 := .split 60 0x4296924342969243321042968671927172514251215064a9519891a451a4619454a3718397a175a184a18491a39143919381a9418031503164a981a961a953a8519891a451a495a354a37183a891a39143919381a94181a953a891a440a1a891a3919381a081a941a03191a4a194a94191a891a487a1a981 8 10 (-121766952390779) box17503_13_gram1214 box17503_13_gram1215
theorem box17503_13_gram1213_checked : box17503_13_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1167_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1213_run box17503_13_gram1213_left_eq box17503_13_gram1213_right_eq box17503_13_gram1214_checked box17503_13_gram1215_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
