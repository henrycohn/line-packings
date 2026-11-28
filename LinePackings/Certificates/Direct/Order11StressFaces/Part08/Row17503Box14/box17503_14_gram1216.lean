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
private def box17503_14_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1212_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_14_gram1216_run0 : Option (Grid 11) := box17503_14_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1216_run0_eq : (box17503_14_gram1212_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_14_gram1216_run0 := by decide +kernel

private theorem box17503_14_gram1216_run : box17503_14_gram1212_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_14_gram1216_run0 :=
  box17503_14_gram1216_run0_eq

private def box17503_14_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1216_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram1216_left : Option (Grid 11) := box17503_14_gram1216_leftRows.map Grid.ofRows
private theorem box17503_14_gram1216_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1216_run0 0 0 1 8 (176708850399454) false = box17503_14_gram1216_left := by decide +kernel

private def box17503_14_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1216_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram1216_right : Option (Grid 11) := box17503_14_gram1216_rightRows.map Grid.ofRows
private theorem box17503_14_gram1216_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1216_run0 0 0 1 8 (176708850399454) true = box17503_14_gram1216_right := by decide +kernel

private theorem box17503_14_gram1217_run : box17503_14_gram1216_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1216_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1216_left

private def box17503_14_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1216_left 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1217_left : Option (Grid 11) := box17503_14_gram1217_leftRows.map Grid.ofRows
private theorem box17503_14_gram1217_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1216_left 0 0 1 10 (139024183135517) false = box17503_14_gram1217_left := by decide +kernel

private def box17503_14_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1216_left 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1217_right : Option (Grid 11) := box17503_14_gram1217_rightRows.map Grid.ofRows
private theorem box17503_14_gram1217_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1216_left 0 0 1 10 (139024183135517) true = box17503_14_gram1217_right := by decide +kernel

private def box17503_14_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1217_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_14_gram1218_run0 : Option (Grid 11) := box17503_14_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1218_run0_eq : (box17503_14_gram1217_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_14_gram1218_run0 := by decide +kernel

private theorem box17503_14_gram1218_run : box17503_14_gram1217_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_14_gram1218_run0 :=
  box17503_14_gram1218_run0_eq

private def box17503_14_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1218_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1218_left : Option (Grid 11) := box17503_14_gram1218_leftRows.map Grid.ofRows
private theorem box17503_14_gram1218_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1218_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1218_left := by decide +kernel

private def box17503_14_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1218_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1218_right : Option (Grid 11) := box17503_14_gram1218_rightRows.map Grid.ofRows
private theorem box17503_14_gram1218_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1218_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1218_right := by decide +kernel

private def box17503_14_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1218_left.bind (run row17503Orientation.signs 8 0x619464a961a995a895a354a19381a94153a891a8a285718387a184a1))).map Grid.toRows)
private def box17503_14_gram1219_run0 : Option (Grid 11) := box17503_14_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1219_run0_eq : (box17503_14_gram1218_left.bind (run row17503Orientation.signs 8 0x619464a961a995a895a354a19381a94153a891a8a285718387a184a1)) = box17503_14_gram1219_run0 := by decide +kernel

private def box17503_14_gram1219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1219_run0.bind (run row17503Orientation.signs 6 0x619464a961a995a895a354a1))).map Grid.toRows)
private def box17503_14_gram1219_run8 : Option (Grid 11) := box17503_14_gram1219_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1219_run8_eq : (box17503_14_gram1219_run0.bind (run row17503Orientation.signs 6 0x619464a961a995a895a354a1)) = box17503_14_gram1219_run8 := by decide +kernel

private theorem box17503_14_gram1219_run : box17503_14_gram1218_left.bind (run row17503Orientation.signs 14 0x619464a961a995a895a354a19381a94153a891a8a285718387a184a1) = box17503_14_gram1219_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619464a961a995a895a354a19381a94153a891a8a285718387a184a1 box17503_14_gram1219_run0_eq (box17503_14_gram1219_run8_eq)

private def box17503_14_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1219_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1219_left : Option (Grid 11) := box17503_14_gram1219_leftRows.map Grid.ofRows
private theorem box17503_14_gram1219_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1219_run8 0 0 1 8 (164730420639040) false = box17503_14_gram1219_left := by decide +kernel

private def box17503_14_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1219_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1219_right : Option (Grid 11) := box17503_14_gram1219_rightRows.map Grid.ofRows
private theorem box17503_14_gram1219_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1219_run8 0 0 1 8 (164730420639040) true = box17503_14_gram1219_right := by decide +kernel

private def box17503_14_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1219_left.bind (run row17503Orientation.signs 8 0x605265a16081a671618061306194608460526571637186906480638061206052657175a186715031403153a890a851987183a3814381a08190818031))).map Grid.toRows)
private def box17503_14_gram1220_run0 : Option (Grid 11) := box17503_14_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1220_run0_eq : (box17503_14_gram1219_left.bind (run row17503Orientation.signs 8 0x605265a16081a671618061306194608460526571637186906480638061206052657175a186715031403153a890a851987183a3814381a08190818031)) = box17503_14_gram1220_run0 := by decide +kernel

private def box17503_14_gram1220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1220_run0.bind (run row17503Orientation.signs 8 0x605265a16081a671618061306194608460526571637186906480638061206052657175a186715031403153a8))).map Grid.toRows)
private def box17503_14_gram1220_run8 : Option (Grid 11) := box17503_14_gram1220_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1220_run8_eq : (box17503_14_gram1220_run0.bind (run row17503Orientation.signs 8 0x605265a16081a671618061306194608460526571637186906480638061206052657175a186715031403153a8)) = box17503_14_gram1220_run8 := by decide +kernel

private def box17503_14_gram1220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1220_run8.bind (run row17503Orientation.signs 8 0x605265a16081a6716180613061946084605265716371869064806380))).map Grid.toRows)
private def box17503_14_gram1220_run16 : Option (Grid 11) := box17503_14_gram1220_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1220_run16_eq : (box17503_14_gram1220_run8.bind (run row17503Orientation.signs 8 0x605265a16081a6716180613061946084605265716371869064806380)) = box17503_14_gram1220_run16 := by decide +kernel

private def box17503_14_gram1220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1220_run16.bind (run row17503Orientation.signs 6 0x605265a16081a67161806130))).map Grid.toRows)
private def box17503_14_gram1220_run24 : Option (Grid 11) := box17503_14_gram1220_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1220_run24_eq : (box17503_14_gram1220_run16.bind (run row17503Orientation.signs 6 0x605265a16081a67161806130)) = box17503_14_gram1220_run24 := by decide +kernel

private theorem box17503_14_gram1220_run : box17503_14_gram1219_left.bind (run row17503Orientation.signs 30 0x605265a16081a671618061306194608460526571637186906480638061206052657175a186715031403153a890a851987183a3814381a08190818031) = box17503_14_gram1220_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x605265a16081a671618061306194608460526571637186906480638061206052657175a186715031403153a890a851987183a3814381a08190818031 box17503_14_gram1220_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x605265a16081a671618061306194608460526571637186906480638061206052657175a186715031403153a8 box17503_14_gram1220_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x605265a16081a6716180613061946084605265716371869064806380 box17503_14_gram1220_run16_eq (box17503_14_gram1220_run24_eq)))

def box17503_14_gram1220 : Tree 11 := .close 30 0x605265a16081a671618061306194608460526571637186906480638061206052657175a186715031403153a890a851987183a3814381a08190818031
private theorem box17503_14_gram1220_checked : box17503_14_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1219_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1220_run (by decide +kernel)

private def box17503_14_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1219_right.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a890a85198a09854a3708387a184a170a140a1a981a3814381a081908184318031))).map Grid.toRows)
private def box17503_14_gram1221_run0 : Option (Grid 11) := box17503_14_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run0_eq : (box17503_14_gram1219_right.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a890a85198a09854a3708387a184a170a140a1a981a3814381a081908184318031)) = box17503_14_gram1221_run0 := by decide +kernel

private def box17503_14_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1221_run0.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a890a85198a09854a3708387a184a170a1))).map Grid.toRows)
private def box17503_14_gram1221_run8 : Option (Grid 11) := box17503_14_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run8_eq : (box17503_14_gram1221_run0.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a890a85198a09854a3708387a184a170a1)) = box17503_14_gram1221_run8 := by decide +kernel

private def box17503_14_gram1221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1221_run8.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram1221_run16 : Option (Grid 11) := box17503_14_gram1221_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run16_eq : (box17503_14_gram1221_run8.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a8)) = box17503_14_gram1221_run16 := by decide +kernel

private def box17503_14_gram1221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1221_run16.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0))).map Grid.toRows)
private def box17503_14_gram1221_run24 : Option (Grid 11) := box17503_14_gram1221_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run24_eq : (box17503_14_gram1221_run16.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0)) = box17503_14_gram1221_run24 := by decide +kernel

private def box17503_14_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1221_run24.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381))).map Grid.toRows)
private def box17503_14_gram1221_run32 : Option (Grid 11) := box17503_14_gram1221_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run32_eq : (box17503_14_gram1221_run24.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381)) = box17503_14_gram1221_run32 := by decide +kernel

private def box17503_14_gram1221_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1221_run32.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5))).map Grid.toRows)
private def box17503_14_gram1221_run40 : Option (Grid 11) := box17503_14_gram1221_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run40_eq : (box17503_14_gram1221_run32.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5)) = box17503_14_gram1221_run40 := by decide +kernel

private def box17503_14_gram1221_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1221_run40.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a2716071726182314031652150218690))).map Grid.toRows)
private def box17503_14_gram1221_run48 : Option (Grid 11) := box17503_14_gram1221_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run48_eq : (box17503_14_gram1221_run40.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a2716071726182314031652150218690)) = box17503_14_gram1221_run48 := by decide +kernel

private def box17503_14_gram1221_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1221_run48.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571))).map Grid.toRows)
private def box17503_14_gram1221_run56 : Option (Grid 11) := box17503_14_gram1221_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run56_eq : (box17503_14_gram1221_run48.bind (run row17503Orientation.signs 8 0x208686a582a5a6856094865454a3409360829062605292a1a6716571)) = box17503_14_gram1221_run56 := by decide +kernel

private def box17503_14_gram1221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1221_run56.bind (run row17503Orientation.signs 6 0x208686a582a5a68560948654))).map Grid.toRows)
private def box17503_14_gram1221_run64 : Option (Grid 11) := box17503_14_gram1221_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1221_run64_eq : (box17503_14_gram1221_run56.bind (run row17503Orientation.signs 6 0x208686a582a5a68560948654)) = box17503_14_gram1221_run64 := by decide +kernel

private theorem box17503_14_gram1221_run : box17503_14_gram1219_right.bind (run row17503Orientation.signs 70 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a890a85198a09854a3708387a184a170a140a1a981a3814381a081908184318031) = box17503_14_gram1221_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a890a85198a09854a3708387a184a170a140a1a981a3814381a081908184318031 box17503_14_gram1221_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a890a85198a09854a3708387a184a170a1 box17503_14_gram1221_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a8 box17503_14_gram1221_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0 box17503_14_gram1221_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381 box17503_14_gram1221_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5 box17503_14_gram1221_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a2716071726182314031652150218690 box17503_14_gram1221_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x208686a582a5a6856094865454a3409360829062605292a1a6716571 box17503_14_gram1221_run56_eq (box17503_14_gram1221_run64_eq))))))))

def box17503_14_gram1221 : Tree 11 := .close 70 0x208686a582a5a6856094865454a3409360829062605292a1a6716571a271607172618231403165215021869064802130321061a932a85198a69782a5619460845043605297a175a154a19381867165714351a251a9415031403121a0a21064a961a995a875a853a891a851a890a85198a09854a3708387a184a170a140a1a981a3814381a081908184318031
private theorem box17503_14_gram1221_checked : box17503_14_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1219_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1221_run (by decide +kernel)

def box17503_14_gram1219 : Tree 11 := .split 14 0x619464a961a995a895a354a19381a94153a891a8a285718387a184a1 1 8 (164730420639040) box17503_14_gram1220 box17503_14_gram1221
private theorem box17503_14_gram1219_checked : box17503_14_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1218_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1219_run box17503_14_gram1219_left_eq box17503_14_gram1219_right_eq box17503_14_gram1220_checked box17503_14_gram1221_checked

private def box17503_14_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1218_right.bind (run row17503Orientation.signs 4 0x54a1503153a851a8))).map Grid.toRows)
private def box17503_14_gram1222_run0 : Option (Grid 11) := box17503_14_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1222_run0_eq : (box17503_14_gram1218_right.bind (run row17503Orientation.signs 4 0x54a1503153a851a8)) = box17503_14_gram1222_run0 := by decide +kernel

private theorem box17503_14_gram1222_run : box17503_14_gram1218_right.bind (run row17503Orientation.signs 4 0x54a1503153a851a8) = box17503_14_gram1222_run0 :=
  box17503_14_gram1222_run0_eq

private def box17503_14_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1222_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1222_left : Option (Grid 11) := box17503_14_gram1222_leftRows.map Grid.ofRows
private theorem box17503_14_gram1222_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1222_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1222_left := by decide +kernel

private def box17503_14_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1222_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1222_right : Option (Grid 11) := box17503_14_gram1222_rightRows.map Grid.ofRows
private theorem box17503_14_gram1222_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1222_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1222_right := by decide +kernel

private def box17503_14_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1222_left.bind (run row17503Orientation.signs 5 0x95439381438190818031))).map Grid.toRows)
private def box17503_14_gram1223_run0 : Option (Grid 11) := box17503_14_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1223_run0_eq : (box17503_14_gram1222_left.bind (run row17503Orientation.signs 5 0x95439381438190818031)) = box17503_14_gram1223_run0 := by decide +kernel

private theorem box17503_14_gram1223_run : box17503_14_gram1222_left.bind (run row17503Orientation.signs 5 0x95439381438190818031) = box17503_14_gram1223_run0 :=
  box17503_14_gram1223_run0_eq

private def box17503_14_gram1223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1223_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1223_left : Option (Grid 11) := box17503_14_gram1223_leftRows.map Grid.ofRows
private theorem box17503_14_gram1223_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1223_run0 0 0 1 10 (132860030457040) false = box17503_14_gram1223_left := by decide +kernel

private def box17503_14_gram1223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1223_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1223_right : Option (Grid 11) := box17503_14_gram1223_rightRows.map Grid.ofRows
private theorem box17503_14_gram1223_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1223_run0 0 0 1 10 (132860030457040) true = box17503_14_gram1223_right := by decide +kernel

private def box17503_14_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1223_left.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a081a251a03151a8a381))).map Grid.toRows)
private def box17503_14_gram1224_run0 : Option (Grid 11) := box17503_14_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1224_run0_eq : (box17503_14_gram1223_left.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a081a251a03151a8a381)) = box17503_14_gram1224_run0 := by decide +kernel

private def box17503_14_gram1224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1224_run0.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a0))).map Grid.toRows)
private def box17503_14_gram1224_run8 : Option (Grid 11) := box17503_14_gram1224_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1224_run8_eq : (box17503_14_gram1224_run0.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a0)) = box17503_14_gram1224_run8 := by decide +kernel

private def box17503_14_gram1224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1224_run8.bind (run row17503Orientation.signs 6 0x87a575a1a25121a07183a251))).map Grid.toRows)
private def box17503_14_gram1224_run16 : Option (Grid 11) := box17503_14_gram1224_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1224_run16_eq : (box17503_14_gram1224_run8.bind (run row17503Orientation.signs 6 0x87a575a1a25121a07183a251)) = box17503_14_gram1224_run16 := by decide +kernel

private theorem box17503_14_gram1224_run : box17503_14_gram1223_left.bind (run row17503Orientation.signs 22 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a081a251a03151a8a381) = box17503_14_gram1224_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a081a251a03151a8a381 box17503_14_gram1224_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a0 box17503_14_gram1224_run8_eq (box17503_14_gram1224_run16_eq))

private def box17503_14_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1224_run16 0 0 8 10 (-108203419743135) false).map Grid.toRows)
private def box17503_14_gram1224_left : Option (Grid 11) := box17503_14_gram1224_leftRows.map Grid.ofRows
private theorem box17503_14_gram1224_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1224_run16 0 0 8 10 (-108203419743135) false = box17503_14_gram1224_left := by decide +kernel

private def box17503_14_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1224_run16 0 0 8 10 (-108203419743135) true).map Grid.toRows)
private def box17503_14_gram1224_right : Option (Grid 11) := box17503_14_gram1224_rightRows.map Grid.ofRows
private theorem box17503_14_gram1224_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1224_run16 0 0 8 10 (-108203419743135) true = box17503_14_gram1224_right := by decide +kernel

private def box17503_14_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1224_left.bind (run row17503Orientation.signs 8 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a175a192a170a19381a2517251a94121a091a851a8718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1225_run0 : Option (Grid 11) := box17503_14_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1225_run0_eq : (box17503_14_gram1224_left.bind (run row17503Orientation.signs 8 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a175a192a170a19381a2517251a94121a091a851a8718387a1a381a081a25121a0)) = box17503_14_gram1225_run0 := by decide +kernel

private def box17503_14_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1225_run0.bind (run row17503Orientation.signs 8 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a175a192a170a19381a2517251a94121a0))).map Grid.toRows)
private def box17503_14_gram1225_run8 : Option (Grid 11) := box17503_14_gram1225_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1225_run8_eq : (box17503_14_gram1225_run0.bind (run row17503Orientation.signs 8 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a175a192a170a19381a2517251a94121a0)) = box17503_14_gram1225_run8 := by decide +kernel

private def box17503_14_gram1225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1225_run8.bind (run row17503Orientation.signs 8 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a1))).map Grid.toRows)
private def box17503_14_gram1225_run16 : Option (Grid 11) := box17503_14_gram1225_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1225_run16_eq : (box17503_14_gram1225_run8.bind (run row17503Orientation.signs 8 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a1)) = box17503_14_gram1225_run16 := by decide +kernel

private def box17503_14_gram1225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1225_run16.bind (run row17503Orientation.signs 8 0x70a2a09270929072976292a1a271a251))).map Grid.toRows)
private def box17503_14_gram1225_run24 : Option (Grid 11) := box17503_14_gram1225_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1225_run24_eq : (box17503_14_gram1225_run16.bind (run row17503Orientation.signs 8 0x70a2a09270929072976292a1a271a251)) = box17503_14_gram1225_run24 := by decide +kernel

private theorem box17503_14_gram1225_run : box17503_14_gram1224_left.bind (run row17503Orientation.signs 32 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a175a192a170a19381a2517251a94121a091a851a8718387a1a381a081a25121a0) = box17503_14_gram1225_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a175a192a170a19381a2517251a94121a091a851a8718387a1a381a081a25121a0 box17503_14_gram1225_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a175a192a170a19381a2517251a94121a0 box17503_14_gram1225_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a1 box17503_14_gram1225_run16_eq (box17503_14_gram1225_run24_eq)))

def box17503_14_gram1225 : Tree 11 := .close 32 0x70a2a09270929072976292a1a271a25172512130321032a921a97296927697a175a192a170a19381a2517251a94121a091a851a8718387a1a381a081a25121a0
private theorem box17503_14_gram1225_checked : box17503_14_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1224_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1225_run (by decide +kernel)

private def box17503_14_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1224_right.bind (run row17503Orientation.signs 8 0x321032a9219772969276976297a192a1a2517251213032107296718397a187a175a192a13251a94121a053a851a887a3a381a081))).map Grid.toRows)
private def box17503_14_gram1226_run0 : Option (Grid 11) := box17503_14_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1226_run0_eq : (box17503_14_gram1224_right.bind (run row17503Orientation.signs 8 0x321032a9219772969276976297a192a1a2517251213032107296718397a187a175a192a13251a94121a053a851a887a3a381a081)) = box17503_14_gram1226_run0 := by decide +kernel

private def box17503_14_gram1226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1226_run0.bind (run row17503Orientation.signs 8 0x321032a9219772969276976297a192a1a2517251213032107296718397a187a175a192a1))).map Grid.toRows)
private def box17503_14_gram1226_run8 : Option (Grid 11) := box17503_14_gram1226_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1226_run8_eq : (box17503_14_gram1226_run0.bind (run row17503Orientation.signs 8 0x321032a9219772969276976297a192a1a2517251213032107296718397a187a175a192a1)) = box17503_14_gram1226_run8 := by decide +kernel

private def box17503_14_gram1226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1226_run8.bind (run row17503Orientation.signs 8 0x321032a9219772969276976297a192a1a2517251))).map Grid.toRows)
private def box17503_14_gram1226_run16 : Option (Grid 11) := box17503_14_gram1226_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1226_run16_eq : (box17503_14_gram1226_run8.bind (run row17503Orientation.signs 8 0x321032a9219772969276976297a192a1a2517251)) = box17503_14_gram1226_run16 := by decide +kernel

private def box17503_14_gram1226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1226_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_14_gram1226_run24 : Option (Grid 11) := box17503_14_gram1226_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1226_run24_eq : (box17503_14_gram1226_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_14_gram1226_run24 := by decide +kernel

private theorem box17503_14_gram1226_run : box17503_14_gram1224_right.bind (run row17503Orientation.signs 26 0x321032a9219772969276976297a192a1a2517251213032107296718397a187a175a192a13251a94121a053a851a887a3a381a081) = box17503_14_gram1226_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a9219772969276976297a192a1a2517251213032107296718397a187a175a192a13251a94121a053a851a887a3a381a081 box17503_14_gram1226_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a9219772969276976297a192a1a2517251213032107296718397a187a175a192a1 box17503_14_gram1226_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a9219772969276976297a192a1a2517251 box17503_14_gram1226_run16_eq (box17503_14_gram1226_run24_eq)))

def box17503_14_gram1226 : Tree 11 := .close 26 0x321032a9219772969276976297a192a1a2517251213032107296718397a187a175a192a13251a94121a053a851a887a3a381a081
private theorem box17503_14_gram1226_checked : box17503_14_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1224_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1226_run (by decide +kernel)

def box17503_14_gram1224 : Tree 11 := .split 22 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a081a251a03151a8a381 8 10 (-108203419743135) box17503_14_gram1225 box17503_14_gram1226
private theorem box17503_14_gram1224_checked : box17503_14_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1223_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1224_run box17503_14_gram1224_left_eq box17503_14_gram1224_right_eq box17503_14_gram1225_checked box17503_14_gram1226_checked

private def box17503_14_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1223_right.bind (run row17503Orientation.signs 8 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a140a1a081a941a031))).map Grid.toRows)
private def box17503_14_gram1227_run0 : Option (Grid 11) := box17503_14_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1227_run0_eq : (box17503_14_gram1223_right.bind (run row17503Orientation.signs 8 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a140a1a081a941a031)) = box17503_14_gram1227_run0 := by decide +kernel

private def box17503_14_gram1227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1227_run0.bind (run row17503Orientation.signs 8 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571619475a164a95198a94195a891a861a8))).map Grid.toRows)
private def box17503_14_gram1227_run8 : Option (Grid 11) := box17503_14_gram1227_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1227_run8_eq : (box17503_14_gram1227_run0.bind (run row17503Orientation.signs 8 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571619475a164a95198a94195a891a861a8)) = box17503_14_gram1227_run8 := by decide +kernel

private def box17503_14_gram1227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1227_run8.bind (run row17503Orientation.signs 8 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571))).map Grid.toRows)
private def box17503_14_gram1227_run16 : Option (Grid 11) := box17503_14_gram1227_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1227_run16_eq : (box17503_14_gram1227_run8.bind (run row17503Orientation.signs 8 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571)) = box17503_14_gram1227_run16 := by decide +kernel

private def box17503_14_gram1227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1227_run16.bind (run row17503Orientation.signs 8 0x618086306130631061946084605286716571648063806120))).map Grid.toRows)
private def box17503_14_gram1227_run24 : Option (Grid 11) := box17503_14_gram1227_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1227_run24_eq : (box17503_14_gram1227_run16.bind (run row17503Orientation.signs 8 0x618086306130631061946084605286716571648063806120)) = box17503_14_gram1227_run24 := by decide +kernel

private def box17503_14_gram1227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1227_run24.bind (run row17503Orientation.signs 4 0x6180863061306310))).map Grid.toRows)
private def box17503_14_gram1227_run32 : Option (Grid 11) := box17503_14_gram1227_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1227_run32_eq : (box17503_14_gram1227_run24.bind (run row17503Orientation.signs 4 0x6180863061306310)) = box17503_14_gram1227_run32 := by decide +kernel

private theorem box17503_14_gram1227_run : box17503_14_gram1223_right.bind (run row17503Orientation.signs 36 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a140a1a081a941a031) = box17503_14_gram1227_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a140a1a081a941a031 box17503_14_gram1227_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571619475a164a95198a94195a891a861a8 box17503_14_gram1227_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571 box17503_14_gram1227_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x618086306130631061946084605286716571648063806120 box17503_14_gram1227_run24_eq (box17503_14_gram1227_run32_eq))))

def box17503_14_gram1227 : Tree 11 := .close 36 0x61808630613063106194608460528671657164806380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a140a1a081a941a031
private theorem box17503_14_gram1227_checked : box17503_14_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1223_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1227_run (by decide +kernel)

def box17503_14_gram1223 : Tree 11 := .split 5 0x95439381438190818031 1 10 (132860030457040) box17503_14_gram1224 box17503_14_gram1227
private theorem box17503_14_gram1223_checked : box17503_14_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1222_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1223_run box17503_14_gram1223_left_eq box17503_14_gram1223_right_eq box17503_14_gram1224_checked box17503_14_gram1227_checked

private def box17503_14_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1222_right.bind (run row17503Orientation.signs 8 0x32108671a25121506194503164a951989081a94195a853a891a861a87183954387a1a981a38193814381a08184318031))).map Grid.toRows)
private def box17503_14_gram1228_run0 : Option (Grid 11) := box17503_14_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1228_run0_eq : (box17503_14_gram1222_right.bind (run row17503Orientation.signs 8 0x32108671a25121506194503164a951989081a94195a853a891a861a87183954387a1a981a38193814381a08184318031)) = box17503_14_gram1228_run0 := by decide +kernel

private def box17503_14_gram1228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1228_run0.bind (run row17503Orientation.signs 8 0x32108671a25121506194503164a951989081a94195a853a891a861a871839543))).map Grid.toRows)
private def box17503_14_gram1228_run8 : Option (Grid 11) := box17503_14_gram1228_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1228_run8_eq : (box17503_14_gram1228_run0.bind (run row17503Orientation.signs 8 0x32108671a25121506194503164a951989081a94195a853a891a861a871839543)) = box17503_14_gram1228_run8 := by decide +kernel

private def box17503_14_gram1228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1228_run8.bind (run row17503Orientation.signs 8 0x32108671a25121506194503164a95198))).map Grid.toRows)
private def box17503_14_gram1228_run16 : Option (Grid 11) := box17503_14_gram1228_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1228_run16_eq : (box17503_14_gram1228_run8.bind (run row17503Orientation.signs 8 0x32108671a25121506194503164a95198)) = box17503_14_gram1228_run16 := by decide +kernel

private theorem box17503_14_gram1228_run : box17503_14_gram1222_right.bind (run row17503Orientation.signs 24 0x32108671a25121506194503164a951989081a94195a853a891a861a87183954387a1a981a38193814381a08184318031) = box17503_14_gram1228_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x32108671a25121506194503164a951989081a94195a853a891a861a87183954387a1a981a38193814381a08184318031 box17503_14_gram1228_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x32108671a25121506194503164a951989081a94195a853a891a861a871839543 box17503_14_gram1228_run8_eq (box17503_14_gram1228_run16_eq))

private def box17503_14_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1228_run16 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1228_left : Option (Grid 11) := box17503_14_gram1228_leftRows.map Grid.ofRows
private theorem box17503_14_gram1228_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1228_run16 0 0 1 10 (132860030457040) false = box17503_14_gram1228_left := by decide +kernel

private def box17503_14_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1228_run16 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1228_right : Option (Grid 11) := box17503_14_gram1228_rightRows.map Grid.ofRows
private theorem box17503_14_gram1228_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1228_run16 0 0 1 10 (132860030457040) true = box17503_14_gram1228_right := by decide +kernel

private def box17503_14_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1228_left.bind (run row17503Orientation.signs 8 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194504360526571435164a995a853a897a175a184a154a170a140a1a381a941a031))).map Grid.toRows)
private def box17503_14_gram1229_run0 : Option (Grid 11) := box17503_14_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1229_run0_eq : (box17503_14_gram1228_left.bind (run row17503Orientation.signs 8 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194504360526571435164a995a853a897a175a184a154a170a140a1a381a941a031)) = box17503_14_gram1229_run0 := by decide +kernel

private def box17503_14_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1229_run0.bind (run row17503Orientation.signs 8 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194504360526571435164a995a853a897a1))).map Grid.toRows)
private def box17503_14_gram1229_run8 : Option (Grid 11) := box17503_14_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1229_run8_eq : (box17503_14_gram1229_run0.bind (run row17503Orientation.signs 8 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194504360526571435164a995a853a897a1)) = box17503_14_gram1229_run8 := by decide +kernel

private def box17503_14_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1229_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194))).map Grid.toRows)
private def box17503_14_gram1229_run16 : Option (Grid 11) := box17503_14_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1229_run16_eq : (box17503_14_gram1229_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194)) = box17503_14_gram1229_run16 := by decide +kernel

private def box17503_14_gram1229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1229_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657140318690648086306120631090766194))).map Grid.toRows)
private def box17503_14_gram1229_run24 : Option (Grid 11) := box17503_14_gram1229_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1229_run24_eq : (box17503_14_gram1229_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657140318690648086306120631090766194)) = box17503_14_gram1229_run24 := by decide +kernel

private def box17503_14_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1229_run24.bind (run row17503Orientation.signs 7 0x8630861063106194608460526571))).map Grid.toRows)
private def box17503_14_gram1229_run32 : Option (Grid 11) := box17503_14_gram1229_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1229_run32_eq : (box17503_14_gram1229_run24.bind (run row17503Orientation.signs 7 0x8630861063106194608460526571)) = box17503_14_gram1229_run32 := by decide +kernel

private theorem box17503_14_gram1229_run : box17503_14_gram1228_left.bind (run row17503Orientation.signs 39 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194504360526571435164a995a853a897a175a184a154a170a140a1a381a941a031) = box17503_14_gram1229_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194504360526571435164a995a853a897a175a184a154a170a140a1a381a941a031 box17503_14_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194504360526571435164a995a853a897a1 box17503_14_gram1229_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194 box17503_14_gram1229_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x863086106310619460846052657140318690648086306120631090766194 box17503_14_gram1229_run24_eq (box17503_14_gram1229_run32_eq))))

def box17503_14_gram1229 : Tree 11 := .close 39 0x86308610631061946084605265714031869064808630612063109076619450436052657143516480612051986194504360526571435164a995a853a897a175a184a154a170a140a1a381a941a031
private theorem box17503_14_gram1229_checked : box17503_14_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1228_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1229_run (by decide +kernel)

private def box17503_14_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1228_right.bind (run row17503Orientation.signs 8 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0a21064a995a853a891a861a8519891a487a175a184a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram1230_run0 : Option (Grid 11) := box17503_14_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1230_run0_eq : (box17503_14_gram1228_right.bind (run row17503Orientation.signs 8 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0a21064a995a853a891a861a8519891a487a175a184a140a1a381a081a941a031)) = box17503_14_gram1230_run0 := by decide +kernel

private def box17503_14_gram1230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1230_run0.bind (run row17503Orientation.signs 8 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0a21064a995a853a891a861a8519891a4))).map Grid.toRows)
private def box17503_14_gram1230_run8 : Option (Grid 11) := box17503_14_gram1230_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1230_run8_eq : (box17503_14_gram1230_run0.bind (run row17503Orientation.signs 8 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0a21064a995a853a891a861a8519891a4)) = box17503_14_gram1230_run8 := by decide +kernel

private def box17503_14_gram1230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1230_run8.bind (run row17503Orientation.signs 8 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0))).map Grid.toRows)
private def box17503_14_gram1230_run16 : Option (Grid 11) := box17503_14_gram1230_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1230_run16_eq : (box17503_14_gram1230_run8.bind (run row17503Orientation.signs 8 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0)) = box17503_14_gram1230_run16 := by decide +kernel

private def box17503_14_gram1230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1230_run16.bind (run row17503Orientation.signs 8 0x312021766194615265717251325164802130321061a951983295619492a36052))).map Grid.toRows)
private def box17503_14_gram1230_run24 : Option (Grid 11) := box17503_14_gram1230_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1230_run24_eq : (box17503_14_gram1230_run16.bind (run row17503Orientation.signs 8 0x312021766194615265717251325164802130321061a951983295619492a36052)) = box17503_14_gram1230_run24 := by decide +kernel

private def box17503_14_gram1230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1230_run24.bind (run row17503Orientation.signs 8 0x31202176619461526571725132516480))).map Grid.toRows)
private def box17503_14_gram1230_run32 : Option (Grid 11) := box17503_14_gram1230_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1230_run32_eq : (box17503_14_gram1230_run24.bind (run row17503Orientation.signs 8 0x31202176619461526571725132516480)) = box17503_14_gram1230_run32 := by decide +kernel

private theorem box17503_14_gram1230_run : box17503_14_gram1228_right.bind (run row17503Orientation.signs 40 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0a21064a995a853a891a861a8519891a487a175a184a140a1a381a081a941a031) = box17503_14_gram1230_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0a21064a995a853a891a861a8519891a487a175a184a140a1a381a081a941a031 box17503_14_gram1230_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0a21064a995a853a891a861a8519891a4 box17503_14_gram1230_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0 box17503_14_gram1230_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x312021766194615265717251325164802130321061a951983295619492a36052 box17503_14_gram1230_run24_eq (box17503_14_gram1230_run32_eq))))

def box17503_14_gram1230 : Tree 11 := .close 40 0x312021766194615265717251325164802130321061a951983295619492a3605275a1938186716571a251a941503121a0a21064a995a853a891a861a8519891a487a175a184a140a1a381a081a941a031
private theorem box17503_14_gram1230_checked : box17503_14_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1228_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1230_run (by decide +kernel)

def box17503_14_gram1228 : Tree 11 := .split 24 0x32108671a25121506194503164a951989081a94195a853a891a861a87183954387a1a981a38193814381a08184318031 1 10 (132860030457040) box17503_14_gram1229 box17503_14_gram1230
private theorem box17503_14_gram1228_checked : box17503_14_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1222_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1228_run box17503_14_gram1228_left_eq box17503_14_gram1228_right_eq box17503_14_gram1229_checked box17503_14_gram1230_checked

def box17503_14_gram1222 : Tree 11 := .split 4 0x54a1503153a851a8 1 8 (164730420639040) box17503_14_gram1223 box17503_14_gram1228
private theorem box17503_14_gram1222_checked : box17503_14_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1218_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1222_run box17503_14_gram1222_left_eq box17503_14_gram1222_right_eq box17503_14_gram1223_checked box17503_14_gram1228_checked

def box17503_14_gram1218 : Tree 11 := .split 2 0x84a1a371 8 10 (-114367572421611) box17503_14_gram1219 box17503_14_gram1222
private theorem box17503_14_gram1218_checked : box17503_14_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1217_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1218_run box17503_14_gram1218_left_eq box17503_14_gram1218_right_eq box17503_14_gram1219_checked box17503_14_gram1222_checked

private def box17503_14_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1217_right.bind (run row17503Orientation.signs 8 0x619464a995a3a941503153a891a8519891a451a4718387a1a381a031))).map Grid.toRows)
private def box17503_14_gram1231_run0 : Option (Grid 11) := box17503_14_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1231_run0_eq : (box17503_14_gram1217_right.bind (run row17503Orientation.signs 8 0x619464a995a3a941503153a891a8519891a451a4718387a1a381a031)) = box17503_14_gram1231_run0 := by decide +kernel

private def box17503_14_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1231_run0.bind (run row17503Orientation.signs 6 0x619464a995a3a941503153a8))).map Grid.toRows)
private def box17503_14_gram1231_run8 : Option (Grid 11) := box17503_14_gram1231_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1231_run8_eq : (box17503_14_gram1231_run0.bind (run row17503Orientation.signs 6 0x619464a995a3a941503153a8)) = box17503_14_gram1231_run8 := by decide +kernel

private theorem box17503_14_gram1231_run : box17503_14_gram1217_right.bind (run row17503Orientation.signs 14 0x619464a995a3a941503153a891a8519891a451a4718387a1a381a031) = box17503_14_gram1231_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619464a995a3a941503153a891a8519891a451a4718387a1a381a031 box17503_14_gram1231_run0_eq (box17503_14_gram1231_run8_eq)

private def box17503_14_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1231_run8 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1231_left : Option (Grid 11) := box17503_14_gram1231_leftRows.map Grid.ofRows
private theorem box17503_14_gram1231_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1231_run8 0 0 8 10 (-114367572421611) false = box17503_14_gram1231_left := by decide +kernel

private def box17503_14_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1231_run8 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1231_right : Option (Grid 11) := box17503_14_gram1231_rightRows.map Grid.ofRows
private theorem box17503_14_gram1231_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1231_run8 0 0 8 10 (-114367572421611) true = box17503_14_gram1231_right := by decide +kernel

private def box17503_14_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1231_left.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a391938186716571a941503164a961a995a875a853a891a851a887a140a1a981a381a081))).map Grid.toRows)
private def box17503_14_gram1232_run0 : Option (Grid 11) := box17503_14_gram1232_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1232_run0_eq : (box17503_14_gram1231_left.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a391938186716571a941503164a961a995a875a853a891a851a887a140a1a981a381a081)) = box17503_14_gram1232_run0 := by decide +kernel

private def box17503_14_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1232_run0.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a391938186716571a941503164a961a995a875a8))).map Grid.toRows)
private def box17503_14_gram1232_run8 : Option (Grid 11) := box17503_14_gram1232_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1232_run8_eq : (box17503_14_gram1232_run0.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a391938186716571a941503164a961a995a875a8)) = box17503_14_gram1232_run8 := by decide +kernel

private def box17503_14_gram1232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1232_run8.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a3919381))).map Grid.toRows)
private def box17503_14_gram1232_run16 : Option (Grid 11) := box17503_14_gram1232_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1232_run16_eq : (box17503_14_gram1232_run8.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a3919381)) = box17503_14_gram1232_run16 := by decide +kernel

private def box17503_14_gram1232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1232_run16.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a8))).map Grid.toRows)
private def box17503_14_gram1232_run24 : Option (Grid 11) := box17503_14_gram1232_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1232_run24_eq : (box17503_14_gram1232_run16.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a8)) = box17503_14_gram1232_run24 := by decide +kernel

private def box17503_14_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1232_run24.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081))).map Grid.toRows)
private def box17503_14_gram1232_run32 : Option (Grid 11) := box17503_14_gram1232_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1232_run32_eq : (box17503_14_gram1232_run24.bind (run row17503Orientation.signs 8 0x60526571607170616031638061806130631061946084605284a170a1a081)) = box17503_14_gram1232_run32 := by decide +kernel

private def box17503_14_gram1232_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1232_run32.bind (run row17503Orientation.signs 7 0x6052657160717061603163806180))).map Grid.toRows)
private def box17503_14_gram1232_run40 : Option (Grid 11) := box17503_14_gram1232_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1232_run40_eq : (box17503_14_gram1232_run32.bind (run row17503Orientation.signs 7 0x6052657160717061603163806180)) = box17503_14_gram1232_run40 := by decide +kernel

private theorem box17503_14_gram1232_run : box17503_14_gram1231_left.bind (run row17503Orientation.signs 47 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a391938186716571a941503164a961a995a875a853a891a851a887a140a1a981a381a081) = box17503_14_gram1232_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a391938186716571a941503164a961a995a875a853a891a851a887a140a1a981a381a081 box17503_14_gram1232_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a391938186716571a941503164a961a995a875a8 box17503_14_gram1232_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a3919381 box17503_14_gram1232_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a8 box17503_14_gram1232_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x60526571607170616031638061806130631061946084605284a170a1a081 box17503_14_gram1232_run32_eq (box17503_14_gram1232_run40_eq)))))

def box17503_14_gram1232 : Tree 11 := .close 47 0x60526571607170616031638061806130631061946084605284a170a1a081657180315031648086a981a961a953a85198a6976194605297a18491a391938186716571a941503164a961a995a875a853a891a851a887a140a1a981a381a081
private theorem box17503_14_gram1232_checked : box17503_14_gram1232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1231_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1232_run (by decide +kernel)

private def box17503_14_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1231_right.bind (run row17503Orientation.signs 4 0x95a8a94191a861a8))).map Grid.toRows)
private def box17503_14_gram1233_run0 : Option (Grid 11) := box17503_14_gram1233_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1233_run0_eq : (box17503_14_gram1231_right.bind (run row17503Orientation.signs 4 0x95a8a94191a861a8)) = box17503_14_gram1233_run0 := by decide +kernel

private theorem box17503_14_gram1233_run : box17503_14_gram1231_right.bind (run row17503Orientation.signs 4 0x95a8a94191a861a8) = box17503_14_gram1233_run0 :=
  box17503_14_gram1233_run0_eq

private def box17503_14_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1233_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1233_left : Option (Grid 11) := box17503_14_gram1233_leftRows.map Grid.ofRows
private theorem box17503_14_gram1233_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1233_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1233_left := by decide +kernel

private def box17503_14_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1233_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1233_right : Option (Grid 11) := box17503_14_gram1233_rightRows.map Grid.ofRows
private theorem box17503_14_gram1233_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1233_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1233_right := by decide +kernel

private def box17503_14_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1233_left.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a18671a251215093a853a850a85198718384a140a18491a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram1234_run0 : Option (Grid 11) := box17503_14_gram1234_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run0_eq : (box17503_14_gram1233_left.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a18671a251215093a853a850a85198718384a140a18491a3819381a08190818031)) = box17503_14_gram1234_run0 := by decide +kernel

private def box17503_14_gram1234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_run0.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a18671a251215093a853a850a851987183))).map Grid.toRows)
private def box17503_14_gram1234_run8 : Option (Grid 11) := box17503_14_gram1234_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run8_eq : (box17503_14_gram1234_run0.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a18671a251215093a853a850a851987183)) = box17503_14_gram1234_run8 := by decide +kernel

private def box17503_14_gram1234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_run8.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a1))).map Grid.toRows)
private def box17503_14_gram1234_run16 : Option (Grid 11) := box17503_14_gram1234_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run16_eq : (box17503_14_gram1234_run8.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a1)) = box17503_14_gram1234_run16 := by decide +kernel

private def box17503_14_gram1234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_run16.bind (run row17503Orientation.signs 8 0x429692434251213032104296924342516480213032104296924360528671657142512130429632956194924364804296608492436052867165714296619492436480429692436052867165714296619492436480429660849243867142966194))).map Grid.toRows)
private def box17503_14_gram1234_run24 : Option (Grid 11) := box17503_14_gram1234_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run24_eq : (box17503_14_gram1234_run16.bind (run row17503Orientation.signs 8 0x429692434251213032104296924342516480213032104296924360528671657142512130429632956194924364804296608492436052867165714296619492436480429692436052867165714296619492436480429660849243867142966194)) = box17503_14_gram1234_run24 := by decide +kernel

private def box17503_14_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_run24.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194))).map Grid.toRows)
private def box17503_14_gram1234_run32 : Option (Grid 11) := box17503_14_gram1234_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run32_eq : (box17503_14_gram1234_run24.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194)) = box17503_14_gram1234_run32 := by decide +kernel

private def box17503_14_gram1234_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_run32.bind (run row17503Orientation.signs 8 0x42969243425121303210429692434251648021303210429692436052867165714251213042963295619492436480429660849243605286716571429661949243))).map Grid.toRows)
private def box17503_14_gram1234_run40 : Option (Grid 11) := box17503_14_gram1234_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run40_eq : (box17503_14_gram1234_run32.bind (run row17503Orientation.signs 8 0x42969243425121303210429692434251648021303210429692436052867165714251213042963295619492436480429660849243605286716571429661949243)) = box17503_14_gram1234_run40 := by decide +kernel

private def box17503_14_gram1234_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_run40.bind (run row17503Orientation.signs 8 0x429692434251213032104296924342516480213032104296924360528671657142512130429632956194924364804296))).map Grid.toRows)
private def box17503_14_gram1234_run48 : Option (Grid 11) := box17503_14_gram1234_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run48_eq : (box17503_14_gram1234_run40.bind (run row17503Orientation.signs 8 0x429692434251213032104296924342516480213032104296924360528671657142512130429632956194924364804296)) = box17503_14_gram1234_run48 := by decide +kernel

private def box17503_14_gram1234_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_run48.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571))).map Grid.toRows)
private def box17503_14_gram1234_run56 : Option (Grid 11) := box17503_14_gram1234_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run56_eq : (box17503_14_gram1234_run48.bind (run row17503Orientation.signs 8 0x4296924342512130321042969243425164802130321042969243605286716571)) = box17503_14_gram1234_run56 := by decide +kernel

private def box17503_14_gram1234_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_run56.bind (run row17503Orientation.signs 8 0x42969243425121303210429692434251))).map Grid.toRows)
private def box17503_14_gram1234_run64 : Option (Grid 11) := box17503_14_gram1234_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1234_run64_eq : (box17503_14_gram1234_run56.bind (run row17503Orientation.signs 8 0x42969243425121303210429692434251)) = box17503_14_gram1234_run64 := by decide +kernel

private theorem box17503_14_gram1234_run : box17503_14_gram1233_left.bind (run row17503Orientation.signs 72 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a18671a251215093a853a850a85198718384a140a18491a3819381a08190818031) = box17503_14_gram1234_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a18671a251215093a853a850a85198718384a140a18491a3819381a08190818031 box17503_14_gram1234_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a18671a251215093a853a850a851987183 box17503_14_gram1234_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a1 box17503_14_gram1234_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x429692434251213032104296924342516480213032104296924360528671657142512130429632956194924364804296608492436052867165714296619492436480429692436052867165714296619492436480429660849243867142966194 box17503_14_gram1234_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194 box17503_14_gram1234_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x42969243425121303210429692434251648021303210429692436052867165714251213042963295619492436480429660849243605286716571429661949243 box17503_14_gram1234_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x429692434251213032104296924342516480213032104296924360528671657142512130429632956194924364804296 box17503_14_gram1234_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x4296924342512130321042969243425164802130321042969243605286716571 box17503_14_gram1234_run56_eq (box17503_14_gram1234_run64_eq))))))))

private def box17503_14_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1234_run64 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1234_left : Option (Grid 11) := box17503_14_gram1234_leftRows.map Grid.ofRows
private theorem box17503_14_gram1234_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1234_run64 0 0 1 10 (145188335813993) false = box17503_14_gram1234_left := by decide +kernel

private def box17503_14_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1234_run64 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1234_right : Option (Grid 11) := box17503_14_gram1234_rightRows.map Grid.ofRows
private theorem box17503_14_gram1234_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1234_run64 0 0 1 10 (145188335813993) true = box17503_14_gram1234_right := by decide +kernel

private def box17503_14_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_left.bind (run row17503Orientation.signs 8 0x42104096217661946094409390626152605292a16571a25172514251648021306084325475a184a154a140a1a031))).map Grid.toRows)
private def box17503_14_gram1235_run0 : Option (Grid 11) := box17503_14_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1235_run0_eq : (box17503_14_gram1234_left.bind (run row17503Orientation.signs 8 0x42104096217661946094409390626152605292a16571a25172514251648021306084325475a184a154a140a1a031)) = box17503_14_gram1235_run0 := by decide +kernel

private def box17503_14_gram1235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1235_run0.bind (run row17503Orientation.signs 8 0x42104096217661946094409390626152605292a16571a251725142516480))).map Grid.toRows)
private def box17503_14_gram1235_run8 : Option (Grid 11) := box17503_14_gram1235_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1235_run8_eq : (box17503_14_gram1235_run0.bind (run row17503Orientation.signs 8 0x42104096217661946094409390626152605292a16571a251725142516480)) = box17503_14_gram1235_run8 := by decide +kernel

private def box17503_14_gram1235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1235_run8.bind (run row17503Orientation.signs 7 0x4210409621766194609440939062))).map Grid.toRows)
private def box17503_14_gram1235_run16 : Option (Grid 11) := box17503_14_gram1235_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1235_run16_eq : (box17503_14_gram1235_run8.bind (run row17503Orientation.signs 7 0x4210409621766194609440939062)) = box17503_14_gram1235_run16 := by decide +kernel

private theorem box17503_14_gram1235_run : box17503_14_gram1234_left.bind (run row17503Orientation.signs 23 0x42104096217661946094409390626152605292a16571a25172514251648021306084325475a184a154a140a1a031) = box17503_14_gram1235_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x42104096217661946094409390626152605292a16571a25172514251648021306084325475a184a154a140a1a031 box17503_14_gram1235_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x42104096217661946094409390626152605292a16571a251725142516480 box17503_14_gram1235_run8_eq (box17503_14_gram1235_run16_eq))

def box17503_14_gram1235 : Tree 11 := .close 23 0x42104096217661946094409390626152605292a16571a25172514251648021306084325475a184a154a140a1a031
private theorem box17503_14_gram1235_checked : box17503_14_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1234_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1235_run (by decide +kernel)

private def box17503_14_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1234_right.bind (run row17503Orientation.signs 8 0x906260529081657192716071726172512130321061a851a850a8519891a4619460843254708397a187a175a184a154a170a140a1a081a941a031))).map Grid.toRows)
private def box17503_14_gram1236_run0 : Option (Grid 11) := box17503_14_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1236_run0_eq : (box17503_14_gram1234_right.bind (run row17503Orientation.signs 8 0x906260529081657192716071726172512130321061a851a850a8519891a4619460843254708397a187a175a184a154a170a140a1a081a941a031)) = box17503_14_gram1236_run0 := by decide +kernel

private def box17503_14_gram1236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1236_run0.bind (run row17503Orientation.signs 8 0x906260529081657192716071726172512130321061a851a850a8519891a4619460843254708397a187a1))).map Grid.toRows)
private def box17503_14_gram1236_run8 : Option (Grid 11) := box17503_14_gram1236_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1236_run8_eq : (box17503_14_gram1236_run0.bind (run row17503Orientation.signs 8 0x906260529081657192716071726172512130321061a851a850a8519891a4619460843254708397a187a1)) = box17503_14_gram1236_run8 := by decide +kernel

private def box17503_14_gram1236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1236_run8.bind (run row17503Orientation.signs 8 0x906260529081657192716071726172512130321061a851a850a8))).map Grid.toRows)
private def box17503_14_gram1236_run16 : Option (Grid 11) := box17503_14_gram1236_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1236_run16_eq : (box17503_14_gram1236_run8.bind (run row17503Orientation.signs 8 0x906260529081657192716071726172512130321061a851a850a8)) = box17503_14_gram1236_run16 := by decide +kernel

private def box17503_14_gram1236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1236_run16.bind (run row17503Orientation.signs 5 0x90626052908165719271))).map Grid.toRows)
private def box17503_14_gram1236_run24 : Option (Grid 11) := box17503_14_gram1236_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1236_run24_eq : (box17503_14_gram1236_run16.bind (run row17503Orientation.signs 5 0x90626052908165719271)) = box17503_14_gram1236_run24 := by decide +kernel

private theorem box17503_14_gram1236_run : box17503_14_gram1234_right.bind (run row17503Orientation.signs 29 0x906260529081657192716071726172512130321061a851a850a8519891a4619460843254708397a187a175a184a154a170a140a1a081a941a031) = box17503_14_gram1236_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x906260529081657192716071726172512130321061a851a850a8519891a4619460843254708397a187a175a184a154a170a140a1a081a941a031 box17503_14_gram1236_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x906260529081657192716071726172512130321061a851a850a8519891a4619460843254708397a187a1 box17503_14_gram1236_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x906260529081657192716071726172512130321061a851a850a8 box17503_14_gram1236_run16_eq (box17503_14_gram1236_run24_eq)))

def box17503_14_gram1236 : Tree 11 := .close 29 0x906260529081657192716071726172512130321061a851a850a8519891a4619460843254708397a187a175a184a154a170a140a1a081a941a031
private theorem box17503_14_gram1236_checked : box17503_14_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1234_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1236_run (by decide +kernel)

def box17503_14_gram1234 : Tree 11 := .split 72 0x4296924342512130321042969243425164802130321042969243605286716571425121304296329561949243648042966084924360528671657142966194924364804296924360528671657142966194924364804296608492438671429661944351425164803210605275a154a192a18671a251215093a853a850a85198718384a140a18491a3819381a08190818031 1 10 (145188335813993) box17503_14_gram1235 box17503_14_gram1236
private theorem box17503_14_gram1234_checked : box17503_14_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1233_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1234_run box17503_14_gram1234_left_eq box17503_14_gram1234_right_eq box17503_14_gram1235_checked box17503_14_gram1236_checked

private def box17503_14_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1233_right.bind (run row17503Orientation.signs 8 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a853a891a861a851a851986084708387a184a170a140a1a981a381a08186718031))).map Grid.toRows)
private def box17503_14_gram1237_run0 : Option (Grid 11) := box17503_14_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1237_run0_eq : (box17503_14_gram1233_right.bind (run row17503Orientation.signs 8 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a853a891a861a851a851986084708387a184a170a140a1a981a381a08186718031)) = box17503_14_gram1237_run0 := by decide +kernel

private def box17503_14_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1237_run0.bind (run row17503Orientation.signs 8 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a853a891a861a851a851986084708387a1))).map Grid.toRows)
private def box17503_14_gram1237_run8 : Option (Grid 11) := box17503_14_gram1237_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1237_run8_eq : (box17503_14_gram1237_run0.bind (run row17503Orientation.signs 8 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a853a891a861a851a851986084708387a1)) = box17503_14_gram1237_run8 := by decide +kernel

private def box17503_14_gram1237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1237_run8.bind (run row17503Orientation.signs 8 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a8))).map Grid.toRows)
private def box17503_14_gram1237_run16 : Option (Grid 11) := box17503_14_gram1237_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1237_run16_eq : (box17503_14_gram1237_run8.bind (run row17503Orientation.signs 8 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a8)) = box17503_14_gram1237_run16 := by decide +kernel

private def box17503_14_gram1237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1237_run16.bind (run row17503Orientation.signs 8 0x90626052657160719031619492a39381))).map Grid.toRows)
private def box17503_14_gram1237_run24 : Option (Grid 11) := box17503_14_gram1237_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1237_run24_eq : (box17503_14_gram1237_run16.bind (run row17503Orientation.signs 8 0x90626052657160719031619492a39381)) = box17503_14_gram1237_run24 := by decide +kernel

private theorem box17503_14_gram1237_run : box17503_14_gram1233_right.bind (run row17503Orientation.signs 32 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a853a891a861a851a851986084708387a184a170a140a1a981a381a08186718031) = box17503_14_gram1237_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a853a891a861a851a851986084708387a184a170a140a1a981a381a08186718031 box17503_14_gram1237_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a853a891a861a851a851986084708387a1 box17503_14_gram1237_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a8 box17503_14_gram1237_run16_eq (box17503_14_gram1237_run24_eq)))

def box17503_14_gram1237 : Tree 11 := .close 32 0x90626052657160719031619492a39381a251a941503121a0a21064a975a893a853a891a861a851a851986084708387a184a170a140a1a981a381a08186718031
private theorem box17503_14_gram1237_checked : box17503_14_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1233_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1237_run (by decide +kernel)

def box17503_14_gram1233 : Tree 11 := .split 4 0x95a8a94191a861a8 1 8 (164730420639040) box17503_14_gram1234 box17503_14_gram1237
private theorem box17503_14_gram1233_checked : box17503_14_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1231_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1233_run box17503_14_gram1233_left_eq box17503_14_gram1233_right_eq box17503_14_gram1234_checked box17503_14_gram1237_checked

def box17503_14_gram1231 : Tree 11 := .split 14 0x619464a995a3a941503153a891a8519891a451a4718387a1a381a031 8 10 (-114367572421611) box17503_14_gram1232 box17503_14_gram1233
private theorem box17503_14_gram1231_checked : box17503_14_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1217_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1231_run box17503_14_gram1231_left_eq box17503_14_gram1231_right_eq box17503_14_gram1232_checked box17503_14_gram1233_checked

def box17503_14_gram1217 : Tree 11 := .split 0 0x0 1 10 (139024183135517) box17503_14_gram1218 box17503_14_gram1231
private theorem box17503_14_gram1217_checked : box17503_14_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1216_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1217_run box17503_14_gram1217_left_eq box17503_14_gram1217_right_eq box17503_14_gram1218_checked box17503_14_gram1231_checked

private def box17503_14_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1216_right.bind (run row17503Orientation.signs 8 0x321054a343512150619454a34351503164a9519854a3a941903195a853a8a19495a354a143919381a941a31053a891a8518387a1a08184318031))).map Grid.toRows)
private def box17503_14_gram1238_run0 : Option (Grid 11) := box17503_14_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1238_run0_eq : (box17503_14_gram1216_right.bind (run row17503Orientation.signs 8 0x321054a343512150619454a34351503164a9519854a3a941903195a853a8a19495a354a143919381a941a31053a891a8518387a1a08184318031)) = box17503_14_gram1238_run0 := by decide +kernel

private def box17503_14_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1238_run0.bind (run row17503Orientation.signs 8 0x321054a343512150619454a34351503164a9519854a3a941903195a853a8a19495a354a143919381a941))).map Grid.toRows)
private def box17503_14_gram1238_run8 : Option (Grid 11) := box17503_14_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1238_run8_eq : (box17503_14_gram1238_run0.bind (run row17503Orientation.signs 8 0x321054a343512150619454a34351503164a9519854a3a941903195a853a8a19495a354a143919381a941)) = box17503_14_gram1238_run8 := by decide +kernel

private def box17503_14_gram1238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1238_run8.bind (run row17503Orientation.signs 8 0x321054a343512150619454a34351503164a9519854a3a9419031))).map Grid.toRows)
private def box17503_14_gram1238_run16 : Option (Grid 11) := box17503_14_gram1238_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1238_run16_eq : (box17503_14_gram1238_run8.bind (run row17503Orientation.signs 8 0x321054a343512150619454a34351503164a9519854a3a9419031)) = box17503_14_gram1238_run16 := by decide +kernel

private def box17503_14_gram1238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1238_run16.bind (run row17503Orientation.signs 5 0x321054a3435121506194))).map Grid.toRows)
private def box17503_14_gram1238_run24 : Option (Grid 11) := box17503_14_gram1238_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1238_run24_eq : (box17503_14_gram1238_run16.bind (run row17503Orientation.signs 5 0x321054a3435121506194)) = box17503_14_gram1238_run24 := by decide +kernel

private theorem box17503_14_gram1238_run : box17503_14_gram1216_right.bind (run row17503Orientation.signs 29 0x321054a343512150619454a34351503164a9519854a3a941903195a853a8a19495a354a143919381a941a31053a891a8518387a1a08184318031) = box17503_14_gram1238_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321054a343512150619454a34351503164a9519854a3a941903195a853a8a19495a354a143919381a941a31053a891a8518387a1a08184318031 box17503_14_gram1238_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321054a343512150619454a34351503164a9519854a3a941903195a853a8a19495a354a143919381a941 box17503_14_gram1238_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321054a343512150619454a34351503164a9519854a3a9419031 box17503_14_gram1238_run16_eq (box17503_14_gram1238_run24_eq)))

private def box17503_14_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1238_run24 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1238_left : Option (Grid 11) := box17503_14_gram1238_leftRows.map Grid.ofRows
private theorem box17503_14_gram1238_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1238_run24 0 0 8 10 (-114367572421611) false = box17503_14_gram1238_left := by decide +kernel

private def box17503_14_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1238_run24 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1238_right : Option (Grid 11) := box17503_14_gram1238_rightRows.map Grid.ofRows
private theorem box17503_14_gram1238_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1238_run24 0 0 8 10 (-114367572421611) true = box17503_14_gram1238_right := by decide +kernel

private def box17503_14_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1238_left.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_14_gram1239_run0 : Option (Grid 11) := box17503_14_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1239_run0_eq : (box17503_14_gram1238_left.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_14_gram1239_run0 := by decide +kernel

private theorem box17503_14_gram1239_run : box17503_14_gram1238_left.bind (run row17503Orientation.signs 1 0x41a8) = box17503_14_gram1239_run0 :=
  box17503_14_gram1239_run0_eq

def box17503_14_gram1239 : Tree 11 := .close 1 0x41a8
private theorem box17503_14_gram1239_checked : box17503_14_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1238_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1239_run (by decide +kernel)

private def box17503_14_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1238_right.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3708384a140a14351a9415031a31095a875a853a870a8a19886a754a343514031))).map Grid.toRows)
private def box17503_14_gram1240_run0 : Option (Grid 11) := box17503_14_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run0_eq : (box17503_14_gram1238_right.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3708384a140a14351a9415031a31095a875a853a870a8a19886a754a343514031)) = box17503_14_gram1240_run0 := by decide +kernel

private def box17503_14_gram1240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run0.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3708384a140a14351a9415031a31095a8))).map Grid.toRows)
private def box17503_14_gram1240_run8 : Option (Grid 11) := box17503_14_gram1240_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run8_eq : (box17503_14_gram1240_run0.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3708384a140a14351a9415031a31095a8)) = box17503_14_gram1240_run8 := by decide +kernel

private def box17503_14_gram1240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run8.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3))).map Grid.toRows)
private def box17503_14_gram1240_run16 : Option (Grid 11) := box17503_14_gram1240_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run16_eq : (box17503_14_gram1240_run8.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3)) = box17503_14_gram1240_run16 := by decide +kernel

private def box17503_14_gram1240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run16.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a8))).map Grid.toRows)
private def box17503_14_gram1240_run24 : Option (Grid 11) := box17503_14_gram1240_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run24_eq : (box17503_14_gram1240_run16.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a8)) = box17503_14_gram1240_run24 := by decide +kernel

private def box17503_14_gram1240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run24.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a160714351))).map Grid.toRows)
private def box17503_14_gram1240_run32 : Option (Grid 11) := box17503_14_gram1240_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run32_eq : (box17503_14_gram1240_run24.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a160714351)) = box17503_14_gram1240_run32 := by decide +kernel

private def box17503_14_gram1240_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run32.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3))).map Grid.toRows)
private def box17503_14_gram1240_run40 : Option (Grid 11) := box17503_14_gram1240_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run40_eq : (box17503_14_gram1240_run32.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3)) = box17503_14_gram1240_run40 := by decide +kernel

private def box17503_14_gram1240_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run40.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150))).map Grid.toRows)
private def box17503_14_gram1240_run48 : Option (Grid 11) := box17503_14_gram1240_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run48_eq : (box17503_14_gram1240_run40.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150)) = box17503_14_gram1240_run48 := by decide +kernel

private def box17503_14_gram1240_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run48.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a1))).map Grid.toRows)
private def box17503_14_gram1240_run56 : Option (Grid 11) := box17503_14_gram1240_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run56_eq : (box17503_14_gram1240_run48.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a1)) = box17503_14_gram1240_run56 := by decide +kernel

private def box17503_14_gram1240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run56.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a9))).map Grid.toRows)
private def box17503_14_gram1240_run64 : Option (Grid 11) := box17503_14_gram1240_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run64_eq : (box17503_14_gram1240_run56.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a9)) = box17503_14_gram1240_run64 := by decide +kernel

private def box17503_14_gram1240_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run64.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043))).map Grid.toRows)
private def box17503_14_gram1240_run72 : Option (Grid 11) := box17503_14_gram1240_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run72_eq : (box17503_14_gram1240_run64.bind (run row17503Orientation.signs 8 0x94309310906260526571927160717261617021709760726061945043)) = box17503_14_gram1240_run72 := by decide +kernel

private def box17503_14_gram1240_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1240_run72.bind (run row17503Orientation.signs 6 0x943093109062605265719271))).map Grid.toRows)
private def box17503_14_gram1240_run80 : Option (Grid 11) := box17503_14_gram1240_run80Rows.map Grid.ofRows
private theorem box17503_14_gram1240_run80_eq : (box17503_14_gram1240_run72.bind (run row17503Orientation.signs 6 0x943093109062605265719271)) = box17503_14_gram1240_run80 := by decide +kernel

private theorem box17503_14_gram1240_run : box17503_14_gram1238_right.bind (run row17503Orientation.signs 86 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3708384a140a14351a9415031a31095a875a853a870a8a19886a754a343514031) = box17503_14_gram1240_run80 :=
  run_from_eq row17503Orientation.signs 8 78 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3708384a140a14351a9415031a31095a875a853a870a8a19886a754a343514031 box17503_14_gram1240_run0_eq (run_from_eq row17503Orientation.signs 8 70 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3708384a140a14351a9415031a31095a8 box17503_14_gram1240_run8_eq (run_from_eq row17503Orientation.signs 8 62 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3 box17503_14_gram1240_run16_eq (run_from_eq row17503Orientation.signs 8 54 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a8 box17503_14_gram1240_run24_eq (run_from_eq row17503Orientation.signs 8 46 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a160714351 box17503_14_gram1240_run32_eq (run_from_eq row17503Orientation.signs 8 38 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3 box17503_14_gram1240_run40_eq (run_from_eq row17503Orientation.signs 8 30 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150 box17503_14_gram1240_run48_eq (run_from_eq row17503Orientation.signs 8 22 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a1 box17503_14_gram1240_run56_eq (run_from_eq row17503Orientation.signs 8 14 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a9 box17503_14_gram1240_run64_eq (run_from_eq row17503Orientation.signs 8 6 0x94309310906260526571927160717261617021709760726061945043 box17503_14_gram1240_run72_eq (box17503_14_gram1240_run80_eq))))))))))

def box17503_14_gram1240 : Tree 11 := .close 86 0x94309310906260526571927160717261617021709760726061945043906250626052607143514031648086a965986194608454a392435043605284a140a143514251a9414031869064802150321095a86598a1985198a697429654a3924350439062605284a140a1607143514251a94150314031215064a961a997a895a853a86598a19851989285608454a3708384a140a14351a9415031a31095a875a853a870a8a19886a754a343514031
private theorem box17503_14_gram1240_checked : box17503_14_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1238_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1240_run (by decide +kernel)

def box17503_14_gram1238 : Tree 11 := .split 29 0x321054a343512150619454a34351503164a9519854a3a941903195a853a8a19495a354a143919381a941a31053a891a8518387a1a08184318031 8 10 (-114367572421611) box17503_14_gram1239 box17503_14_gram1240
private theorem box17503_14_gram1238_checked : box17503_14_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1216_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1238_run box17503_14_gram1238_left_eq box17503_14_gram1238_right_eq box17503_14_gram1239_checked box17503_14_gram1240_checked

def box17503_14_gram1216 : Tree 11 := .split 3 0x9031938191a8 1 8 (176708850399454) box17503_14_gram1217 box17503_14_gram1238
theorem box17503_14_gram1216_checked : box17503_14_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1212_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1216_run box17503_14_gram1216_left_eq box17503_14_gram1216_right_eq box17503_14_gram1217_checked box17503_14_gram1238_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
