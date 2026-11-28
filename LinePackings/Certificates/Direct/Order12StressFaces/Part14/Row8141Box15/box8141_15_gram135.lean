module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram134_left.bind (run row8141Orientation.signs 1 0xb198))).map Grid.toRows)
private def box8141_15_gram135_run0 : Option (Grid 12) := box8141_15_gram135_run0Rows.map Grid.ofRows
private theorem box8141_15_gram135_run0_eq : (box8141_15_gram134_left.bind (run row8141Orientation.signs 1 0xb198)) = box8141_15_gram135_run0 := by decide +kernel

private theorem box8141_15_gram135_run : box8141_15_gram134_left.bind (run row8141Orientation.signs 1 0xb198) = box8141_15_gram135_run0 :=
  box8141_15_gram135_run0_eq

private def box8141_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram135_run0 0 0 1 7 (58270536106632) false).map Grid.toRows)
private def box8141_15_gram135_left : Option (Grid 12) := box8141_15_gram135_leftRows.map Grid.ofRows
private theorem box8141_15_gram135_left_eq : splitChild? row8141Orientation.signs box8141_15_gram135_run0 0 0 1 7 (58270536106632) false = box8141_15_gram135_left := by decide +kernel

private def box8141_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram135_run0 0 0 1 7 (58270536106632) true).map Grid.toRows)
private def box8141_15_gram135_right : Option (Grid 12) := box8141_15_gram135_rightRows.map Grid.ofRows
private theorem box8141_15_gram135_right_eq : splitChild? row8141Orientation.signs box8141_15_gram135_run0 0 0 1 7 (58270536106632) true = box8141_15_gram135_right := by decide +kernel

private def box8141_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram135_left.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17076b974a896b780a7a187a08761748164a052a271a0718071217087b976b9a1b8509896b772b6b2a5a195a2856194a18498648164a0738062506296718071607187b976b9a9b8519896b7827661948174617498648764816476b1967196b76194617476b1724051b996b7b197b1946174907140719041b470214076b996b7967476b17491b07140717031))).map Grid.toRows)
private def box8141_15_gram136_run0 : Option (Grid 12) := box8141_15_gram136_run0Rows.map Grid.ofRows
private theorem box8141_15_gram136_run0_eq : (box8141_15_gram135_left.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17076b974a896b780a7a187a08761748164a052a271a0718071217087b976b9a1b8509896b772b6b2a5a195a2856194a18498648164a0738062506296718071607187b976b9a9b8519896b7827661948174617498648764816476b1967196b76194617476b1724051b996b7b197b1946174907140719041b470214076b996b7967476b17491b07140717031)) = box8141_15_gram136_run0 := by decide +kernel

private def box8141_15_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram136_run0.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17076b974a896b780a7a187a08761748164a052a271a0718071217087b976b9a1b8509896b772b6b2a5a195a2856194a18498648164a0738062506296718071607187b976b9a9b8519896b7))).map Grid.toRows)
private def box8141_15_gram136_run32 : Option (Grid 12) := box8141_15_gram136_run32Rows.map Grid.ofRows
private theorem box8141_15_gram136_run32_eq : (box8141_15_gram136_run0.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17076b974a896b780a7a187a08761748164a052a271a0718071217087b976b9a1b8509896b772b6b2a5a195a2856194a18498648164a0738062506296718071607187b976b9a9b8519896b7)) = box8141_15_gram136_run32 := by decide +kernel

private def box8141_15_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram136_run32.bind (run row8141Orientation.signs 10 0xa684a671a480a470a17076b974a896b780a7a187))).map Grid.toRows)
private def box8141_15_gram136_run64 : Option (Grid 12) := box8141_15_gram136_run64Rows.map Grid.ofRows
private theorem box8141_15_gram136_run64_eq : (box8141_15_gram136_run32.bind (run row8141Orientation.signs 10 0xa684a671a480a470a17076b974a896b780a7a187)) = box8141_15_gram136_run64 := by decide +kernel

private theorem box8141_15_gram136_run : box8141_15_gram135_left.bind (run row8141Orientation.signs 74 0xa684a671a480a470a17076b974a896b780a7a187a08761748164a052a271a0718071217087b976b9a1b8509896b772b6b2a5a195a2856194a18498648164a0738062506296718071607187b976b9a9b8519896b7827661948174617498648764816476b1967196b76194617476b1724051b996b7b197b1946174907140719041b470214076b996b7967476b17491b07140717031) = box8141_15_gram136_run64 :=
  run_from_eq row8141Orientation.signs 32 42 0xa684a671a480a470a17076b974a896b780a7a187a08761748164a052a271a0718071217087b976b9a1b8509896b772b6b2a5a195a2856194a18498648164a0738062506296718071607187b976b9a9b8519896b7827661948174617498648764816476b1967196b76194617476b1724051b996b7b197b1946174907140719041b470214076b996b7967476b17491b07140717031 box8141_15_gram136_run0_eq (run_from_eq row8141Orientation.signs 32 10 0xa684a671a480a470a17076b974a896b780a7a187a08761748164a052a271a0718071217087b976b9a1b8509896b772b6b2a5a195a2856194a18498648164a0738062506296718071607187b976b9a9b8519896b7 box8141_15_gram136_run32_eq (box8141_15_gram136_run64_eq))

def box8141_15_gram136 : Tree 12 := .close 74 0xa684a671a480a470a17076b974a896b780a7a187a08761748164a052a271a0718071217087b976b9a1b8509896b772b6b2a5a195a2856194a18498648164a0738062506296718071607187b976b9a9b8519896b7827661948174617498648764816476b1967196b76194617476b1724051b996b7b197b1946174907140719041b470214076b996b7967476b17491b07140717031
private theorem box8141_15_gram136_checked : box8141_15_gram136.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram135_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram136_run (by decide +kernel)

private def box8141_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram135_right.bind (run row8141Orientation.signs 17 0x96b776b1b0718196b19496b776b1b471b194b4706370b197b097a174907140717031))).map Grid.toRows)
private def box8141_15_gram137_run0 : Option (Grid 12) := box8141_15_gram137_run0Rows.map Grid.ofRows
private theorem box8141_15_gram137_run0_eq : (box8141_15_gram135_right.bind (run row8141Orientation.signs 17 0x96b776b1b0718196b19496b776b1b471b194b4706370b197b097a174907140717031)) = box8141_15_gram137_run0 := by decide +kernel

private theorem box8141_15_gram137_run : box8141_15_gram135_right.bind (run row8141Orientation.signs 17 0x96b776b1b0718196b19496b776b1b471b194b4706370b197b097a174907140717031) = box8141_15_gram137_run0 :=
  box8141_15_gram137_run0_eq

private def box8141_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram137_run0 0 0 1 9 (129827959188711) false).map Grid.toRows)
private def box8141_15_gram137_left : Option (Grid 12) := box8141_15_gram137_leftRows.map Grid.ofRows
private theorem box8141_15_gram137_left_eq : splitChild? row8141Orientation.signs box8141_15_gram137_run0 0 0 1 9 (129827959188711) false = box8141_15_gram137_left := by decide +kernel

private def box8141_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram137_run0 0 0 1 9 (129827959188711) true).map Grid.toRows)
private def box8141_15_gram137_right : Option (Grid 12) := box8141_15_gram137_rightRows.map Grid.ofRows
private theorem box8141_15_gram137_right_eq : splitChild? row8141Orientation.signs box8141_15_gram137_run0 0 0 1 9 (129827959188711) true = box8141_15_gram137_right := by decide +kernel

private def box8141_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram137_left.bind (run row8141Orientation.signs 32 0x87a0874074a880a78764a05276b1a27180714071217087b974b9a1b8509872b6b4968196b2a5619498648164a173a2438062506296718071607172403240214096b7a487a3878276617487648364816476b18371637143714071724076b9b1976194967461748764749190719041))).map Grid.toRows)
private def box8141_15_gram138_run0 : Option (Grid 12) := box8141_15_gram138_run0Rows.map Grid.ofRows
private theorem box8141_15_gram138_run0_eq : (box8141_15_gram137_left.bind (run row8141Orientation.signs 32 0x87a0874074a880a78764a05276b1a27180714071217087b974b9a1b8509872b6b4968196b2a5619498648164a173a2438062506296718071607172403240214096b7a487a3878276617487648364816476b18371637143714071724076b9b1976194967461748764749190719041)) = box8141_15_gram138_run0 := by decide +kernel

private def box8141_15_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram138_run0.bind (run row8141Orientation.signs 23 0x87a0874074a880a78764a05276b1a27180714071217087b974b9a1b8509872b6b4968196b2a5619498648164a173))).map Grid.toRows)
private def box8141_15_gram138_run32 : Option (Grid 12) := box8141_15_gram138_run32Rows.map Grid.ofRows
private theorem box8141_15_gram138_run32_eq : (box8141_15_gram138_run0.bind (run row8141Orientation.signs 23 0x87a0874074a880a78764a05276b1a27180714071217087b974b9a1b8509872b6b4968196b2a5619498648164a173)) = box8141_15_gram138_run32 := by decide +kernel

private theorem box8141_15_gram138_run : box8141_15_gram137_left.bind (run row8141Orientation.signs 55 0x87a0874074a880a78764a05276b1a27180714071217087b974b9a1b8509872b6b4968196b2a5619498648164a173a2438062506296718071607172403240214096b7a487a3878276617487648364816476b18371637143714071724076b9b1976194967461748764749190719041) = box8141_15_gram138_run32 :=
  run_from_eq row8141Orientation.signs 32 23 0x87a0874074a880a78764a05276b1a27180714071217087b974b9a1b8509872b6b4968196b2a5619498648164a173a2438062506296718071607172403240214096b7a487a3878276617487648364816476b18371637143714071724076b9b1976194967461748764749190719041 box8141_15_gram138_run0_eq (box8141_15_gram138_run32_eq)

def box8141_15_gram138 : Tree 12 := .close 55 0x87a0874074a880a78764a05276b1a27180714071217087b974b9a1b8509872b6b4968196b2a5619498648164a173a2438062506296718071607172403240214096b7a487a3878276617487648364816476b18371637143714071724076b9b1976194967461748764749190719041
private theorem box8141_15_gram138_checked : box8141_15_gram138.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram137_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram138_run (by decide +kernel)

private def box8141_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram137_right.bind (run row8141Orientation.signs 10 0x96b776b1b37050b8b197b1946194809190718071))).map Grid.toRows)
private def box8141_15_gram139_run0 : Option (Grid 12) := box8141_15_gram139_run0Rows.map Grid.ofRows
private theorem box8141_15_gram139_run0_eq : (box8141_15_gram137_right.bind (run row8141Orientation.signs 10 0x96b776b1b37050b8b197b1946194809190718071)) = box8141_15_gram139_run0 := by decide +kernel

private theorem box8141_15_gram139_run : box8141_15_gram137_right.bind (run row8141Orientation.signs 10 0x96b776b1b37050b8b197b1946194809190718071) = box8141_15_gram139_run0 :=
  box8141_15_gram139_run0_eq

private def box8141_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram139_run0 0 0 1 7 (61109952521935) false).map Grid.toRows)
private def box8141_15_gram139_left : Option (Grid 12) := box8141_15_gram139_leftRows.map Grid.ofRows
private theorem box8141_15_gram139_left_eq : splitChild? row8141Orientation.signs box8141_15_gram139_run0 0 0 1 7 (61109952521935) false = box8141_15_gram139_left := by decide +kernel

private def box8141_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram139_run0 0 0 1 7 (61109952521935) true).map Grid.toRows)
private def box8141_15_gram139_right : Option (Grid 12) := box8141_15_gram139_rightRows.map Grid.ofRows
private theorem box8141_15_gram139_right_eq : splitChild? row8141Orientation.signs box8141_15_gram139_run0 0 0 1 7 (61109952521935) true = box8141_15_gram139_right := by decide +kernel

private def box8141_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram139_left.bind (run row8141Orientation.signs 32 0xb276b2a5a2959263ba7193716371a271724032402140a9b8a1b874a896b793b7a1846174986487648164a17376b19671b3714071b197a387619496746174876483647491637143717031))).map Grid.toRows)
private def box8141_15_gram140_run0 : Option (Grid 12) := box8141_15_gram140_run0Rows.map Grid.ofRows
private theorem box8141_15_gram140_run0_eq : (box8141_15_gram139_left.bind (run row8141Orientation.signs 32 0xb276b2a5a2959263ba7193716371a271724032402140a9b8a1b874a896b793b7a1846174986487648164a17376b19671b3714071b197a387619496746174876483647491637143717031)) = box8141_15_gram140_run0 := by decide +kernel

private def box8141_15_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram140_run0.bind (run row8141Orientation.signs 5 0xb276b2a5a2959263ba71))).map Grid.toRows)
private def box8141_15_gram140_run32 : Option (Grid 12) := box8141_15_gram140_run32Rows.map Grid.ofRows
private theorem box8141_15_gram140_run32_eq : (box8141_15_gram140_run0.bind (run row8141Orientation.signs 5 0xb276b2a5a2959263ba71)) = box8141_15_gram140_run32 := by decide +kernel

private theorem box8141_15_gram140_run : box8141_15_gram139_left.bind (run row8141Orientation.signs 37 0xb276b2a5a2959263ba7193716371a271724032402140a9b8a1b874a896b793b7a1846174986487648164a17376b19671b3714071b197a387619496746174876483647491637143717031) = box8141_15_gram140_run32 :=
  run_from_eq row8141Orientation.signs 32 5 0xb276b2a5a2959263ba7193716371a271724032402140a9b8a1b874a896b793b7a1846174986487648164a17376b19671b3714071b197a387619496746174876483647491637143717031 box8141_15_gram140_run0_eq (box8141_15_gram140_run32_eq)

def box8141_15_gram140 : Tree 12 := .close 37 0xb276b2a5a2959263ba7193716371a271724032402140a9b8a1b874a896b793b7a1846174986487648164a17376b19671b3714071b197a387619496746174876483647491637143717031
private theorem box8141_15_gram140_checked : box8141_15_gram140.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram139_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram140_run (by decide +kernel)

private def box8141_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram139_right.bind (run row8141Orientation.signs 32 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a184617487648164506276b1a671607140717540214074a85098a4878276a1b561946174986487645493a0735362506276b16371437180716071407151907240324074a85398519896b793b790b76194a1846174986487648364816476b163714371b07140715490652053b951b896b790b7b19761949674506276b17491b37193719071607140717031))).map Grid.toRows)
private def box8141_15_gram141_run0 : Option (Grid 12) := box8141_15_gram141_run0Rows.map Grid.ofRows
private theorem box8141_15_gram141_run0_eq : (box8141_15_gram139_right.bind (run row8141Orientation.signs 32 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a184617487648164506276b1a671607140717540214074a85098a4878276a1b561946174986487645493a0735362506276b16371437180716071407151907240324074a85398519896b793b790b76194a1846174986487648364816476b163714371b07140715490652053b951b896b790b7b19761949674506276b17491b37193719071607140717031)) = box8141_15_gram141_run0 := by decide +kernel

private def box8141_15_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram141_run0.bind (run row8141Orientation.signs 32 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a184617487648164506276b1a671607140717540214074a85098a4878276a1b561946174986487645493a0735362506276b16371437180716071407151907240324074a85398519896b7))).map Grid.toRows)
private def box8141_15_gram141_run32 : Option (Grid 12) := box8141_15_gram141_run32Rows.map Grid.ofRows
private theorem box8141_15_gram141_run32_eq : (box8141_15_gram141_run0.bind (run row8141Orientation.signs 32 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a184617487648164506276b1a671607140717540214074a85098a4878276a1b561946174986487645493a0735362506276b16371437180716071407151907240324074a85398519896b7)) = box8141_15_gram141_run32 := by decide +kernel

private def box8141_15_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram141_run32.bind (run row8141Orientation.signs 32 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a1846174876481645062))).map Grid.toRows)
private def box8141_15_gram141_run64 : Option (Grid 12) := box8141_15_gram141_run64Rows.map Grid.ofRows
private theorem box8141_15_gram141_run64_eq : (box8141_15_gram141_run32.bind (run row8141Orientation.signs 32 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a1846174876481645062)) = box8141_15_gram141_run64 := by decide +kernel

private theorem box8141_15_gram141_run : box8141_15_gram139_right.bind (run row8141Orientation.signs 96 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a184617487648164506276b1a671607140717540214074a85098a4878276a1b561946174986487645493a0735362506276b16371437180716071407151907240324074a85398519896b793b790b76194a1846174986487648364816476b163714371b07140715490652053b951b896b790b7b19761949674506276b17491b37193719071607140717031) = box8141_15_gram141_run64 :=
  run_from_eq row8141Orientation.signs 32 64 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a184617487648164506276b1a671607140717540214074a85098a4878276a1b561946174986487645493a0735362506276b16371437180716071407151907240324074a85398519896b793b790b76194a1846174986487648364816476b163714371b07140715490652053b951b896b790b7b19761949674506276b17491b37193719071607140717031 box8141_15_gram141_run0_eq (run_from_eq row8141Orientation.signs 32 32 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a184617487648164506276b1a671607140717540214074a85098a4878276a1b561946174986487645493a0735362506276b16371437180716071407151907240324074a85398519896b7 box8141_15_gram141_run32_eq (box8141_15_gram141_run64_eq))

def box8141_15_gram141 : Tree 12 := .close 96 0xa184a1748164a4708170874074a880a7a486a68461748764a05276b1a671a271a0718071407121707240a1b874a8a48672a5a285a684a184617487648164506276b1a671607140717540214074a85098a4878276a1b561946174986487645493a0735362506276b16371437180716071407151907240324074a85398519896b793b790b76194a1846174986487648364816476b163714371b07140715490652053b951b896b790b7b19761949674506276b17491b37193719071607140717031
private theorem box8141_15_gram141_checked : box8141_15_gram141.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram141_run (by decide +kernel)

def box8141_15_gram139 : Tree 12 := .split 10 0x96b776b1b37050b8b197b1946194809190718071 1 7 (61109952521935) box8141_15_gram140 box8141_15_gram141
private theorem box8141_15_gram139_checked : box8141_15_gram139.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram139_run box8141_15_gram139_left_eq box8141_15_gram139_right_eq box8141_15_gram140_checked box8141_15_gram141_checked

def box8141_15_gram137 : Tree 12 := .split 17 0x96b776b1b0718196b19496b776b1b471b194b4706370b197b097a174907140717031 1 9 (129827959188711) box8141_15_gram138 box8141_15_gram139
private theorem box8141_15_gram137_checked : box8141_15_gram137.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram137_run box8141_15_gram137_left_eq box8141_15_gram137_right_eq box8141_15_gram138_checked box8141_15_gram139_checked

def box8141_15_gram135 : Tree 12 := .split 1 0xb198 1 7 (58270536106632) box8141_15_gram136 box8141_15_gram137
theorem box8141_15_gram135_checked : box8141_15_gram135.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram135_run box8141_15_gram135_left_eq box8141_15_gram135_right_eq box8141_15_gram136_checked box8141_15_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
