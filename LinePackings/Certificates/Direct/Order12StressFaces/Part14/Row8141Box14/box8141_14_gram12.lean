module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram8_right.bind (run row8141Orientation.signs 9 0xb0628062607182b6b2769041724090717031))).map Grid.toRows)
private def box8141_14_gram12_run0 : Option (Grid 12) := box8141_14_gram12_run0Rows.map Grid.ofRows
private theorem box8141_14_gram12_run0_eq : (box8141_14_gram8_right.bind (run row8141Orientation.signs 9 0xb0628062607182b6b2769041724090717031)) = box8141_14_gram12_run0 := by decide +kernel

private theorem box8141_14_gram12_run : box8141_14_gram8_right.bind (run row8141Orientation.signs 9 0xb0628062607182b6b2769041724090717031) = box8141_14_gram12_run0 :=
  box8141_14_gram12_run0_eq

private def box8141_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram12_run0 0 0 1 9 (114622752624310) false).map Grid.toRows)
private def box8141_14_gram12_left : Option (Grid 12) := box8141_14_gram12_leftRows.map Grid.ofRows
private theorem box8141_14_gram12_left_eq : splitChild? row8141Orientation.signs box8141_14_gram12_run0 0 0 1 9 (114622752624310) false = box8141_14_gram12_left := by decide +kernel

private def box8141_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram12_run0 0 0 1 9 (114622752624310) true).map Grid.toRows)
private def box8141_14_gram12_right : Option (Grid 12) := box8141_14_gram12_rightRows.map Grid.ofRows
private theorem box8141_14_gram12_right_eq : splitChild? row8141Orientation.signs box8141_14_gram12_run0 0 0 1 9 (114622752624310) true = box8141_14_gram12_right := by decide +kernel

private def box8141_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram12_left.bind (run row8141Orientation.signs 32 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a1849864816476b1a2b1a6719671b26172402140a1b8a49896b76194a1849864816496b176b1a9b8a49896b793b7b276a1b56194986496b176b1b3714071b370a9b8519896b790b761949864b17396b176b1b071b37096b7b19776b1b071b19881646194986496b181b951b8b1735190b370b071b198b098b097504280914091964190419031))).map Grid.toRows)
private def box8141_14_gram13_run0 : Option (Grid 12) := box8141_14_gram13_run0Rows.map Grid.ofRows
private theorem box8141_14_gram13_run0_eq : (box8141_14_gram12_left.bind (run row8141Orientation.signs 32 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a1849864816476b1a2b1a6719671b26172402140a1b8a49896b76194a1849864816496b176b1a9b8a49896b793b7b276a1b56194986496b176b1b3714071b370a9b8519896b790b761949864b17396b176b1b071b37096b7b19776b1b071b19881646194986496b181b951b8b1735190b370b071b198b098b097504280914091964190419031)) = box8141_14_gram13_run0 := by decide +kernel

private def box8141_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram13_run0.bind (run row8141Orientation.signs 32 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a1849864816476b1a2b1a6719671b26172402140a1b8a49896b76194a1849864816496b176b1a9b8a49896b793b7b276a1b56194986496b176b1b3714071b370a9b8519896b7))).map Grid.toRows)
private def box8141_14_gram13_run32 : Option (Grid 12) := box8141_14_gram13_run32Rows.map Grid.ofRows
private theorem box8141_14_gram13_run32_eq : (box8141_14_gram13_run0.bind (run row8141Orientation.signs 32 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a1849864816476b1a2b1a6719671b26172402140a1b8a49896b76194a1849864816496b176b1a9b8a49896b793b7b276a1b56194986496b176b1b3714071b370a9b8519896b7)) = box8141_14_gram13_run32 := by decide +kernel

private def box8141_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram13_run32.bind (run row8141Orientation.signs 32 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a18498648164))).map Grid.toRows)
private def box8141_14_gram13_run64 : Option (Grid 12) := box8141_14_gram13_run64Rows.map Grid.ofRows
private theorem box8141_14_gram13_run64_eq : (box8141_14_gram13_run32.bind (run row8141Orientation.signs 32 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a18498648164)) = box8141_14_gram13_run64 := by decide +kernel

private def box8141_14_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram13_run64.bind (run row8141Orientation.signs 17 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a6719671607140712190))).map Grid.toRows)
private def box8141_14_gram13_run96 : Option (Grid 12) := box8141_14_gram13_run96Rows.map Grid.ofRows
private theorem box8141_14_gram13_run96_eq : (box8141_14_gram13_run64.bind (run row8141Orientation.signs 17 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a6719671607140712190)) = box8141_14_gram13_run96 := by decide +kernel

private theorem box8141_14_gram13_run : box8141_14_gram12_left.bind (run row8141Orientation.signs 113 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a1849864816476b1a2b1a6719671b26172402140a1b8a49896b76194a1849864816496b176b1a9b8a49896b793b7b276a1b56194986496b176b1b3714071b370a9b8519896b790b761949864b17396b176b1b071b37096b7b19776b1b071b19881646194986496b181b951b8b1735190b370b071b198b098b097504280914091964190419031) = box8141_14_gram13_run96 :=
  run_from_eq row8141Orientation.signs 32 81 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a1849864816476b1a2b1a6719671b26172402140a1b8a49896b76194a1849864816496b176b1a9b8a49896b793b7b276a1b56194986496b176b1b3714071b370a9b8519896b790b761949864b17396b176b1b071b37096b7b19776b1b071b19881646194986496b181b951b8b1735190b370b071b198b098b097504280914091964190419031 box8141_14_gram13_run0_eq (run_from_eq row8141Orientation.signs 32 49 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a1849864816476b1a2b1a6719671b26172402140a1b8a49896b76194a1849864816496b176b1a9b8a49896b793b7b276a1b56194986496b176b1b3714071b370a9b8519896b7 box8141_14_gram13_run32_eq (run_from_eq row8141Orientation.signs 32 17 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a18498648164 box8141_14_gram13_run64_eq (box8141_14_gram13_run96_eq)))

private def box8141_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram13_run96 0 0 1 7 (75822043950544) false).map Grid.toRows)
private def box8141_14_gram13_left : Option (Grid 12) := box8141_14_gram13_leftRows.map Grid.ofRows
private theorem box8141_14_gram13_left_eq : splitChild? row8141Orientation.signs box8141_14_gram13_run96 0 0 1 7 (75822043950544) false = box8141_14_gram13_left := by decide +kernel

private def box8141_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram13_run96 0 0 1 7 (75822043950544) true).map Grid.toRows)
private def box8141_14_gram13_right : Option (Grid 12) := box8141_14_gram13_rightRows.map Grid.ofRows
private theorem box8141_14_gram13_right_eq : splitChild? row8141Orientation.signs box8141_14_gram13_run96 0 0 1 7 (75822043950544) true = box8141_14_gram13_right := by decide +kernel

private def box8141_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram13_left.bind (run row8141Orientation.signs 2 0x73919371))).map Grid.toRows)
private def box8141_14_gram14_run0 : Option (Grid 12) := box8141_14_gram14_run0Rows.map Grid.ofRows
private theorem box8141_14_gram14_run0_eq : (box8141_14_gram13_left.bind (run row8141Orientation.signs 2 0x73919371)) = box8141_14_gram14_run0 := by decide +kernel

private theorem box8141_14_gram14_run : box8141_14_gram13_left.bind (run row8141Orientation.signs 2 0x73919371) = box8141_14_gram14_run0 :=
  box8141_14_gram14_run0_eq

def box8141_14_gram14 : Tree 12 := .close 2 0x73919371
private theorem box8141_14_gram14_checked : box8141_14_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram14_run (by decide +kernel)

private def box8141_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram13_right.bind (run row8141Orientation.signs 11 0xa0848074a062a67160714071703187a074a0a470a170))).map Grid.toRows)
private def box8141_14_gram15_run0 : Option (Grid 12) := box8141_14_gram15_run0Rows.map Grid.ofRows
private theorem box8141_14_gram15_run0_eq : (box8141_14_gram13_right.bind (run row8141Orientation.signs 11 0xa0848074a062a67160714071703187a074a0a470a170)) = box8141_14_gram15_run0 := by decide +kernel

private theorem box8141_14_gram15_run : box8141_14_gram13_right.bind (run row8141Orientation.signs 11 0xa0848074a062a67160714071703187a074a0a470a170) = box8141_14_gram15_run0 :=
  box8141_14_gram15_run0_eq

def box8141_14_gram15 : Tree 12 := .close 11 0xa0848074a062a67160714071703187a074a0a470a170
private theorem box8141_14_gram15_checked : box8141_14_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram15_run (by decide +kernel)

def box8141_14_gram13 : Tree 12 := .split 113 0x76b974a896b780a7a4866194a684a174a074a062a2b1ba71a671967160714071219087b976b974a896b7a187a486b27692a56194a684a18498648164a2b172b18091a6719671b261217087b976b9a9b896b772b6a486b2a56194a684a1849864816476b1a2b1a6719671b26172402140a1b8a49896b76194a1849864816496b176b1a9b8a49896b793b7b276a1b56194986496b176b1b3714071b370a9b8519896b790b761949864b17396b176b1b071b37096b7b19776b1b071b19881646194986496b181b951b8b1735190b370b071b198b098b097504280914091964190419031 1 7 (75822043950544) box8141_14_gram14 box8141_14_gram15
private theorem box8141_14_gram13_checked : box8141_14_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram13_run box8141_14_gram13_left_eq box8141_14_gram13_right_eq box8141_14_gram14_checked box8141_14_gram15_checked

private def box8141_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram12_right.bind (run row8141Orientation.signs 12 0xb173b370b0716370b098b0628062607176b1b19751948091))).map Grid.toRows)
private def box8141_14_gram16_run0 : Option (Grid 12) := box8141_14_gram16_run0Rows.map Grid.ofRows
private theorem box8141_14_gram16_run0_eq : (box8141_14_gram12_right.bind (run row8141Orientation.signs 12 0xb173b370b0716370b098b0628062607176b1b19751948091)) = box8141_14_gram16_run0 := by decide +kernel

private theorem box8141_14_gram16_run : box8141_14_gram12_right.bind (run row8141Orientation.signs 12 0xb173b370b0716370b098b0628062607176b1b19751948091) = box8141_14_gram16_run0 :=
  box8141_14_gram16_run0_eq

private def box8141_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram16_run0 0 0 1 7 (75822043950544) false).map Grid.toRows)
private def box8141_14_gram16_left : Option (Grid 12) := box8141_14_gram16_leftRows.map Grid.ofRows
private theorem box8141_14_gram16_left_eq : splitChild? row8141Orientation.signs box8141_14_gram16_run0 0 0 1 7 (75822043950544) false = box8141_14_gram16_left := by decide +kernel

private def box8141_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram16_run0 0 0 1 7 (75822043950544) true).map Grid.toRows)
private def box8141_14_gram16_right : Option (Grid 12) := box8141_14_gram16_rightRows.map Grid.ofRows
private theorem box8141_14_gram16_right_eq : splitChild? row8141Orientation.signs box8141_14_gram16_run0 0 0 1 7 (75822043950544) true = box8141_14_gram16_right := by decide +kernel

private def box8141_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram16_left.bind (run row8141Orientation.signs 17 0x96b7b19476b1b471b194b173b471b470b37051b8b194b473b1734371b07140717031))).map Grid.toRows)
private def box8141_14_gram17_run0 : Option (Grid 12) := box8141_14_gram17_run0Rows.map Grid.ofRows
private theorem box8141_14_gram17_run0_eq : (box8141_14_gram16_left.bind (run row8141Orientation.signs 17 0x96b7b19476b1b471b194b173b471b470b37051b8b194b473b1734371b07140717031)) = box8141_14_gram17_run0 := by decide +kernel

private theorem box8141_14_gram17_run : box8141_14_gram16_left.bind (run row8141Orientation.signs 17 0x96b7b19476b1b471b194b173b471b470b37051b8b194b473b1734371b07140717031) = box8141_14_gram17_run0 :=
  box8141_14_gram17_run0_eq

private def box8141_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram17_run0 0 0 1 9 (119464935615120) false).map Grid.toRows)
private def box8141_14_gram17_left : Option (Grid 12) := box8141_14_gram17_leftRows.map Grid.ofRows
private theorem box8141_14_gram17_left_eq : splitChild? row8141Orientation.signs box8141_14_gram17_run0 0 0 1 9 (119464935615120) false = box8141_14_gram17_left := by decide +kernel

private def box8141_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram17_run0 0 0 1 9 (119464935615120) true).map Grid.toRows)
private def box8141_14_gram17_right : Option (Grid 12) := box8141_14_gram17_rightRows.map Grid.ofRows
private theorem box8141_14_gram17_right_eq : splitChild? row8141Orientation.signs box8141_14_gram17_run0 0 0 1 9 (119464935615120) true = box8141_14_gram17_right := by decide +kernel

private def box8141_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram17_left.bind (run row8141Orientation.signs 32 0x60526591967151905198509896b7809561946174607498648164506276b1809196719071407185ba74b974a8509896b7619461746074b864986487648164806276b190b1b4919671b0716071407196b7b19761949674617476b174919031))).map Grid.toRows)
private def box8141_14_gram18_run0 : Option (Grid 12) := box8141_14_gram18_run0Rows.map Grid.ofRows
private theorem box8141_14_gram18_run0_eq : (box8141_14_gram17_left.bind (run row8141Orientation.signs 32 0x60526591967151905198509896b7809561946174607498648164506276b1809196719071407185ba74b974a8509896b7619461746074b864986487648164806276b190b1b4919671b0716071407196b7b19761949674617476b174919031)) = box8141_14_gram18_run0 := by decide +kernel

private def box8141_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram18_run0.bind (run row8141Orientation.signs 15 0x60526591967151905198509896b7809561946174607498648164506276b1))).map Grid.toRows)
private def box8141_14_gram18_run32 : Option (Grid 12) := box8141_14_gram18_run32Rows.map Grid.ofRows
private theorem box8141_14_gram18_run32_eq : (box8141_14_gram18_run0.bind (run row8141Orientation.signs 15 0x60526591967151905198509896b7809561946174607498648164506276b1)) = box8141_14_gram18_run32 := by decide +kernel

private theorem box8141_14_gram18_run : box8141_14_gram17_left.bind (run row8141Orientation.signs 47 0x60526591967151905198509896b7809561946174607498648164506276b1809196719071407185ba74b974a8509896b7619461746074b864986487648164806276b190b1b4919671b0716071407196b7b19761949674617476b174919031) = box8141_14_gram18_run32 :=
  run_from_eq row8141Orientation.signs 32 15 0x60526591967151905198509896b7809561946174607498648164506276b1809196719071407185ba74b974a8509896b7619461746074b864986487648164806276b190b1b4919671b0716071407196b7b19761949674617476b174919031 box8141_14_gram18_run0_eq (box8141_14_gram18_run32_eq)

def box8141_14_gram18 : Tree 12 := .close 47 0x60526591967151905198509896b7809561946174607498648164506276b1809196719071407185ba74b974a8509896b7619461746074b864986487648164806276b190b1b4919671b0716071407196b7b19761949674617476b174919031
private theorem box8141_14_gram18_checked : box8141_14_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram18_run (by decide +kernel)

private def box8141_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram17_right.bind (run row8141Orientation.signs 2 0xb1946194))).map Grid.toRows)
private def box8141_14_gram19_run0 : Option (Grid 12) := box8141_14_gram19_run0Rows.map Grid.ofRows
private theorem box8141_14_gram19_run0_eq : (box8141_14_gram17_right.bind (run row8141Orientation.signs 2 0xb1946194)) = box8141_14_gram19_run0 := by decide +kernel

private theorem box8141_14_gram19_run : box8141_14_gram17_right.bind (run row8141Orientation.signs 2 0xb1946194) = box8141_14_gram19_run0 :=
  box8141_14_gram19_run0_eq

private def box8141_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram19_run0 0 0 1 7 (72461780972556) false).map Grid.toRows)
private def box8141_14_gram19_left : Option (Grid 12) := box8141_14_gram19_leftRows.map Grid.ofRows
private theorem box8141_14_gram19_left_eq : splitChild? row8141Orientation.signs box8141_14_gram19_run0 0 0 1 7 (72461780972556) false = box8141_14_gram19_left := by decide +kernel

private def box8141_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram19_run0 0 0 1 7 (72461780972556) true).map Grid.toRows)
private def box8141_14_gram19_right : Option (Grid 12) := box8141_14_gram19_rightRows.map Grid.ofRows
private theorem box8141_14_gram19_right_eq : splitChild? row8141Orientation.signs box8141_14_gram19_run0 0 0 1 7 (72461780972556) true = box8141_14_gram19_right := by decide +kernel

private def box8141_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram19_left.bind (run row8141Orientation.signs 32 0x50b250626591b261519021705198509872b6b2a561949674617460749864a243806250627240324074a896b7a487a387607487648364816476b1809163714371b071907140719041b19796746174b17376b17491607140717031))).map Grid.toRows)
private def box8141_14_gram20_run0 : Option (Grid 12) := box8141_14_gram20_run0Rows.map Grid.ofRows
private theorem box8141_14_gram20_run0_eq : (box8141_14_gram19_left.bind (run row8141Orientation.signs 32 0x50b250626591b261519021705198509872b6b2a561949674617460749864a243806250627240324074a896b7a487a387607487648364816476b1809163714371b071907140719041b19796746174b17376b17491607140717031)) = box8141_14_gram20_run0 := by decide +kernel

private def box8141_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram20_run0.bind (run row8141Orientation.signs 13 0x50b250626591b261519021705198509872b6b2a5619496746174))).map Grid.toRows)
private def box8141_14_gram20_run32 : Option (Grid 12) := box8141_14_gram20_run32Rows.map Grid.ofRows
private theorem box8141_14_gram20_run32_eq : (box8141_14_gram20_run0.bind (run row8141Orientation.signs 13 0x50b250626591b261519021705198509872b6b2a5619496746174)) = box8141_14_gram20_run32 := by decide +kernel

private theorem box8141_14_gram20_run : box8141_14_gram19_left.bind (run row8141Orientation.signs 45 0x50b250626591b261519021705198509872b6b2a561949674617460749864a243806250627240324074a896b7a487a387607487648364816476b1809163714371b071907140719041b19796746174b17376b17491607140717031) = box8141_14_gram20_run32 :=
  run_from_eq row8141Orientation.signs 32 13 0x50b250626591b261519021705198509872b6b2a561949674617460749864a243806250627240324074a896b7a487a387607487648364816476b1809163714371b071907140719041b19796746174b17376b17491607140717031 box8141_14_gram20_run0_eq (box8141_14_gram20_run32_eq)

def box8141_14_gram20 : Tree 12 := .close 45 0x50b250626591b261519021705198509872b6b2a561949674617460749864a243806250627240324074a896b7a487a387607487648364816476b1809163714371b071907140719041b19796746174b17376b17491607140717031
private theorem box8141_14_gram20_checked : box8141_14_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram20_run (by decide +kernel)

private def box8141_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram19_right.bind (run row8141Orientation.signs 21 0x76b196b7619476b196b76194806276b1607196b782b6b276619476b150b896b7b19776b1907140717031))).map Grid.toRows)
private def box8141_14_gram21_run0 : Option (Grid 12) := box8141_14_gram21_run0Rows.map Grid.ofRows
private theorem box8141_14_gram21_run0_eq : (box8141_14_gram19_right.bind (run row8141Orientation.signs 21 0x76b196b7619476b196b76194806276b1607196b782b6b276619476b150b896b7b19776b1907140717031)) = box8141_14_gram21_run0 := by decide +kernel

private theorem box8141_14_gram21_run : box8141_14_gram19_right.bind (run row8141Orientation.signs 21 0x76b196b7619476b196b76194806276b1607196b782b6b276619476b150b896b7b19776b1907140717031) = box8141_14_gram21_run0 :=
  box8141_14_gram21_run0_eq

private def box8141_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram21_run0 0 0 1 9 (121886027110525) false).map Grid.toRows)
private def box8141_14_gram21_left : Option (Grid 12) := box8141_14_gram21_leftRows.map Grid.ofRows
private theorem box8141_14_gram21_left_eq : splitChild? row8141Orientation.signs box8141_14_gram21_run0 0 0 1 9 (121886027110525) false = box8141_14_gram21_left := by decide +kernel

private def box8141_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram21_run0 0 0 1 9 (121886027110525) true).map Grid.toRows)
private def box8141_14_gram21_right : Option (Grid 12) := box8141_14_gram21_rightRows.map Grid.ofRows
private theorem box8141_14_gram21_right_eq : splitChild? row8141Orientation.signs box8141_14_gram21_run0 0 0 1 9 (121886027110525) true = box8141_14_gram21_right := by decide +kernel

private def box8141_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram21_left.bind (run row8141Orientation.signs 32 0x8095807498648764506265914071519074a85198509896b790b780956174907460749864876481648062506276b1b0716071407176b95098b19761949674617498647491809196419041))).map Grid.toRows)
private def box8141_14_gram22_run0 : Option (Grid 12) := box8141_14_gram22_run0Rows.map Grid.ofRows
private theorem box8141_14_gram22_run0_eq : (box8141_14_gram21_left.bind (run row8141Orientation.signs 32 0x8095807498648764506265914071519074a85198509896b790b780956174907460749864876481648062506276b1b0716071407176b95098b19761949674617498647491809196419041)) = box8141_14_gram22_run0 := by decide +kernel

private def box8141_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram22_run0.bind (run row8141Orientation.signs 5 0x80958074986487645062))).map Grid.toRows)
private def box8141_14_gram22_run32 : Option (Grid 12) := box8141_14_gram22_run32Rows.map Grid.ofRows
private theorem box8141_14_gram22_run32_eq : (box8141_14_gram22_run0.bind (run row8141Orientation.signs 5 0x80958074986487645062)) = box8141_14_gram22_run32 := by decide +kernel

private theorem box8141_14_gram22_run : box8141_14_gram21_left.bind (run row8141Orientation.signs 37 0x8095807498648764506265914071519074a85198509896b790b780956174907460749864876481648062506276b1b0716071407176b95098b19761949674617498647491809196419041) = box8141_14_gram22_run32 :=
  run_from_eq row8141Orientation.signs 32 5 0x8095807498648764506265914071519074a85198509896b790b780956174907460749864876481648062506276b1b0716071407176b95098b19761949674617498647491809196419041 box8141_14_gram22_run0_eq (box8141_14_gram22_run32_eq)

def box8141_14_gram22 : Tree 12 := .close 37 0x8095807498648764506265914071519074a85198509896b790b780956174907460749864876481648062506276b1b0716071407176b95098b19761949674617498647491809196419041
private theorem box8141_14_gram22_checked : box8141_14_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram22_run (by decide +kernel)

private def box8141_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram21_right.bind (run row8141Orientation.signs 11 0x5198a184986481649641619496b776b1b197b1947491))).map Grid.toRows)
private def box8141_14_gram23_run0 : Option (Grid 12) := box8141_14_gram23_run0Rows.map Grid.ofRows
private theorem box8141_14_gram23_run0_eq : (box8141_14_gram21_right.bind (run row8141Orientation.signs 11 0x5198a184986481649641619496b776b1b197b1947491)) = box8141_14_gram23_run0 := by decide +kernel

private theorem box8141_14_gram23_run : box8141_14_gram21_right.bind (run row8141Orientation.signs 11 0x5198a184986481649641619496b776b1b197b1947491) = box8141_14_gram23_run0 :=
  box8141_14_gram23_run0_eq

private def box8141_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram23_run0 0 0 1 7 (74141912461550) false).map Grid.toRows)
private def box8141_14_gram23_left : Option (Grid 12) := box8141_14_gram23_leftRows.map Grid.ofRows
private theorem box8141_14_gram23_left_eq : splitChild? row8141Orientation.signs box8141_14_gram23_run0 0 0 1 7 (74141912461550) false = box8141_14_gram23_left := by decide +kernel

private def box8141_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram23_run0 0 0 1 7 (74141912461550) true).map Grid.toRows)
private def box8141_14_gram23_right : Option (Grid 12) := box8141_14_gram23_rightRows.map Grid.ofRows
private theorem box8141_14_gram23_right_eq : splitChild? row8141Orientation.signs box8141_14_gram23_run0 0 0 1 7 (74141912461550) true = box8141_14_gram23_right := by decide +kernel

private def box8141_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram23_left.bind (run row8141Orientation.signs 13 0x712072b621b6b2a5617476b1a2b1ba712140a1b8b197a1b57491))).map Grid.toRows)
private def box8141_14_gram24_run0 : Option (Grid 12) := box8141_14_gram24_run0Rows.map Grid.ofRows
private theorem box8141_14_gram24_run0_eq : (box8141_14_gram23_left.bind (run row8141Orientation.signs 13 0x712072b621b6b2a5617476b1a2b1ba712140a1b8b197a1b57491)) = box8141_14_gram24_run0 := by decide +kernel

private theorem box8141_14_gram24_run : box8141_14_gram23_left.bind (run row8141Orientation.signs 13 0x712072b621b6b2a5617476b1a2b1ba712140a1b8b197a1b57491) = box8141_14_gram24_run0 :=
  box8141_14_gram24_run0_eq

def box8141_14_gram24 : Tree 12 := .close 13 0x712072b621b6b2a5617476b1a2b1ba712140a1b8b197a1b57491
private theorem box8141_14_gram24_checked : box8141_14_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram24_run (by decide +kernel)

private def box8141_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram23_right.bind (run row8141Orientation.signs 29 0x219551b2b2619241217072b6b2a5a271a1b8a17021707240a0b8a073b07180717261b197a387a3748764836476b1749180916371437190717031))).map Grid.toRows)
private def box8141_14_gram25_run0 : Option (Grid 12) := box8141_14_gram25_run0Rows.map Grid.ofRows
private theorem box8141_14_gram25_run0_eq : (box8141_14_gram23_right.bind (run row8141Orientation.signs 29 0x219551b2b2619241217072b6b2a5a271a1b8a17021707240a0b8a073b07180717261b197a387a3748764836476b1749180916371437190717031)) = box8141_14_gram25_run0 := by decide +kernel

private theorem box8141_14_gram25_run : box8141_14_gram23_right.bind (run row8141Orientation.signs 29 0x219551b2b2619241217072b6b2a5a271a1b8a17021707240a0b8a073b07180717261b197a387a3748764836476b1749180916371437190717031) = box8141_14_gram25_run0 :=
  box8141_14_gram25_run0_eq

def box8141_14_gram25 : Tree 12 := .close 29 0x219551b2b2619241217072b6b2a5a271a1b8a17021707240a0b8a073b07180717261b197a387a3748764836476b1749180916371437190717031
private theorem box8141_14_gram25_checked : box8141_14_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram25_run (by decide +kernel)

def box8141_14_gram23 : Tree 12 := .split 11 0x5198a184986481649641619496b776b1b197b1947491 1 7 (74141912461550) box8141_14_gram24 box8141_14_gram25
private theorem box8141_14_gram23_checked : box8141_14_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram23_run box8141_14_gram23_left_eq box8141_14_gram23_right_eq box8141_14_gram24_checked box8141_14_gram25_checked

def box8141_14_gram21 : Tree 12 := .split 21 0x76b196b7619476b196b76194806276b1607196b782b6b276619476b150b896b7b19776b1907140717031 1 9 (121886027110525) box8141_14_gram22 box8141_14_gram23
private theorem box8141_14_gram21_checked : box8141_14_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram21_run box8141_14_gram21_left_eq box8141_14_gram21_right_eq box8141_14_gram22_checked box8141_14_gram23_checked

def box8141_14_gram19 : Tree 12 := .split 2 0xb1946194 1 7 (72461780972556) box8141_14_gram20 box8141_14_gram21
private theorem box8141_14_gram19_checked : box8141_14_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram19_run box8141_14_gram19_left_eq box8141_14_gram19_right_eq box8141_14_gram20_checked box8141_14_gram21_checked

def box8141_14_gram17 : Tree 12 := .split 17 0x96b7b19476b1b471b194b173b471b470b37051b8b194b473b1734371b07140717031 1 9 (119464935615120) box8141_14_gram18 box8141_14_gram19
private theorem box8141_14_gram17_checked : box8141_14_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram17_run box8141_14_gram17_left_eq box8141_14_gram17_right_eq box8141_14_gram18_checked box8141_14_gram19_checked

private def box8141_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram16_right.bind (run row8141Orientation.signs 15 0xb194b173b471b470b37051b8b197b097b1948174b4734371907140717031))).map Grid.toRows)
private def box8141_14_gram26_run0 : Option (Grid 12) := box8141_14_gram26_run0Rows.map Grid.ofRows
private theorem box8141_14_gram26_run0_eq : (box8141_14_gram16_right.bind (run row8141Orientation.signs 15 0xb194b173b471b470b37051b8b197b097b1948174b4734371907140717031)) = box8141_14_gram26_run0 := by decide +kernel

private theorem box8141_14_gram26_run : box8141_14_gram16_right.bind (run row8141Orientation.signs 15 0xb194b173b471b470b37051b8b197b097b1948174b4734371907140717031) = box8141_14_gram26_run0 :=
  box8141_14_gram26_run0_eq

private def box8141_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram26_run0 0 0 1 9 (119464935615120) false).map Grid.toRows)
private def box8141_14_gram26_left : Option (Grid 12) := box8141_14_gram26_leftRows.map Grid.ofRows
private theorem box8141_14_gram26_left_eq : splitChild? row8141Orientation.signs box8141_14_gram26_run0 0 0 1 9 (119464935615120) false = box8141_14_gram26_left := by decide +kernel

private def box8141_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram26_run0 0 0 1 9 (119464935615120) true).map Grid.toRows)
private def box8141_14_gram26_right : Option (Grid 12) := box8141_14_gram26_rightRows.map Grid.ofRows
private theorem box8141_14_gram26_right_eq : splitChild? row8141Orientation.signs box8141_14_gram26_run0 0 0 1 9 (119464935615120) true = box8141_14_gram26_right := by decide +kernel

private def box8141_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram26_left.bind (run row8141Orientation.signs 5 0x8164619496b7b19476b1))).map Grid.toRows)
private def box8141_14_gram27_run0 : Option (Grid 12) := box8141_14_gram27_run0Rows.map Grid.ofRows
private theorem box8141_14_gram27_run0_eq : (box8141_14_gram26_left.bind (run row8141Orientation.signs 5 0x8164619496b7b19476b1)) = box8141_14_gram27_run0 := by decide +kernel

private theorem box8141_14_gram27_run : box8141_14_gram26_left.bind (run row8141Orientation.signs 5 0x8164619496b7b19476b1) = box8141_14_gram27_run0 :=
  box8141_14_gram27_run0_eq

private def box8141_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram27_run0 0 0 1 7 (79182306928532) false).map Grid.toRows)
private def box8141_14_gram27_left : Option (Grid 12) := box8141_14_gram27_leftRows.map Grid.ofRows
private theorem box8141_14_gram27_left_eq : splitChild? row8141Orientation.signs box8141_14_gram27_run0 0 0 1 7 (79182306928532) false = box8141_14_gram27_left := by decide +kernel

private def box8141_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram27_run0 0 0 1 7 (79182306928532) true).map Grid.toRows)
private def box8141_14_gram27_right : Option (Grid 12) := box8141_14_gram27_rightRows.map Grid.ofRows
private theorem box8141_14_gram27_right_eq : splitChild? row8141Orientation.signs box8141_14_gram27_run0 0 0 1 7 (79182306928532) true = box8141_14_gram27_right := by decide +kernel

private def box8141_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram27_left.bind (run row8141Orientation.signs 32 0x219551b2b261926151902170724074a872b6b2a5619461748764a243324074b974a896b790b7a487a3878764836476b1b491837163714371b071407150b8b197b17374918091))).map Grid.toRows)
private def box8141_14_gram28_run0 : Option (Grid 12) := box8141_14_gram28_run0Rows.map Grid.ofRows
private theorem box8141_14_gram28_run0_eq : (box8141_14_gram27_left.bind (run row8141Orientation.signs 32 0x219551b2b261926151902170724074a872b6b2a5619461748764a243324074b974a896b790b7a487a3878764836476b1b491837163714371b071407150b8b197b17374918091)) = box8141_14_gram28_run0 := by decide +kernel

private def box8141_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram28_run0.bind (run row8141Orientation.signs 3 0x219551b2b261))).map Grid.toRows)
private def box8141_14_gram28_run32 : Option (Grid 12) := box8141_14_gram28_run32Rows.map Grid.ofRows
private theorem box8141_14_gram28_run32_eq : (box8141_14_gram28_run0.bind (run row8141Orientation.signs 3 0x219551b2b261)) = box8141_14_gram28_run32 := by decide +kernel

private theorem box8141_14_gram28_run : box8141_14_gram27_left.bind (run row8141Orientation.signs 35 0x219551b2b261926151902170724074a872b6b2a5619461748764a243324074b974a896b790b7a487a3878764836476b1b491837163714371b071407150b8b197b17374918091) = box8141_14_gram28_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x219551b2b261926151902170724074a872b6b2a5619461748764a243324074b974a896b790b7a487a3878764836476b1b491837163714371b071407150b8b197b17374918091 box8141_14_gram28_run0_eq (box8141_14_gram28_run32_eq)

def box8141_14_gram28 : Tree 12 := .close 35 0x219551b2b261926151902170724074a872b6b2a5619461748764a243324074b974a896b790b7a487a3878764836476b1b491837163714371b071407150b8b197b17374918091
private theorem box8141_14_gram28_checked : box8141_14_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram28_run (by decide +kernel)

private def box8141_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram27_right.bind (run row8141Orientation.signs 2 0xb1737031))).map Grid.toRows)
private def box8141_14_gram29_run0 : Option (Grid 12) := box8141_14_gram29_run0Rows.map Grid.ofRows
private theorem box8141_14_gram29_run0_eq : (box8141_14_gram27_right.bind (run row8141Orientation.signs 2 0xb1737031)) = box8141_14_gram29_run0 := by decide +kernel

private theorem box8141_14_gram29_run : box8141_14_gram27_right.bind (run row8141Orientation.signs 2 0xb1737031) = box8141_14_gram29_run0 :=
  box8141_14_gram29_run0_eq

private def box8141_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram29_run0 0 0 1 9 (117043844119715) false).map Grid.toRows)
private def box8141_14_gram29_left : Option (Grid 12) := box8141_14_gram29_leftRows.map Grid.ofRows
private theorem box8141_14_gram29_left_eq : splitChild? row8141Orientation.signs box8141_14_gram29_run0 0 0 1 9 (117043844119715) false = box8141_14_gram29_left := by decide +kernel

private def box8141_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram29_run0 0 0 1 9 (117043844119715) true).map Grid.toRows)
private def box8141_14_gram29_right : Option (Grid 12) := box8141_14_gram29_rightRows.map Grid.ofRows
private theorem box8141_14_gram29_right_eq : splitChild? row8141Orientation.signs box8141_14_gram29_run0 0 0 1 9 (117043844119715) true = box8141_14_gram29_right := by decide +kernel

private def box8141_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram29_left.bind (run row8141Orientation.signs 13 0xa18481646194519896b7986476b1619496b776b19641b194b491))).map Grid.toRows)
private def box8141_14_gram30_run0 : Option (Grid 12) := box8141_14_gram30_run0Rows.map Grid.ofRows
private theorem box8141_14_gram30_run0_eq : (box8141_14_gram29_left.bind (run row8141Orientation.signs 13 0xa18481646194519896b7986476b1619496b776b19641b194b491)) = box8141_14_gram30_run0 := by decide +kernel

private theorem box8141_14_gram30_run : box8141_14_gram29_left.bind (run row8141Orientation.signs 13 0xa18481646194519896b7986476b1619496b776b19641b194b491) = box8141_14_gram30_run0 :=
  box8141_14_gram30_run0_eq

private def box8141_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram30_run0 0 0 1 7 (80862438417526) false).map Grid.toRows)
private def box8141_14_gram30_left : Option (Grid 12) := box8141_14_gram30_leftRows.map Grid.ofRows
private theorem box8141_14_gram30_left_eq : splitChild? row8141Orientation.signs box8141_14_gram30_run0 0 0 1 7 (80862438417526) false = box8141_14_gram30_left := by decide +kernel

private def box8141_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram30_run0 0 0 1 7 (80862438417526) true).map Grid.toRows)
private def box8141_14_gram30_right : Option (Grid 12) := box8141_14_gram30_rightRows.map Grid.ofRows
private theorem box8141_14_gram30_right_eq : splitChild? row8141Orientation.signs box8141_14_gram30_run0 0 0 1 7 (80862438417526) true = box8141_14_gram30_right := by decide +kernel

private def box8141_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram30_left.bind (run row8141Orientation.signs 20 0x742074a872b642b6b2a5876476b1a2b1b491ba71407121707240a1b8b197b276a1b5749140717031))).map Grid.toRows)
private def box8141_14_gram31_run0 : Option (Grid 12) := box8141_14_gram31_run0Rows.map Grid.ofRows
private theorem box8141_14_gram31_run0_eq : (box8141_14_gram30_left.bind (run row8141Orientation.signs 20 0x742074a872b642b6b2a5876476b1a2b1b491ba71407121707240a1b8b197b276a1b5749140717031)) = box8141_14_gram31_run0 := by decide +kernel

private theorem box8141_14_gram31_run : box8141_14_gram30_left.bind (run row8141Orientation.signs 20 0x742074a872b642b6b2a5876476b1a2b1b491ba71407121707240a1b8b197b276a1b5749140717031) = box8141_14_gram31_run0 :=
  box8141_14_gram31_run0_eq

def box8141_14_gram31 : Tree 12 := .close 20 0x742074a872b642b6b2a5876476b1a2b1b491ba71407121707240a1b8b197b276a1b5749140717031
private theorem box8141_14_gram31_checked : box8141_14_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram31_run (by decide +kernel)

private def box8141_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram30_right.bind (run row8141Orientation.signs 20 0x72412170724074a872b642b6b2a5876476b1a2b1b491ba7140712170a1b8b197a1b5749172617031))).map Grid.toRows)
private def box8141_14_gram32_run0 : Option (Grid 12) := box8141_14_gram32_run0Rows.map Grid.ofRows
private theorem box8141_14_gram32_run0_eq : (box8141_14_gram30_right.bind (run row8141Orientation.signs 20 0x72412170724074a872b642b6b2a5876476b1a2b1b491ba7140712170a1b8b197a1b5749172617031)) = box8141_14_gram32_run0 := by decide +kernel

private theorem box8141_14_gram32_run : box8141_14_gram30_right.bind (run row8141Orientation.signs 20 0x72412170724074a872b642b6b2a5876476b1a2b1b491ba7140712170a1b8b197a1b5749172617031) = box8141_14_gram32_run0 :=
  box8141_14_gram32_run0_eq

def box8141_14_gram32 : Tree 12 := .close 20 0x72412170724074a872b642b6b2a5876476b1a2b1b491ba7140712170a1b8b197a1b5749172617031
private theorem box8141_14_gram32_checked : box8141_14_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram32_run (by decide +kernel)

def box8141_14_gram30 : Tree 12 := .split 13 0xa18481646194519896b7986476b1619496b776b19641b194b491 1 7 (80862438417526) box8141_14_gram31 box8141_14_gram32
private theorem box8141_14_gram30_checked : box8141_14_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram30_run box8141_14_gram30_left_eq box8141_14_gram30_right_eq box8141_14_gram31_checked box8141_14_gram32_checked

private def box8141_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram29_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5a295219551b292b1a271b2612170724072b6b2a5a243a971a471a371a1b8a1b5a184816451986194986496b151903240b197b194b49174915091409190719641))).map Grid.toRows)
private def box8141_14_gram33_run0 : Option (Grid 12) := box8141_14_gram33_run0Rows.map Grid.ofRows
private theorem box8141_14_gram33_run0_eq : (box8141_14_gram29_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5a295219551b292b1a271b2612170724072b6b2a5a243a971a471a371a1b8a1b5a184816451986194986496b151903240b197b194b49174915091409190719641)) = box8141_14_gram33_run0 := by decide +kernel

private def box8141_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram33_run0.bind (run row8141Orientation.signs 3 0x721072b6b2a5))).map Grid.toRows)
private def box8141_14_gram33_run32 : Option (Grid 12) := box8141_14_gram33_run32Rows.map Grid.ofRows
private theorem box8141_14_gram33_run32_eq : (box8141_14_gram33_run0.bind (run row8141Orientation.signs 3 0x721072b6b2a5)) = box8141_14_gram33_run32 := by decide +kernel

private theorem box8141_14_gram33_run : box8141_14_gram29_right.bind (run row8141Orientation.signs 35 0x721072b6b2a5a295219551b292b1a271b2612170724072b6b2a5a243a971a471a371a1b8a1b5a184816451986194986496b151903240b197b194b49174915091409190719641) = box8141_14_gram33_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x721072b6b2a5a295219551b292b1a271b2612170724072b6b2a5a243a971a471a371a1b8a1b5a184816451986194986496b151903240b197b194b49174915091409190719641 box8141_14_gram33_run0_eq (box8141_14_gram33_run32_eq)

def box8141_14_gram33 : Tree 12 := .close 35 0x721072b6b2a5a295219551b292b1a271b2612170724072b6b2a5a243a971a471a371a1b8a1b5a184816451986194986496b151903240b197b194b49174915091409190719641
private theorem box8141_14_gram33_checked : box8141_14_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram33_run (by decide +kernel)

def box8141_14_gram29 : Tree 12 := .split 2 0xb1737031 1 9 (117043844119715) box8141_14_gram30 box8141_14_gram33
private theorem box8141_14_gram29_checked : box8141_14_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram29_run box8141_14_gram29_left_eq box8141_14_gram29_right_eq box8141_14_gram30_checked box8141_14_gram33_checked

def box8141_14_gram27 : Tree 12 := .split 5 0x8164619496b7b19476b1 1 7 (79182306928532) box8141_14_gram28 box8141_14_gram29
private theorem box8141_14_gram27_checked : box8141_14_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram27_run box8141_14_gram27_left_eq box8141_14_gram27_right_eq box8141_14_gram28_checked box8141_14_gram29_checked

private def box8141_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram26_right.bind (run row8141Orientation.signs 9 0x816476b1619496b7b197b19476b1b4917491))).map Grid.toRows)
private def box8141_14_gram34_run0 : Option (Grid 12) := box8141_14_gram34_run0Rows.map Grid.ofRows
private theorem box8141_14_gram34_run0_eq : (box8141_14_gram26_right.bind (run row8141Orientation.signs 9 0x816476b1619496b7b197b19476b1b4917491)) = box8141_14_gram34_run0 := by decide +kernel

private theorem box8141_14_gram34_run : box8141_14_gram26_right.bind (run row8141Orientation.signs 9 0x816476b1619496b7b197b19476b1b4917491) = box8141_14_gram34_run0 :=
  box8141_14_gram34_run0_eq

private def box8141_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram34_run0 0 0 1 7 (79182306928532) false).map Grid.toRows)
private def box8141_14_gram34_left : Option (Grid 12) := box8141_14_gram34_leftRows.map Grid.ofRows
private theorem box8141_14_gram34_left_eq : splitChild? row8141Orientation.signs box8141_14_gram34_run0 0 0 1 7 (79182306928532) false = box8141_14_gram34_left := by decide +kernel

private def box8141_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram34_run0 0 0 1 7 (79182306928532) true).map Grid.toRows)
private def box8141_14_gram34_right : Option (Grid 12) := box8141_14_gram34_rightRows.map Grid.ofRows
private theorem box8141_14_gram34_right_eq : splitChild? row8141Orientation.signs box8141_14_gram34_run0 0 0 1 7 (79182306928532) true = box8141_14_gram34_right := by decide +kernel

private def box8141_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram34_left.bind (run row8141Orientation.signs 3 0xb19740717031))).map Grid.toRows)
private def box8141_14_gram35_run0 : Option (Grid 12) := box8141_14_gram35_run0Rows.map Grid.ofRows
private theorem box8141_14_gram35_run0_eq : (box8141_14_gram34_left.bind (run row8141Orientation.signs 3 0xb19740717031)) = box8141_14_gram35_run0 := by decide +kernel

private theorem box8141_14_gram35_run : box8141_14_gram34_left.bind (run row8141Orientation.signs 3 0xb19740717031) = box8141_14_gram35_run0 :=
  box8141_14_gram35_run0_eq

private def box8141_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram35_run0 0 0 1 9 (121886027110525) false).map Grid.toRows)
private def box8141_14_gram35_left : Option (Grid 12) := box8141_14_gram35_leftRows.map Grid.ofRows
private theorem box8141_14_gram35_left_eq : splitChild? row8141Orientation.signs box8141_14_gram35_run0 0 0 1 9 (121886027110525) false = box8141_14_gram35_left := by decide +kernel

private def box8141_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram35_run0 0 0 1 9 (121886027110525) true).map Grid.toRows)
private def box8141_14_gram35_right : Option (Grid 12) := box8141_14_gram35_rightRows.map Grid.ofRows
private theorem box8141_14_gram35_right_eq : splitChild? row8141Orientation.signs box8141_14_gram35_run0 0 0 1 9 (121886027110525) true = box8141_14_gram35_right := by decide +kernel

private def box8141_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram35_left.bind (run row8141Orientation.signs 14 0x5198a18498648164619496b776b19641619496b776b1b19461949041))).map Grid.toRows)
private def box8141_14_gram36_run0 : Option (Grid 12) := box8141_14_gram36_run0Rows.map Grid.ofRows
private theorem box8141_14_gram36_run0_eq : (box8141_14_gram35_left.bind (run row8141Orientation.signs 14 0x5198a18498648164619496b776b19641619496b776b1b19461949041)) = box8141_14_gram36_run0 := by decide +kernel

private theorem box8141_14_gram36_run : box8141_14_gram35_left.bind (run row8141Orientation.signs 14 0x5198a18498648164619496b776b19641619496b776b1b19461949041) = box8141_14_gram36_run0 :=
  box8141_14_gram36_run0_eq

private def box8141_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram36_run0 0 0 1 7 (77502175439538) false).map Grid.toRows)
private def box8141_14_gram36_left : Option (Grid 12) := box8141_14_gram36_leftRows.map Grid.ofRows
private theorem box8141_14_gram36_left_eq : splitChild? row8141Orientation.signs box8141_14_gram36_run0 0 0 1 7 (77502175439538) false = box8141_14_gram36_left := by decide +kernel

private def box8141_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram36_run0 0 0 1 7 (77502175439538) true).map Grid.toRows)
private def box8141_14_gram36_right : Option (Grid 12) := box8141_14_gram36_rightRows.map Grid.ofRows
private theorem box8141_14_gram36_right_eq : splitChild? row8141Orientation.signs box8141_14_gram36_run0 0 0 1 7 (77502175439538) true = box8141_14_gram36_right := by decide +kernel

private def box8141_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram36_left.bind (run row8141Orientation.signs 17 0x742074a872b642b6b2a5876476b1a2b1b491ba7140712140a1b8b197a1b574917031))).map Grid.toRows)
private def box8141_14_gram37_run0 : Option (Grid 12) := box8141_14_gram37_run0Rows.map Grid.ofRows
private theorem box8141_14_gram37_run0_eq : (box8141_14_gram36_left.bind (run row8141Orientation.signs 17 0x742074a872b642b6b2a5876476b1a2b1b491ba7140712140a1b8b197a1b574917031)) = box8141_14_gram37_run0 := by decide +kernel

private theorem box8141_14_gram37_run : box8141_14_gram36_left.bind (run row8141Orientation.signs 17 0x742074a872b642b6b2a5876476b1a2b1b491ba7140712140a1b8b197a1b574917031) = box8141_14_gram37_run0 :=
  box8141_14_gram37_run0_eq

def box8141_14_gram37 : Tree 12 := .close 17 0x742074a872b642b6b2a5876476b1a2b1b491ba7140712140a1b8b197a1b574917031
private theorem box8141_14_gram37_checked : box8141_14_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram37_run (by decide +kernel)

private def box8141_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram36_right.bind (run row8141Orientation.signs 18 0x219551b292b1b2612170724072b6b2a5a2712170a1b8a1b55190b1975091907172617031))).map Grid.toRows)
private def box8141_14_gram38_run0 : Option (Grid 12) := box8141_14_gram38_run0Rows.map Grid.ofRows
private theorem box8141_14_gram38_run0_eq : (box8141_14_gram36_right.bind (run row8141Orientation.signs 18 0x219551b292b1b2612170724072b6b2a5a2712170a1b8a1b55190b1975091907172617031)) = box8141_14_gram38_run0 := by decide +kernel

private theorem box8141_14_gram38_run : box8141_14_gram36_right.bind (run row8141Orientation.signs 18 0x219551b292b1b2612170724072b6b2a5a2712170a1b8a1b55190b1975091907172617031) = box8141_14_gram38_run0 :=
  box8141_14_gram38_run0_eq

def box8141_14_gram38 : Tree 12 := .close 18 0x219551b292b1b2612170724072b6b2a5a2712170a1b8a1b55190b1975091907172617031
private theorem box8141_14_gram38_checked : box8141_14_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram38_run (by decide +kernel)

def box8141_14_gram36 : Tree 12 := .split 14 0x5198a18498648164619496b776b19641619496b776b1b19461949041 1 7 (77502175439538) box8141_14_gram37 box8141_14_gram38
private theorem box8141_14_gram36_checked : box8141_14_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram36_run box8141_14_gram36_left_eq box8141_14_gram36_right_eq box8141_14_gram37_checked box8141_14_gram38_checked

private def box8141_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram35_right.bind (run row8141Orientation.signs 32 0x109551b250b2b192509290424071b261924151902170724074a872b642b6b2a592a55091a971a27151baa1b8a1848764816476b1726190b7a1b5619496b1b491b07151907240214051b8b197b194749140919071))).map Grid.toRows)
private def box8141_14_gram39_run0 : Option (Grid 12) := box8141_14_gram39_run0Rows.map Grid.ofRows
private theorem box8141_14_gram39_run0_eq : (box8141_14_gram35_right.bind (run row8141Orientation.signs 32 0x109551b250b2b192509290424071b261924151902170724074a872b642b6b2a592a55091a971a27151baa1b8a1848764816476b1726190b7a1b5619496b1b491b07151907240214051b8b197b194749140919071)) = box8141_14_gram39_run0 := by decide +kernel

private def box8141_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram39_run0.bind (run row8141Orientation.signs 10 0x109551b250b2b192509290424071b26192415190))).map Grid.toRows)
private def box8141_14_gram39_run32 : Option (Grid 12) := box8141_14_gram39_run32Rows.map Grid.ofRows
private theorem box8141_14_gram39_run32_eq : (box8141_14_gram39_run0.bind (run row8141Orientation.signs 10 0x109551b250b2b192509290424071b26192415190)) = box8141_14_gram39_run32 := by decide +kernel

private theorem box8141_14_gram39_run : box8141_14_gram35_right.bind (run row8141Orientation.signs 42 0x109551b250b2b192509290424071b261924151902170724074a872b642b6b2a592a55091a971a27151baa1b8a1848764816476b1726190b7a1b5619496b1b491b07151907240214051b8b197b194749140919071) = box8141_14_gram39_run32 :=
  run_from_eq row8141Orientation.signs 32 10 0x109551b250b2b192509290424071b261924151902170724074a872b642b6b2a592a55091a971a27151baa1b8a1848764816476b1726190b7a1b5619496b1b491b07151907240214051b8b197b194749140919071 box8141_14_gram39_run0_eq (box8141_14_gram39_run32_eq)

def box8141_14_gram39 : Tree 12 := .close 42 0x109551b250b2b192509290424071b261924151902170724074a872b642b6b2a592a55091a971a27151baa1b8a1848764816476b1726190b7a1b5619496b1b491b07151907240214051b8b197b194749140919071
private theorem box8141_14_gram39_checked : box8141_14_gram39.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram39_run (by decide +kernel)

def box8141_14_gram35 : Tree 12 := .split 3 0xb19740717031 1 9 (121886027110525) box8141_14_gram36 box8141_14_gram39
private theorem box8141_14_gram35_checked : box8141_14_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram35_run box8141_14_gram35_left_eq box8141_14_gram35_right_eq box8141_14_gram36_checked box8141_14_gram39_checked

private def box8141_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram34_right.bind (run row8141Orientation.signs 32 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091a971a271a0716071b26151902170726051baa1b8b2a572a576b15091a27160717261964151902190a17075407240a0b8a1b5a095809561949864a073964396b176b1b491549180915091b071407192515190219081b9a9b851b850b893b790b7b197b097a38787648364924374918091b3719371837163714371b07190717031))).map Grid.toRows)
private def box8141_14_gram40_run0 : Option (Grid 12) := box8141_14_gram40_run0Rows.map Grid.ofRows
private theorem box8141_14_gram40_run0_eq : (box8141_14_gram34_right.bind (run row8141Orientation.signs 32 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091a971a271a0716071b26151902170726051baa1b8b2a572a576b15091a27160717261964151902190a17075407240a0b8a1b5a095809561949864a073964396b176b1b491549180915091b071407192515190219081b9a9b851b850b893b790b7b197b097a38787648364924374918091b3719371837163714371b07190717031)) = box8141_14_gram40_run0 := by decide +kernel

private def box8141_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram40_run0.bind (run row8141Orientation.signs 32 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091a971a271a0716071b26151902170726051baa1b8b2a572a576b15091a27160717261964151902190a17075407240a0b8a1b5a095809561949864a073964396b1))).map Grid.toRows)
private def box8141_14_gram40_run32 : Option (Grid 12) := box8141_14_gram40_run32Rows.map Grid.ofRows
private theorem box8141_14_gram40_run32_eq : (box8141_14_gram40_run0.bind (run row8141Orientation.signs 32 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091a971a271a0716071b26151902170726051baa1b8b2a572a576b15091a27160717261964151902190a17075407240a0b8a1b5a095809561949864a073964396b1)) = box8141_14_gram40_run32 := by decide +kernel

private def box8141_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram40_run32.bind (run row8141Orientation.signs 17 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091))).map Grid.toRows)
private def box8141_14_gram40_run64 : Option (Grid 12) := box8141_14_gram40_run64Rows.map Grid.ofRows
private theorem box8141_14_gram40_run64_eq : (box8141_14_gram40_run32.bind (run row8141Orientation.signs 17 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091)) = box8141_14_gram40_run64 := by decide +kernel

private theorem box8141_14_gram40_run : box8141_14_gram34_right.bind (run row8141Orientation.signs 81 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091a971a271a0716071b26151902170726051baa1b8b2a572a576b15091a27160717261964151902190a17075407240a0b8a1b5a095809561949864a073964396b176b1b491549180915091b071407192515190219081b9a9b851b850b893b790b7b197b097a38787648364924374918091b3719371837163714371b07190717031) = box8141_14_gram40_run64 :=
  run_from_eq row8141Orientation.signs 32 49 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091a971a271a0716071b26151902170726051baa1b8b2a572a576b15091a27160717261964151902190a17075407240a0b8a1b5a095809561949864a073964396b176b1b491549180915091b071407192515190219081b9a9b851b850b893b790b7b197b097a38787648364924374918091b3719371837163714371b07190717031 box8141_14_gram40_run0_eq (run_from_eq row8141Orientation.signs 32 17 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091a971a271a0716071b26151902170726051baa1b8b2a572a576b15091a27160717261964151902190a17075407240a0b8a1b5a095809561949864a073964396b1 box8141_14_gram40_run32_eq (box8141_14_gram40_run64_eq))

def box8141_14_gram40 : Tree 12 := .close 81 0x6052659150919621652151902170724072b642b6b2a592a590a551b2506265915091a971a271a0716071b26151902170726051baa1b8b2a572a576b15091a27160717261964151902190a17075407240a0b8a1b5a095809561949864a073964396b176b1b491549180915091b071407192515190219081b9a9b851b850b893b790b7b197b097a38787648364924374918091b3719371837163714371b07190717031
private theorem box8141_14_gram40_checked : box8141_14_gram40.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram40_run (by decide +kernel)

def box8141_14_gram34 : Tree 12 := .split 9 0x816476b1619496b7b197b19476b1b4917491 1 7 (79182306928532) box8141_14_gram35 box8141_14_gram40
private theorem box8141_14_gram34_checked : box8141_14_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram34_run box8141_14_gram34_left_eq box8141_14_gram34_right_eq box8141_14_gram35_checked box8141_14_gram40_checked

def box8141_14_gram26 : Tree 12 := .split 15 0xb194b173b471b470b37051b8b197b097b1948174b4734371907140717031 1 9 (119464935615120) box8141_14_gram27 box8141_14_gram34
private theorem box8141_14_gram26_checked : box8141_14_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram26_run box8141_14_gram26_left_eq box8141_14_gram26_right_eq box8141_14_gram27_checked box8141_14_gram34_checked

def box8141_14_gram16 : Tree 12 := .split 12 0xb173b370b0716370b098b0628062607176b1b19751948091 1 7 (75822043950544) box8141_14_gram17 box8141_14_gram26
private theorem box8141_14_gram16_checked : box8141_14_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram16_run box8141_14_gram16_left_eq box8141_14_gram16_right_eq box8141_14_gram17_checked box8141_14_gram26_checked

def box8141_14_gram12 : Tree 12 := .split 9 0xb0628062607182b6b2769041724090717031 1 9 (114622752624310) box8141_14_gram13 box8141_14_gram16
theorem box8141_14_gram12_checked : box8141_14_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram12_run box8141_14_gram12_left_eq box8141_14_gram12_right_eq box8141_14_gram13_checked box8141_14_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
