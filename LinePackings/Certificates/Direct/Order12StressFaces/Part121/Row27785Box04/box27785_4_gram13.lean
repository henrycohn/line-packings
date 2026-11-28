module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.Bounds

/-! # Gram checks for row 27785 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram12_left.bind (run row27785Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27785_4_gram13_run0 : Option (Grid 12) := box27785_4_gram13_run0Rows.map Grid.ofRows
private theorem box27785_4_gram13_run0_eq : (box27785_4_gram12_left.bind (run row27785Orientation.signs 1 0x5431)) = box27785_4_gram13_run0 := by decide +kernel

private theorem box27785_4_gram13_run : box27785_4_gram12_left.bind (run row27785Orientation.signs 1 0x5431) = box27785_4_gram13_run0 :=
  box27785_4_gram13_run0_eq

private def box27785_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram13_run0 0 0 4 8 (-62378605490624) false).map Grid.toRows)
private def box27785_4_gram13_left : Option (Grid 12) := box27785_4_gram13_leftRows.map Grid.ofRows
private theorem box27785_4_gram13_left_eq : splitChild? row27785Orientation.signs box27785_4_gram13_run0 0 0 4 8 (-62378605490624) false = box27785_4_gram13_left := by decide +kernel

private def box27785_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram13_run0 0 0 4 8 (-62378605490624) true).map Grid.toRows)
private def box27785_4_gram13_right : Option (Grid 12) := box27785_4_gram13_rightRows.map Grid.ofRows
private theorem box27785_4_gram13_right_eq : splitChild? row27785Orientation.signs box27785_4_gram13_run0 0 0 4 8 (-62378605490624) true = box27785_4_gram13_right := by decide +kernel

private theorem box27785_4_gram14_run : box27785_4_gram13_left.bind (run row27785Orientation.signs 0 0x0) = box27785_4_gram13_left :=
  run_from_zero row27785Orientation.signs 0 box27785_4_gram13_left

private def box27785_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram13_left 0 0 3 4 (84221221598420) false).map Grid.toRows)
private def box27785_4_gram14_left : Option (Grid 12) := box27785_4_gram14_leftRows.map Grid.ofRows
private theorem box27785_4_gram14_left_eq : splitChild? row27785Orientation.signs box27785_4_gram13_left 0 0 3 4 (84221221598420) false = box27785_4_gram14_left := by decide +kernel

private def box27785_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram13_left 0 0 3 4 (84221221598420) true).map Grid.toRows)
private def box27785_4_gram14_right : Option (Grid 12) := box27785_4_gram14_rightRows.map Grid.ofRows
private theorem box27785_4_gram14_right_eq : splitChild? row27785Orientation.signs box27785_4_gram13_left 0 0 3 4 (84221221598420) true = box27785_4_gram14_right := by decide +kernel

private def box27785_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram14_left.bind (run row27785Orientation.signs 13 0xa095a940a0954051954150314351534154a3a193914350435431))).map Grid.toRows)
private def box27785_4_gram15_run0 : Option (Grid 12) := box27785_4_gram15_run0Rows.map Grid.ofRows
private theorem box27785_4_gram15_run0_eq : (box27785_4_gram14_left.bind (run row27785Orientation.signs 13 0xa095a940a0954051954150314351534154a3a193914350435431)) = box27785_4_gram15_run0 := by decide +kernel

private theorem box27785_4_gram15_run : box27785_4_gram14_left.bind (run row27785Orientation.signs 13 0xa095a940a0954051954150314351534154a3a193914350435431) = box27785_4_gram15_run0 :=
  box27785_4_gram15_run0_eq

private def box27785_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram15_run0 0 0 4 8 (-84615438271981) false).map Grid.toRows)
private def box27785_4_gram15_left : Option (Grid 12) := box27785_4_gram15_leftRows.map Grid.ofRows
private theorem box27785_4_gram15_left_eq : splitChild? row27785Orientation.signs box27785_4_gram15_run0 0 0 4 8 (-84615438271981) false = box27785_4_gram15_left := by decide +kernel

private def box27785_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram15_run0 0 0 4 8 (-84615438271981) true).map Grid.toRows)
private def box27785_4_gram15_right : Option (Grid 12) := box27785_4_gram15_rightRows.map Grid.ofRows
private theorem box27785_4_gram15_right_eq : splitChild? row27785Orientation.signs box27785_4_gram15_run0 0 0 4 8 (-84615438271981) true = box27785_4_gram15_right := by decide +kernel

private def box27785_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram15_left.bind (run row27785Orientation.signs 32 0xb76575a47584b58354838543b562b281827152714351534176212180827052b6617585a475a471a470a47584a084a154a054b193b58354835273804361a5a685738585a475a480a4a784b384b184805385438143))).map Grid.toRows)
private def box27785_4_gram16_run0 : Option (Grid 12) := box27785_4_gram16_run0Rows.map Grid.ofRows
private theorem box27785_4_gram16_run0_eq : (box27785_4_gram15_left.bind (run row27785Orientation.signs 32 0xb76575a47584b58354838543b562b281827152714351534176212180827052b6617585a475a471a470a47584a084a154a054b193b58354835273804361a5a685738585a475a480a4a784b384b184805385438143)) = box27785_4_gram16_run0 := by decide +kernel

private def box27785_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram16_run0.bind (run row27785Orientation.signs 10 0xb76575a47584b58354838543b562b28182715271))).map Grid.toRows)
private def box27785_4_gram16_run32 : Option (Grid 12) := box27785_4_gram16_run32Rows.map Grid.ofRows
private theorem box27785_4_gram16_run32_eq : (box27785_4_gram16_run0.bind (run row27785Orientation.signs 10 0xb76575a47584b58354838543b562b28182715271)) = box27785_4_gram16_run32 := by decide +kernel

private theorem box27785_4_gram16_run : box27785_4_gram15_left.bind (run row27785Orientation.signs 42 0xb76575a47584b58354838543b562b281827152714351534176212180827052b6617585a475a471a470a47584a084a154a054b193b58354835273804361a5a685738585a475a480a4a784b384b184805385438143) = box27785_4_gram16_run32 :=
  run_from_eq row27785Orientation.signs 32 10 0xb76575a47584b58354838543b562b281827152714351534176212180827052b6617585a475a471a470a47584a084a154a054b193b58354835273804361a5a685738585a475a480a4a784b384b184805385438143 box27785_4_gram16_run0_eq (box27785_4_gram16_run32_eq)

def box27785_4_gram16 : Tree 12 := .close 42 0xb76575a47584b58354838543b562b281827152714351534176212180827052b6617585a475a471a470a47584a084a154a054b193b58354835273804361a5a685738585a475a480a4a784b384b184805385438143
private theorem box27785_4_gram16_checked : box27785_4_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram16_run (by decide +kernel)

private def box27785_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram15_right.bind (run row27785Orientation.signs 7 0x43a8a38585a4a3545483854385a4))).map Grid.toRows)
private def box27785_4_gram17_run0 : Option (Grid 12) := box27785_4_gram17_run0Rows.map Grid.ofRows
private theorem box27785_4_gram17_run0_eq : (box27785_4_gram15_right.bind (run row27785Orientation.signs 7 0x43a8a38585a4a3545483854385a4)) = box27785_4_gram17_run0 := by decide +kernel

private theorem box27785_4_gram17_run : box27785_4_gram15_right.bind (run row27785Orientation.signs 7 0x43a8a38585a4a3545483854385a4) = box27785_4_gram17_run0 :=
  box27785_4_gram17_run0_eq

def box27785_4_gram17 : Tree 12 := .close 7 0x43a8a38585a4a3545483854385a4
private theorem box27785_4_gram17_checked : box27785_4_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram17_run (by decide +kernel)

def box27785_4_gram15 : Tree 12 := .split 13 0xa095a940a0954051954150314351534154a3a193914350435431 4 8 (-84615438271981) box27785_4_gram16 box27785_4_gram17
private theorem box27785_4_gram15_checked : box27785_4_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram15_run box27785_4_gram15_left_eq box27785_4_gram15_right_eq box27785_4_gram16_checked box27785_4_gram17_checked

private def box27785_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram14_right.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_4_gram18_run0 : Option (Grid 12) := box27785_4_gram18_run0Rows.map Grid.ofRows
private theorem box27785_4_gram18_run0_eq : (box27785_4_gram14_right.bind (run row27785Orientation.signs 1 0xb384)) = box27785_4_gram18_run0 := by decide +kernel

private theorem box27785_4_gram18_run : box27785_4_gram14_right.bind (run row27785Orientation.signs 1 0xb384) = box27785_4_gram18_run0 :=
  box27785_4_gram18_run0_eq

private def box27785_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram18_run0 0 0 4 8 (-84615438271981) false).map Grid.toRows)
private def box27785_4_gram18_left : Option (Grid 12) := box27785_4_gram18_leftRows.map Grid.ofRows
private theorem box27785_4_gram18_left_eq : splitChild? row27785Orientation.signs box27785_4_gram18_run0 0 0 4 8 (-84615438271981) false = box27785_4_gram18_left := by decide +kernel

private def box27785_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram18_run0 0 0 4 8 (-84615438271981) true).map Grid.toRows)
private def box27785_4_gram18_right : Option (Grid 12) := box27785_4_gram18_rightRows.map Grid.ofRows
private theorem box27785_4_gram18_right_eq : splitChild? row27785Orientation.signs box27785_4_gram18_run0 0 0 4 8 (-84615438271981) true = box27785_4_gram18_right := by decide +kernel

private def box27785_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram18_left.bind (run row27785Orientation.signs 4 0xb493b384b0838043))).map Grid.toRows)
private def box27785_4_gram19_run0 : Option (Grid 12) := box27785_4_gram19_run0Rows.map Grid.ofRows
private theorem box27785_4_gram19_run0_eq : (box27785_4_gram18_left.bind (run row27785Orientation.signs 4 0xb493b384b0838043)) = box27785_4_gram19_run0 := by decide +kernel

private theorem box27785_4_gram19_run : box27785_4_gram18_left.bind (run row27785Orientation.signs 4 0xb493b384b0838043) = box27785_4_gram19_run0 :=
  box27785_4_gram19_run0_eq

private def box27785_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram19_run0 0 0 3 4 (104456861777546) false).map Grid.toRows)
private def box27785_4_gram19_left : Option (Grid 12) := box27785_4_gram19_leftRows.map Grid.ofRows
private theorem box27785_4_gram19_left_eq : splitChild? row27785Orientation.signs box27785_4_gram19_run0 0 0 3 4 (104456861777546) false = box27785_4_gram19_left := by decide +kernel

private def box27785_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram19_run0 0 0 3 4 (104456861777546) true).map Grid.toRows)
private def box27785_4_gram19_right : Option (Grid 12) := box27785_4_gram19_rightRows.map Grid.ofRows
private theorem box27785_4_gram19_right_eq : splitChild? row27785Orientation.signs box27785_4_gram19_run0 0 0 3 4 (104456861777546) true = box27785_4_gram19_right := by decide +kernel

private def box27785_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram19_left.bind (run row27785Orientation.signs 16 0xb043a0435043a041b490a184b08454a3b193a1939143b0439043804354314031))).map Grid.toRows)
private def box27785_4_gram20_run0 : Option (Grid 12) := box27785_4_gram20_run0Rows.map Grid.ofRows
private theorem box27785_4_gram20_run0_eq : (box27785_4_gram19_left.bind (run row27785Orientation.signs 16 0xb043a0435043a041b490a184b08454a3b193a1939143b0439043804354314031)) = box27785_4_gram20_run0 := by decide +kernel

private theorem box27785_4_gram20_run : box27785_4_gram19_left.bind (run row27785Orientation.signs 16 0xb043a0435043a041b490a184b08454a3b193a1939143b0439043804354314031) = box27785_4_gram20_run0 :=
  box27785_4_gram20_run0_eq

private def box27785_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram20_run0 0 0 4 8 (-95733854662660) false).map Grid.toRows)
private def box27785_4_gram20_left : Option (Grid 12) := box27785_4_gram20_leftRows.map Grid.ofRows
private theorem box27785_4_gram20_left_eq : splitChild? row27785Orientation.signs box27785_4_gram20_run0 0 0 4 8 (-95733854662660) false = box27785_4_gram20_left := by decide +kernel

private def box27785_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram20_run0 0 0 4 8 (-95733854662660) true).map Grid.toRows)
private def box27785_4_gram20_right : Option (Grid 12) := box27785_4_gram20_rightRows.map Grid.ofRows
private theorem box27785_4_gram20_right_eq : splitChild? row27785Orientation.signs box27785_4_gram20_run0 0 0 4 8 (-95733854662660) true = box27785_4_gram20_right := by decide +kernel

private def box27785_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram20_left.bind (run row27785Orientation.signs 32 0x715275322150324042b721b752b6b27675a454a352a3b193a273a253b543504376b2534142b0b490b270b3403240a3b8b7a842b7428752b6b27673a470a4ba74a27454a35273a04376b2b072b571b2718271b4902130a3b8b7a870a4ba84ba74b193b072b781a051b490327075a473a471a470a4a784b3847384b184a184b0848043))).map Grid.toRows)
private def box27785_4_gram21_run0 : Option (Grid 12) := box27785_4_gram21_run0Rows.map Grid.ofRows
private theorem box27785_4_gram21_run0_eq : (box27785_4_gram20_left.bind (run row27785Orientation.signs 32 0x715275322150324042b721b752b6b27675a454a352a3b193a273a253b543504376b2534142b0b490b270b3403240a3b8b7a842b7428752b6b27673a470a4ba74a27454a35273a04376b2b072b571b2718271b4902130a3b8b7a870a4ba84ba74b193b072b781a051b490327075a473a471a470a4a784b3847384b184a184b0848043)) = box27785_4_gram21_run0 := by decide +kernel

private def box27785_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram21_run0.bind (run row27785Orientation.signs 32 0x715275322150324042b721b752b6b27675a454a352a3b193a273a253b543504376b2534142b0b490b270b3403240a3b8b7a842b7428752b6b27673a470a4ba74a274))).map Grid.toRows)
private def box27785_4_gram21_run32 : Option (Grid 12) := box27785_4_gram21_run32Rows.map Grid.ofRows
private theorem box27785_4_gram21_run32_eq : (box27785_4_gram21_run0.bind (run row27785Orientation.signs 32 0x715275322150324042b721b752b6b27675a454a352a3b193a273a253b543504376b2534142b0b490b270b3403240a3b8b7a842b7428752b6b27673a470a4ba74a274)) = box27785_4_gram21_run32 := by decide +kernel

private def box27785_4_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram21_run32.bind (run row27785Orientation.signs 1 0x7152))).map Grid.toRows)
private def box27785_4_gram21_run64 : Option (Grid 12) := box27785_4_gram21_run64Rows.map Grid.ofRows
private theorem box27785_4_gram21_run64_eq : (box27785_4_gram21_run32.bind (run row27785Orientation.signs 1 0x7152)) = box27785_4_gram21_run64 := by decide +kernel

private theorem box27785_4_gram21_run : box27785_4_gram20_left.bind (run row27785Orientation.signs 65 0x715275322150324042b721b752b6b27675a454a352a3b193a273a253b543504376b2534142b0b490b270b3403240a3b8b7a842b7428752b6b27673a470a4ba74a27454a35273a04376b2b072b571b2718271b4902130a3b8b7a870a4ba84ba74b193b072b781a051b490327075a473a471a470a4a784b3847384b184a184b0848043) = box27785_4_gram21_run64 :=
  run_from_eq row27785Orientation.signs 32 33 0x715275322150324042b721b752b6b27675a454a352a3b193a273a253b543504376b2534142b0b490b270b3403240a3b8b7a842b7428752b6b27673a470a4ba74a27454a35273a04376b2b072b571b2718271b4902130a3b8b7a870a4ba84ba74b193b072b781a051b490327075a473a471a470a4a784b3847384b184a184b0848043 box27785_4_gram21_run0_eq (run_from_eq row27785Orientation.signs 32 1 0x715275322150324042b721b752b6b27675a454a352a3b193a273a253b543504376b2534142b0b490b270b3403240a3b8b7a842b7428752b6b27673a470a4ba74a274 box27785_4_gram21_run32_eq (box27785_4_gram21_run64_eq))

def box27785_4_gram21 : Tree 12 := .close 65 0x715275322150324042b721b752b6b27675a454a352a3b193a273a253b543504376b2534142b0b490b270b3403240a3b8b7a842b7428752b6b27673a470a4ba74a27454a35273a04376b2b072b571b2718271b4902130a3b8b7a870a4ba84ba74b193b072b781a051b490327075a473a471a470a4a784b3847384b184a184b0848043
private theorem box27785_4_gram21_checked : box27785_4_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram21_run (by decide +kernel)

private def box27785_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram20_right.bind (run row27785Orientation.signs 32 0xb7a86175762060b4b193b4906450ba40b34060b464b7b072b490b7a8ba74b072b490ba40b7a8ba84b072b490b7a8ba84b072ba40b7a8b490ba40b0725031b7a8ba9360725341a94075a470a454a3a043a05161a571a4a784a384a1848143))).map Grid.toRows)
private def box27785_4_gram22_run0 : Option (Grid 12) := box27785_4_gram22_run0Rows.map Grid.ofRows
private theorem box27785_4_gram22_run0_eq : (box27785_4_gram20_right.bind (run row27785Orientation.signs 32 0xb7a86175762060b4b193b4906450ba40b34060b464b7b072b490b7a8ba74b072b490ba40b7a8ba84b072b490b7a8ba84b072ba40b7a8b490ba40b0725031b7a8ba9360725341a94075a470a454a3a043a05161a571a4a784a384a1848143)) = box27785_4_gram22_run0 := by decide +kernel

private def box27785_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram22_run0.bind (run row27785Orientation.signs 15 0xb7a86175762060b4b193b4906450ba40b34060b464b7b072b490b7a8ba74))).map Grid.toRows)
private def box27785_4_gram22_run32 : Option (Grid 12) := box27785_4_gram22_run32Rows.map Grid.ofRows
private theorem box27785_4_gram22_run32_eq : (box27785_4_gram22_run0.bind (run row27785Orientation.signs 15 0xb7a86175762060b4b193b4906450ba40b34060b464b7b072b490b7a8ba74)) = box27785_4_gram22_run32 := by decide +kernel

private theorem box27785_4_gram22_run : box27785_4_gram20_right.bind (run row27785Orientation.signs 47 0xb7a86175762060b4b193b4906450ba40b34060b464b7b072b490b7a8ba74b072b490ba40b7a8ba84b072b490b7a8ba84b072ba40b7a8b490ba40b0725031b7a8ba9360725341a94075a470a454a3a043a05161a571a4a784a384a1848143) = box27785_4_gram22_run32 :=
  run_from_eq row27785Orientation.signs 32 15 0xb7a86175762060b4b193b4906450ba40b34060b464b7b072b490b7a8ba74b072b490ba40b7a8ba84b072b490b7a8ba84b072ba40b7a8b490ba40b0725031b7a8ba9360725341a94075a470a454a3a043a05161a571a4a784a384a1848143 box27785_4_gram22_run0_eq (box27785_4_gram22_run32_eq)

private def box27785_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram22_run32 0 0 3 4 (94339041687983) false).map Grid.toRows)
private def box27785_4_gram22_left : Option (Grid 12) := box27785_4_gram22_leftRows.map Grid.ofRows
private theorem box27785_4_gram22_left_eq : splitChild? row27785Orientation.signs box27785_4_gram22_run32 0 0 3 4 (94339041687983) false = box27785_4_gram22_left := by decide +kernel

private def box27785_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram22_run32 0 0 3 4 (94339041687983) true).map Grid.toRows)
private def box27785_4_gram22_right : Option (Grid 12) := box27785_4_gram22_rightRows.map Grid.ofRows
private theorem box27785_4_gram22_right_eq : splitChild? row27785Orientation.signs box27785_4_gram22_run32 0 0 3 4 (94339041687983) true = box27785_4_gram22_right := by decide +kernel

private def box27785_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram22_left.bind (run row27785Orientation.signs 2 0x706276b1))).map Grid.toRows)
private def box27785_4_gram23_run0 : Option (Grid 12) := box27785_4_gram23_run0Rows.map Grid.ofRows
private theorem box27785_4_gram23_run0_eq : (box27785_4_gram22_left.bind (run row27785Orientation.signs 2 0x706276b1)) = box27785_4_gram23_run0 := by decide +kernel

private theorem box27785_4_gram23_run : box27785_4_gram22_left.bind (run row27785Orientation.signs 2 0x706276b1) = box27785_4_gram23_run0 :=
  box27785_4_gram23_run0_eq

def box27785_4_gram23 : Tree 12 := .close 2 0x706276b1
private theorem box27785_4_gram23_checked : box27785_4_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram23_run (by decide +kernel)

private def box27785_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram22_right.bind (run row27785Orientation.signs 2 0x706276b1))).map Grid.toRows)
private def box27785_4_gram24_run0 : Option (Grid 12) := box27785_4_gram24_run0Rows.map Grid.ofRows
private theorem box27785_4_gram24_run0_eq : (box27785_4_gram22_right.bind (run row27785Orientation.signs 2 0x706276b1)) = box27785_4_gram24_run0 := by decide +kernel

private theorem box27785_4_gram24_run : box27785_4_gram22_right.bind (run row27785Orientation.signs 2 0x706276b1) = box27785_4_gram24_run0 :=
  box27785_4_gram24_run0_eq

def box27785_4_gram24 : Tree 12 := .close 2 0x706276b1
private theorem box27785_4_gram24_checked : box27785_4_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram24_run (by decide +kernel)

def box27785_4_gram22 : Tree 12 := .split 47 0xb7a86175762060b4b193b4906450ba40b34060b464b7b072b490b7a8ba74b072b490ba40b7a8ba84b072b490b7a8ba84b072ba40b7a8b490ba40b0725031b7a8ba9360725341a94075a470a454a3a043a05161a571a4a784a384a1848143 3 4 (94339041687983) box27785_4_gram23 box27785_4_gram24
private theorem box27785_4_gram22_checked : box27785_4_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram22_run box27785_4_gram22_left_eq box27785_4_gram22_right_eq box27785_4_gram23_checked box27785_4_gram24_checked

def box27785_4_gram20 : Tree 12 := .split 16 0xb043a0435043a041b490a184b08454a3b193a1939143b0439043804354314031 4 8 (-95733854662660) box27785_4_gram21 box27785_4_gram22
private theorem box27785_4_gram20_checked : box27785_4_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram20_run box27785_4_gram20_left_eq box27785_4_gram20_right_eq box27785_4_gram21_checked box27785_4_gram22_checked

private def box27785_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram19_right.bind (run row27785Orientation.signs 16 0xb490ba40b193b083a041b490b384a184a193b0839143b043a043904380434031))).map Grid.toRows)
private def box27785_4_gram25_run0 : Option (Grid 12) := box27785_4_gram25_run0Rows.map Grid.ofRows
private theorem box27785_4_gram25_run0_eq : (box27785_4_gram19_right.bind (run row27785Orientation.signs 16 0xb490ba40b193b083a041b490b384a184a193b0839143b043a043904380434031)) = box27785_4_gram25_run0 := by decide +kernel

private theorem box27785_4_gram25_run : box27785_4_gram19_right.bind (run row27785Orientation.signs 16 0xb490ba40b193b083a041b490b384a184a193b0839143b043a043904380434031) = box27785_4_gram25_run0 :=
  box27785_4_gram25_run0_eq

private def box27785_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram25_run0 0 0 4 8 (-95733854662660) false).map Grid.toRows)
private def box27785_4_gram25_left : Option (Grid 12) := box27785_4_gram25_leftRows.map Grid.ofRows
private theorem box27785_4_gram25_left_eq : splitChild? row27785Orientation.signs box27785_4_gram25_run0 0 0 4 8 (-95733854662660) false = box27785_4_gram25_left := by decide +kernel

private def box27785_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram25_run0 0 0 4 8 (-95733854662660) true).map Grid.toRows)
private def box27785_4_gram25_right : Option (Grid 12) := box27785_4_gram25_rightRows.map Grid.ofRows
private theorem box27785_4_gram25_right_eq : splitChild? row27785Orientation.signs box27785_4_gram25_run0 0 0 4 8 (-95733854662660) true = box27785_4_gram25_right := by decide +kernel

private def box27785_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram25_left.bind (run row27785Orientation.signs 32 0xb26552a3a273a253b562b571b271324021303210a3b873b8b7a842b721b775b652b6ba7452a3b193a27376b2b571b490b2703270a3b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043))).map Grid.toRows)
private def box27785_4_gram26_run0 : Option (Grid 12) := box27785_4_gram26_run0Rows.map Grid.ofRows
private theorem box27785_4_gram26_run0_eq : (box27785_4_gram25_left.bind (run row27785Orientation.signs 32 0xb26552a3a273a253b562b571b271324021303210a3b873b8b7a842b721b775b652b6ba7452a3b193a27376b2b571b490b2703270a3b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043)) = box27785_4_gram26_run0 := by decide +kernel

private def box27785_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram26_run0.bind (run row27785Orientation.signs 8 0xb26552a3a273a253b562b571b2713240))).map Grid.toRows)
private def box27785_4_gram26_run32 : Option (Grid 12) := box27785_4_gram26_run32Rows.map Grid.ofRows
private theorem box27785_4_gram26_run32_eq : (box27785_4_gram26_run0.bind (run row27785Orientation.signs 8 0xb26552a3a273a253b562b571b2713240)) = box27785_4_gram26_run32 := by decide +kernel

private theorem box27785_4_gram26_run : box27785_4_gram25_left.bind (run row27785Orientation.signs 40 0xb26552a3a273a253b562b571b271324021303210a3b873b8b7a842b721b775b652b6ba7452a3b193a27376b2b571b490b2703270a3b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043) = box27785_4_gram26_run32 :=
  run_from_eq row27785Orientation.signs 32 8 0xb26552a3a273a253b562b571b271324021303210a3b873b8b7a842b721b775b652b6ba7452a3b193a27376b2b571b490b2703270a3b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043 box27785_4_gram26_run0_eq (box27785_4_gram26_run32_eq)

def box27785_4_gram26 : Tree 12 := .close 40 0xb26552a3a273a253b562b571b271324021303210a3b873b8b7a842b721b775b652b6ba7452a3b193a27376b2b571b490b2703270a3b8b7a8a28775a471a470a4ba84a784b3847384a184b084a0848043
private theorem box27785_4_gram26_checked : box27785_4_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram26_run (by decide +kernel)

private def box27785_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram25_right.bind (run row27785Orientation.signs 32 0x21b6b275b175617575a352a3a273a25376b2b562735261527532b571b27132a0213052b6b27652a3a273a25376b27532b571b2713240213042b7428752b6b27676b27532b2718271b4903240213042b7428752b671a475a3a1935273b072b571827132a02130a3b8b7a882b775a471a475a354a3a2733270ba40a940a3b8b7a8a28775a470a4ba84a7847384a184a084))).map Grid.toRows)
private def box27785_4_gram27_run0 : Option (Grid 12) := box27785_4_gram27_run0Rows.map Grid.ofRows
private theorem box27785_4_gram27_run0_eq : (box27785_4_gram25_right.bind (run row27785Orientation.signs 32 0x21b6b275b175617575a352a3a273a25376b2b562735261527532b571b27132a0213052b6b27652a3a273a25376b27532b571b2713240213042b7428752b6b27676b27532b2718271b4903240213042b7428752b671a475a3a1935273b072b571827132a02130a3b8b7a882b775a471a475a354a3a2733270ba40a940a3b8b7a8a28775a470a4ba84a7847384a184a084)) = box27785_4_gram27_run0 := by decide +kernel

private def box27785_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram27_run0.bind (run row27785Orientation.signs 32 0x21b6b275b175617575a352a3a273a25376b2b562735261527532b571b27132a0213052b6b27652a3a273a25376b27532b571b2713240213042b7428752b6b27676b27532b2718271b4903240213042b7))).map Grid.toRows)
private def box27785_4_gram27_run32 : Option (Grid 12) := box27785_4_gram27_run32Rows.map Grid.ofRows
private theorem box27785_4_gram27_run32_eq : (box27785_4_gram27_run0.bind (run row27785Orientation.signs 32 0x21b6b275b175617575a352a3a273a25376b2b562735261527532b571b27132a0213052b6b27652a3a273a25376b27532b571b2713240213042b7428752b6b27676b27532b2718271b4903240213042b7)) = box27785_4_gram27_run32 := by decide +kernel

private def box27785_4_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram27_run32.bind (run row27785Orientation.signs 8 0x21b6b275b175617575a352a3a273a253))).map Grid.toRows)
private def box27785_4_gram27_run64 : Option (Grid 12) := box27785_4_gram27_run64Rows.map Grid.ofRows
private theorem box27785_4_gram27_run64_eq : (box27785_4_gram27_run32.bind (run row27785Orientation.signs 8 0x21b6b275b175617575a352a3a273a253)) = box27785_4_gram27_run64 := by decide +kernel

private theorem box27785_4_gram27_run : box27785_4_gram25_right.bind (run row27785Orientation.signs 72 0x21b6b275b175617575a352a3a273a25376b2b562735261527532b571b27132a0213052b6b27652a3a273a25376b27532b571b2713240213042b7428752b6b27676b27532b2718271b4903240213042b7428752b671a475a3a1935273b072b571827132a02130a3b8b7a882b775a471a475a354a3a2733270ba40a940a3b8b7a8a28775a470a4ba84a7847384a184a084) = box27785_4_gram27_run64 :=
  run_from_eq row27785Orientation.signs 32 40 0x21b6b275b175617575a352a3a273a25376b2b562735261527532b571b27132a0213052b6b27652a3a273a25376b27532b571b2713240213042b7428752b6b27676b27532b2718271b4903240213042b7428752b671a475a3a1935273b072b571827132a02130a3b8b7a882b775a471a475a354a3a2733270ba40a940a3b8b7a8a28775a470a4ba84a7847384a184a084 box27785_4_gram27_run0_eq (run_from_eq row27785Orientation.signs 32 8 0x21b6b275b175617575a352a3a273a25376b2b562735261527532b571b27132a0213052b6b27652a3a273a25376b27532b571b2713240213042b7428752b6b27676b27532b2718271b4903240213042b7 box27785_4_gram27_run32_eq (box27785_4_gram27_run64_eq))

def box27785_4_gram27 : Tree 12 := .close 72 0x21b6b275b175617575a352a3a273a25376b2b562735261527532b571b27132a0213052b6b27652a3a273a25376b27532b571b2713240213042b7428752b6b27676b27532b2718271b4903240213042b7428752b671a475a3a1935273b072b571827132a02130a3b8b7a882b775a471a475a354a3a2733270ba40a940a3b8b7a8a28775a470a4ba84a7847384a184a084
private theorem box27785_4_gram27_checked : box27785_4_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram27_run (by decide +kernel)

def box27785_4_gram25 : Tree 12 := .split 16 0xb490ba40b193b083a041b490b384a184a193b0839143b043a043904380434031 4 8 (-95733854662660) box27785_4_gram26 box27785_4_gram27
private theorem box27785_4_gram25_checked : box27785_4_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram25_run box27785_4_gram25_left_eq box27785_4_gram25_right_eq box27785_4_gram26_checked box27785_4_gram27_checked

def box27785_4_gram19 : Tree 12 := .split 4 0xb493b384b0838043 3 4 (104456861777546) box27785_4_gram20 box27785_4_gram25
private theorem box27785_4_gram19_checked : box27785_4_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram19_run box27785_4_gram19_left_eq box27785_4_gram19_right_eq box27785_4_gram20_checked box27785_4_gram25_checked

private def box27785_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram18_right.bind (run row27785Orientation.signs 4 0x71a4a184a187a784))).map Grid.toRows)
private def box27785_4_gram28_run0 : Option (Grid 12) := box27785_4_gram28_run0Rows.map Grid.ofRows
private theorem box27785_4_gram28_run0_eq : (box27785_4_gram18_right.bind (run row27785Orientation.signs 4 0x71a4a184a187a784)) = box27785_4_gram28_run0 := by decide +kernel

private theorem box27785_4_gram28_run : box27785_4_gram18_right.bind (run row27785Orientation.signs 4 0x71a4a184a187a784) = box27785_4_gram28_run0 :=
  box27785_4_gram28_run0_eq

private def box27785_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram28_run0 0 0 3 4 (104456861777546) false).map Grid.toRows)
private def box27785_4_gram28_left : Option (Grid 12) := box27785_4_gram28_leftRows.map Grid.ofRows
private theorem box27785_4_gram28_left_eq : splitChild? row27785Orientation.signs box27785_4_gram28_run0 0 0 3 4 (104456861777546) false = box27785_4_gram28_left := by decide +kernel

private def box27785_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram28_run0 0 0 3 4 (104456861777546) true).map Grid.toRows)
private def box27785_4_gram28_right : Option (Grid 12) := box27785_4_gram28_rightRows.map Grid.ofRows
private theorem box27785_4_gram28_right_eq : splitChild? row27785Orientation.signs box27785_4_gram28_run0 0 0 3 4 (104456861777546) true = box27785_4_gram28_right := by decide +kernel

private def box27785_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram28_left.bind (run row27785Orientation.signs 26 0x82712180827195415341218054a381939843827121808270984075a470a4a384a08454a3b19391438143a0438043a04154314031))).map Grid.toRows)
private def box27785_4_gram29_run0 : Option (Grid 12) := box27785_4_gram29_run0Rows.map Grid.ofRows
private theorem box27785_4_gram29_run0_eq : (box27785_4_gram28_left.bind (run row27785Orientation.signs 26 0x82712180827195415341218054a381939843827121808270984075a470a4a384a08454a3b19391438143a0438043a04154314031)) = box27785_4_gram29_run0 := by decide +kernel

private theorem box27785_4_gram29_run : box27785_4_gram28_left.bind (run row27785Orientation.signs 26 0x82712180827195415341218054a381939843827121808270984075a470a4a384a08454a3b19391438143a0438043a04154314031) = box27785_4_gram29_run0 :=
  box27785_4_gram29_run0_eq

private def box27785_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram29_run0 0 0 4 8 (-73497021881303) false).map Grid.toRows)
private def box27785_4_gram29_left : Option (Grid 12) := box27785_4_gram29_leftRows.map Grid.ofRows
private theorem box27785_4_gram29_left_eq : splitChild? row27785Orientation.signs box27785_4_gram29_run0 0 0 4 8 (-73497021881303) false = box27785_4_gram29_left := by decide +kernel

private def box27785_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram29_run0 0 0 4 8 (-73497021881303) true).map Grid.toRows)
private def box27785_4_gram29_right : Option (Grid 12) := box27785_4_gram29_rightRows.map Grid.ofRows
private theorem box27785_4_gram29_right_eq : splitChild? row27785Orientation.signs box27785_4_gram29_run0 0 0 4 8 (-73497021881303) true = box27785_4_gram29_right := by decide +kernel

private def box27785_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram29_left.bind (run row27785Orientation.signs 32 0x517475627652715276b1b78152717621752152b6b1756175b59376b2b56261527532b28182715271954153412180327052b6b27675a480a470a4738495a354a3b593b19376b2b781b28152818271a0512180a94085a473a471a450a4a784b384a384b184a184a08481939843))).map Grid.toRows)
private def box27785_4_gram30_run0 : Option (Grid 12) := box27785_4_gram30_run0Rows.map Grid.ofRows
private theorem box27785_4_gram30_run0_eq : (box27785_4_gram29_left.bind (run row27785Orientation.signs 32 0x517475627652715276b1b78152717621752152b6b1756175b59376b2b56261527532b28182715271954153412180327052b6b27675a480a470a4738495a354a3b593b19376b2b781b28152818271a0512180a94085a473a471a450a4a784b384a384b184a184a08481939843)) = box27785_4_gram30_run0 := by decide +kernel

private def box27785_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram30_run0.bind (run row27785Orientation.signs 22 0x517475627652715276b1b78152717621752152b6b1756175b59376b2b56261527532b2818271527195415341))).map Grid.toRows)
private def box27785_4_gram30_run32 : Option (Grid 12) := box27785_4_gram30_run32Rows.map Grid.ofRows
private theorem box27785_4_gram30_run32_eq : (box27785_4_gram30_run0.bind (run row27785Orientation.signs 22 0x517475627652715276b1b78152717621752152b6b1756175b59376b2b56261527532b2818271527195415341)) = box27785_4_gram30_run32 := by decide +kernel

private theorem box27785_4_gram30_run : box27785_4_gram29_left.bind (run row27785Orientation.signs 54 0x517475627652715276b1b78152717621752152b6b1756175b59376b2b56261527532b28182715271954153412180327052b6b27675a480a470a4738495a354a3b593b19376b2b781b28152818271a0512180a94085a473a471a450a4a784b384a384b184a184a08481939843) = box27785_4_gram30_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0x517475627652715276b1b78152717621752152b6b1756175b59376b2b56261527532b28182715271954153412180327052b6b27675a480a470a4738495a354a3b593b19376b2b781b28152818271a0512180a94085a473a471a450a4a784b384a384b184a184a08481939843 box27785_4_gram30_run0_eq (box27785_4_gram30_run32_eq)

def box27785_4_gram30 : Tree 12 := .close 54 0x517475627652715276b1b78152717621752152b6b1756175b59376b2b56261527532b28182715271954153412180327052b6b27675a480a470a4738495a354a3b593b19376b2b781b28152818271a0512180a94085a473a471a450a4a784b384a384b184a184a08481939843
private theorem box27785_4_gram30_checked : box27785_4_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram30_run (by decide +kernel)

private def box27785_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram29_right.bind (run row27785Orientation.signs 25 0x7251752152b621b6617575a454a3b193b281b571827176212180b39861a571a4a7847584a384b184a1848193984385438043))).map Grid.toRows)
private def box27785_4_gram31_run0 : Option (Grid 12) := box27785_4_gram31_run0Rows.map Grid.ofRows
private theorem box27785_4_gram31_run0_eq : (box27785_4_gram29_right.bind (run row27785Orientation.signs 25 0x7251752152b621b6617575a454a3b193b281b571827176212180b39861a571a4a7847584a384b184a1848193984385438043)) = box27785_4_gram31_run0 := by decide +kernel

private theorem box27785_4_gram31_run : box27785_4_gram29_right.bind (run row27785Orientation.signs 25 0x7251752152b621b6617575a454a3b193b281b571827176212180b39861a571a4a7847584a384b184a1848193984385438043) = box27785_4_gram31_run0 :=
  box27785_4_gram31_run0_eq

def box27785_4_gram31 : Tree 12 := .close 25 0x7251752152b621b6617575a454a3b193b281b571827176212180b39861a571a4a7847584a384b184a1848193984385438043
private theorem box27785_4_gram31_checked : box27785_4_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram31_run (by decide +kernel)

def box27785_4_gram29 : Tree 12 := .split 26 0x82712180827195415341218054a381939843827121808270984075a470a4a384a08454a3b19391438143a0438043a04154314031 4 8 (-73497021881303) box27785_4_gram30 box27785_4_gram31
private theorem box27785_4_gram29_checked : box27785_4_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram29_run box27785_4_gram29_left_eq box27785_4_gram29_right_eq box27785_4_gram30_checked box27785_4_gram31_checked

private def box27785_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram28_right.bind (run row27785Orientation.signs 5 0xb384a0439043a0414031))).map Grid.toRows)
private def box27785_4_gram32_run0 : Option (Grid 12) := box27785_4_gram32_run0Rows.map Grid.ofRows
private theorem box27785_4_gram32_run0_eq : (box27785_4_gram28_right.bind (run row27785Orientation.signs 5 0xb384a0439043a0414031)) = box27785_4_gram32_run0 := by decide +kernel

private theorem box27785_4_gram32_run : box27785_4_gram28_right.bind (run row27785Orientation.signs 5 0xb384a0439043a0414031) = box27785_4_gram32_run0 :=
  box27785_4_gram32_run0_eq

private def box27785_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram32_run0 0 0 4 8 (-73497021881303) false).map Grid.toRows)
private def box27785_4_gram32_left : Option (Grid 12) := box27785_4_gram32_leftRows.map Grid.ofRows
private theorem box27785_4_gram32_left_eq : splitChild? row27785Orientation.signs box27785_4_gram32_run0 0 0 4 8 (-73497021881303) false = box27785_4_gram32_left := by decide +kernel

private def box27785_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram32_run0 0 0 4 8 (-73497021881303) true).map Grid.toRows)
private def box27785_4_gram32_right : Option (Grid 12) := box27785_4_gram32_rightRows.map Grid.ofRows
private theorem box27785_4_gram32_right_eq : splitChild? row27785Orientation.signs box27785_4_gram32_run0 0 0 4 8 (-73497021881303) true = box27785_4_gram32_right := by decide +kernel

private def box27785_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram32_left.bind (run row27785Orientation.signs 21 0x64b775a3a273a3b8b7a8ba84ba74b4903270a940a28775a470a4a784b3847384a184b084a084b0838043))).map Grid.toRows)
private def box27785_4_gram33_run0 : Option (Grid 12) := box27785_4_gram33_run0Rows.map Grid.ofRows
private theorem box27785_4_gram33_run0_eq : (box27785_4_gram32_left.bind (run row27785Orientation.signs 21 0x64b775a3a273a3b8b7a8ba84ba74b4903270a940a28775a470a4a784b3847384a184b084a084b0838043)) = box27785_4_gram33_run0 := by decide +kernel

private theorem box27785_4_gram33_run : box27785_4_gram32_left.bind (run row27785Orientation.signs 21 0x64b775a3a273a3b8b7a8ba84ba74b4903270a940a28775a470a4a784b3847384a184b084a084b0838043) = box27785_4_gram33_run0 :=
  box27785_4_gram33_run0_eq

private def box27785_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram33_run0 0 0 3 4 (114574681867109) false).map Grid.toRows)
private def box27785_4_gram33_left : Option (Grid 12) := box27785_4_gram33_leftRows.map Grid.ofRows
private theorem box27785_4_gram33_left_eq : splitChild? row27785Orientation.signs box27785_4_gram33_run0 0 0 3 4 (114574681867109) false = box27785_4_gram33_left := by decide +kernel

private def box27785_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram33_run0 0 0 3 4 (114574681867109) true).map Grid.toRows)
private def box27785_4_gram33_right : Option (Grid 12) := box27785_4_gram33_rightRows.map Grid.ofRows
private theorem box27785_4_gram33_right_eq : splitChild? row27785Orientation.signs box27785_4_gram33_run0 0 0 3 4 (114574681867109) true = box27785_4_gram33_right := by decide +kernel

private def box27785_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram33_left.bind (run row27785Orientation.signs 32 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671b57132a0b490645085a964b752b685a495a354a3a273b0727532b571b27142b032a07620b7a852b660b475a473a471a4a384b08452a3a193a273607254a164817381b571b27195419031b490218082703270ba40a9409840a34075a471a470a450a47384a184b084a08454a3b193a193b08391438143a0439043804354314031))).map Grid.toRows)
private def box27785_4_gram34_run0 : Option (Grid 12) := box27785_4_gram34_run0Rows.map Grid.ofRows
private theorem box27785_4_gram34_run0_eq : (box27785_4_gram33_left.bind (run row27785Orientation.signs 32 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671b57132a0b490645085a964b752b685a495a354a3a273b0727532b571b27142b032a07620b7a852b660b475a473a471a4a384b08452a3a193a273607254a164817381b571b27195419031b490218082703270ba40a9409840a34075a471a470a450a47384a184b084a08454a3b193a193b08391438143a0439043804354314031)) = box27785_4_gram34_run0 := by decide +kernel

private def box27785_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram34_run0.bind (run row27785Orientation.signs 32 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671b57132a0b490645085a964b752b685a495a354a3a273b0727532b571b27142b032a07620b7a852b660b475a473a471a4a384b08452a3a193a273607254a16481))).map Grid.toRows)
private def box27785_4_gram34_run32 : Option (Grid 12) := box27785_4_gram34_run32Rows.map Grid.ofRows
private theorem box27785_4_gram34_run32_eq : (box27785_4_gram34_run0.bind (run row27785Orientation.signs 32 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671b57132a0b490645085a964b752b685a495a354a3a273b0727532b571b27142b032a07620b7a852b660b475a473a471a4a384b08452a3a193a273607254a16481)) = box27785_4_gram34_run32 := by decide +kernel

private def box27785_4_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram34_run32.bind (run row27785Orientation.signs 13 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671))).map Grid.toRows)
private def box27785_4_gram34_run64 : Option (Grid 12) := box27785_4_gram34_run64Rows.map Grid.ofRows
private theorem box27785_4_gram34_run64_eq : (box27785_4_gram34_run32.bind (run row27785Orientation.signs 13 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671)) = box27785_4_gram34_run64 := by decide +kernel

private theorem box27785_4_gram34_run : box27785_4_gram33_left.bind (run row27785Orientation.signs 77 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671b57132a0b490645085a964b752b685a495a354a3a273b0727532b571b27142b032a07620b7a852b660b475a473a471a4a384b08452a3a193a273607254a164817381b571b27195419031b490218082703270ba40a9409840a34075a471a470a450a47384a184b084a08454a3b193a193b08391438143a0439043804354314031) = box27785_4_gram34_run64 :=
  run_from_eq row27785Orientation.signs 32 45 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671b57132a0b490645085a964b752b685a495a354a3a273b0727532b571b27142b032a07620b7a852b660b475a473a471a4a384b08452a3a193a273607254a164817381b571b27195419031b490218082703270ba40a9409840a34075a471a470a450a47384a184b084a08454a3b193a193b08391438143a0439043804354314031 box27785_4_gram34_run0_eq (run_from_eq row27785Orientation.signs 32 13 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671b57132a0b490645085a964b752b685a495a354a3a273b0727532b571b27142b032a07620b7a852b660b475a473a471a4a384b08452a3a193a273607254a16481 box27785_4_gram34_run32_eq (box27785_4_gram34_run64_eq))

def box27785_4_gram34 : Tree 12 := .close 77 0xb460642042b76485b26586b460b4b084b06452a3a273a2538671b57132a0b490645085a964b752b685a495a354a3a273b0727532b571b27142b032a07620b7a852b660b475a473a471a4a384b08452a3a193a273607254a164817381b571b27195419031b490218082703270ba40a9409840a34075a471a470a450a47384a184b084a08454a3b193a193b08391438143a0439043804354314031
private theorem box27785_4_gram34_checked : box27785_4_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram34_run (by decide +kernel)

private def box27785_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram33_right.bind (run row27785Orientation.signs 32 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b3947194ba84b193a193a273a2537532974132a0b490a940a3b852b697b4b394ba84b1848193b083a2735273b57132a0b490984071a4b3847384b184b084a084b193a19398439143b043a043904380434031))).map Grid.toRows)
private def box27785_4_gram35_run0 : Option (Grid 12) := box27785_4_gram35_run0Rows.map Grid.ofRows
private theorem box27785_4_gram35_run0_eq : (box27785_4_gram33_right.bind (run row27785Orientation.signs 32 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b3947194ba84b193a193a273a2537532974132a0b490a940a3b852b697b4b394ba84b1848193b083a2735273b57132a0b490984071a4b3847384b184b084a084b193a19398439143b043a043904380434031)) = box27785_4_gram35_run0 := by decide +kernel

private def box27785_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram35_run0.bind (run row27785Orientation.signs 22 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b3947194ba84b193a193a273a25375329741))).map Grid.toRows)
private def box27785_4_gram35_run32 : Option (Grid 12) := box27785_4_gram35_run32Rows.map Grid.ofRows
private theorem box27785_4_gram35_run32_eq : (box27785_4_gram35_run0.bind (run row27785Orientation.signs 22 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b3947194ba84b193a193a273a25375329741)) = box27785_4_gram35_run32 := by decide +kernel

private theorem box27785_4_gram35_run : box27785_4_gram33_right.bind (run row27785Orientation.signs 54 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b3947194ba84b193a193a273a2537532974132a0b490a940a3b852b697b4b394ba84b1848193b083a2735273b57132a0b490984071a4b3847384b184b084a084b193a19398439143b043a043904380434031) = box27785_4_gram35_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b3947194ba84b193a193a273a2537532974132a0b490a940a3b852b697b4b394ba84b1848193b083a2735273b57132a0b490984071a4b3847384b184b084a084b193a19398439143b043a043904380434031 box27785_4_gram35_run0_eq (box27785_4_gram35_run32_eq)

def box27785_4_gram35 : Tree 12 := .close 54 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b3947194ba84b193a193a273a2537532974132a0b490a940a3b852b697b4b394ba84b1848193b083a2735273b57132a0b490984071a4b3847384b184b084a084b193a19398439143b043a043904380434031
private theorem box27785_4_gram35_checked : box27785_4_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram35_run (by decide +kernel)

def box27785_4_gram33 : Tree 12 := .split 21 0x64b775a3a273a3b8b7a8ba84ba74b4903270a940a28775a470a4a784b3847384a184b084a084b0838043 3 4 (114574681867109) box27785_4_gram34 box27785_4_gram35
private theorem box27785_4_gram33_checked : box27785_4_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram33_run box27785_4_gram33_left_eq box27785_4_gram33_right_eq box27785_4_gram34_checked box27785_4_gram35_checked

private def box27785_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram32_right.bind (run row27785Orientation.signs 5 0x9840a28775a4a784b184))).map Grid.toRows)
private def box27785_4_gram36_run0 : Option (Grid 12) := box27785_4_gram36_run0Rows.map Grid.ofRows
private theorem box27785_4_gram36_run0_eq : (box27785_4_gram32_right.bind (run row27785Orientation.signs 5 0x9840a28775a4a784b184)) = box27785_4_gram36_run0 := by decide +kernel

private theorem box27785_4_gram36_run : box27785_4_gram32_right.bind (run row27785Orientation.signs 5 0x9840a28775a4a784b184) = box27785_4_gram36_run0 :=
  box27785_4_gram36_run0_eq

private def box27785_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram36_run0 0 0 3 4 (114574681867109) false).map Grid.toRows)
private def box27785_4_gram36_left : Option (Grid 12) := box27785_4_gram36_leftRows.map Grid.ofRows
private theorem box27785_4_gram36_left_eq : splitChild? row27785Orientation.signs box27785_4_gram36_run0 0 0 3 4 (114574681867109) false = box27785_4_gram36_left := by decide +kernel

private def box27785_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram36_run0 0 0 3 4 (114574681867109) true).map Grid.toRows)
private def box27785_4_gram36_right : Option (Grid 12) := box27785_4_gram36_rightRows.map Grid.ofRows
private theorem box27785_4_gram36_right_eq : splitChild? row27785Orientation.signs box27785_4_gram36_run0 0 0 3 4 (114574681867109) true = box27785_4_gram36_right := by decide +kernel

private def box27785_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram36_left.bind (run row27785Orientation.signs 28 0x21b6617571a475a3a19376b2b781b281827121808270a940b19861a573a471a470a4a3847384a184a084b193a19381939843914390438043))).map Grid.toRows)
private def box27785_4_gram37_run0 : Option (Grid 12) := box27785_4_gram37_run0Rows.map Grid.ofRows
private theorem box27785_4_gram37_run0_eq : (box27785_4_gram36_left.bind (run row27785Orientation.signs 28 0x21b6617571a475a3a19376b2b781b281827121808270a940b19861a573a471a470a4a3847384a184a084b193a19381939843914390438043)) = box27785_4_gram37_run0 := by decide +kernel

private theorem box27785_4_gram37_run : box27785_4_gram36_left.bind (run row27785Orientation.signs 28 0x21b6617571a475a3a19376b2b781b281827121808270a940b19861a573a471a470a4a3847384a184a084b193a19381939843914390438043) = box27785_4_gram37_run0 :=
  box27785_4_gram37_run0_eq

def box27785_4_gram37 : Tree 12 := .close 28 0x21b6617571a475a3a19376b2b781b281827121808270a940b19861a573a471a470a4a3847384a184a084b193a19381939843914390438043
private theorem box27785_4_gram37_checked : box27785_4_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram37_run (by decide +kernel)

private def box27785_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram36_right.bind (run row27785Orientation.signs 32 0x52b652a3a273b571b2712130b7a875a3b19332a073a471a4ba84b384a384a193a273a341ba90b4903270ba4070a47384a184b084a084b08391438143a043904380434031))).map Grid.toRows)
private def box27785_4_gram38_run0 : Option (Grid 12) := box27785_4_gram38_run0Rows.map Grid.ofRows
private theorem box27785_4_gram38_run0_eq : (box27785_4_gram36_right.bind (run row27785Orientation.signs 32 0x52b652a3a273b571b2712130b7a875a3b19332a073a471a4ba84b384a384a193a273a341ba90b4903270ba4070a47384a184b084a084b08391438143a043904380434031)) = box27785_4_gram38_run0 := by decide +kernel

private def box27785_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram38_run0.bind (run row27785Orientation.signs 2 0x52b652a3))).map Grid.toRows)
private def box27785_4_gram38_run32 : Option (Grid 12) := box27785_4_gram38_run32Rows.map Grid.ofRows
private theorem box27785_4_gram38_run32_eq : (box27785_4_gram38_run0.bind (run row27785Orientation.signs 2 0x52b652a3)) = box27785_4_gram38_run32 := by decide +kernel

private theorem box27785_4_gram38_run : box27785_4_gram36_right.bind (run row27785Orientation.signs 34 0x52b652a3a273b571b2712130b7a875a3b19332a073a471a4ba84b384a384a193a273a341ba90b4903270ba4070a47384a184b084a084b08391438143a043904380434031) = box27785_4_gram38_run32 :=
  run_from_eq row27785Orientation.signs 32 2 0x52b652a3a273b571b2712130b7a875a3b19332a073a471a4ba84b384a384a193a273a341ba90b4903270ba4070a47384a184b084a084b08391438143a043904380434031 box27785_4_gram38_run0_eq (box27785_4_gram38_run32_eq)

def box27785_4_gram38 : Tree 12 := .close 34 0x52b652a3a273b571b2712130b7a875a3b19332a073a471a4ba84b384a384a193a273a341ba90b4903270ba4070a47384a184b084a084b08391438143a043904380434031
private theorem box27785_4_gram38_checked : box27785_4_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram38_run (by decide +kernel)

def box27785_4_gram36 : Tree 12 := .split 5 0x9840a28775a4a784b184 3 4 (114574681867109) box27785_4_gram37 box27785_4_gram38
private theorem box27785_4_gram36_checked : box27785_4_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram36_run box27785_4_gram36_left_eq box27785_4_gram36_right_eq box27785_4_gram37_checked box27785_4_gram38_checked

def box27785_4_gram32 : Tree 12 := .split 5 0xb384a0439043a0414031 4 8 (-73497021881303) box27785_4_gram33 box27785_4_gram36
private theorem box27785_4_gram32_checked : box27785_4_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram32_run box27785_4_gram32_left_eq box27785_4_gram32_right_eq box27785_4_gram33_checked box27785_4_gram36_checked

def box27785_4_gram28 : Tree 12 := .split 4 0x71a4a184a187a784 3 4 (104456861777546) box27785_4_gram29 box27785_4_gram32
private theorem box27785_4_gram28_checked : box27785_4_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram28_run box27785_4_gram28_left_eq box27785_4_gram28_right_eq box27785_4_gram29_checked box27785_4_gram32_checked

def box27785_4_gram18 : Tree 12 := .split 1 0xb384 4 8 (-84615438271981) box27785_4_gram19 box27785_4_gram28
private theorem box27785_4_gram18_checked : box27785_4_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram18_run box27785_4_gram18_left_eq box27785_4_gram18_right_eq box27785_4_gram19_checked box27785_4_gram28_checked

def box27785_4_gram14 : Tree 12 := .split 0 0x0 3 4 (84221221598420) box27785_4_gram15 box27785_4_gram18
private theorem box27785_4_gram14_checked : box27785_4_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram14_run box27785_4_gram14_left_eq box27785_4_gram14_right_eq box27785_4_gram15_checked box27785_4_gram18_checked

private def box27785_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram13_right.bind (run row27785Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27785_4_gram39_run0 : Option (Grid 12) := box27785_4_gram39_run0Rows.map Grid.ofRows
private theorem box27785_4_gram39_run0_eq : (box27785_4_gram13_right.bind (run row27785Orientation.signs 3 0xa78484a7a784)) = box27785_4_gram39_run0 := by decide +kernel

private theorem box27785_4_gram39_run : box27785_4_gram13_right.bind (run row27785Orientation.signs 3 0xa78484a7a784) = box27785_4_gram39_run0 :=
  box27785_4_gram39_run0_eq

def box27785_4_gram39 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27785_4_gram39_checked : box27785_4_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram39_run (by decide +kernel)

def box27785_4_gram13 : Tree 12 := .split 1 0x5431 4 8 (-62378605490624) box27785_4_gram14 box27785_4_gram39
theorem box27785_4_gram13_checked : box27785_4_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram13_run box27785_4_gram13_left_eq box27785_4_gram13_right_eq box27785_4_gram14_checked box27785_4_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
