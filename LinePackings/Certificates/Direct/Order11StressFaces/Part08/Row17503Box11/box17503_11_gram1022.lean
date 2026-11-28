module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram956_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_11_gram1022_run0 : Option (Grid 11) := box17503_11_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1022_run0_eq : (box17503_11_gram956_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram1022_run0 := by decide +kernel

private theorem box17503_11_gram1022_run : box17503_11_gram956_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram1022_run0 :=
  box17503_11_gram1022_run0_eq

private def box17503_11_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1022_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram1022_left : Option (Grid 11) := box17503_11_gram1022_leftRows.map Grid.ofRows
private theorem box17503_11_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1022_run0 0 0 1 8 (175158244879040) false = box17503_11_gram1022_left := by decide +kernel

private def box17503_11_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1022_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram1022_right : Option (Grid 11) := box17503_11_gram1022_rightRows.map Grid.ofRows
private theorem box17503_11_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1022_run0 0 0 1 8 (175158244879040) true = box17503_11_gram1022_right := by decide +kernel

private def box17503_11_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1022_left.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_11_gram1023_run0 : Option (Grid 11) := box17503_11_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1023_run0_eq : (box17503_11_gram1022_left.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_11_gram1023_run0 := by decide +kernel

private theorem box17503_11_gram1023_run : box17503_11_gram1022_left.bind (run row17503Orientation.signs 2 0x93818031) = box17503_11_gram1023_run0 :=
  box17503_11_gram1023_run0_eq

private def box17503_11_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1023_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram1023_left : Option (Grid 11) := box17503_11_gram1023_leftRows.map Grid.ofRows
private theorem box17503_11_gram1023_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1023_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram1023_left := by decide +kernel

private def box17503_11_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1023_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram1023_right : Option (Grid 11) := box17503_11_gram1023_rightRows.map Grid.ofRows
private theorem box17503_11_gram1023_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1023_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram1023_right := by decide +kernel

private def box17503_11_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1023_left.bind (run row17503Orientation.signs 8 0x938143819031503153a891a851a884a1a381))).map Grid.toRows)
private def box17503_11_gram1024_run0 : Option (Grid 11) := box17503_11_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1024_run0_eq : (box17503_11_gram1023_left.bind (run row17503Orientation.signs 8 0x938143819031503153a891a851a884a1a381)) = box17503_11_gram1024_run0 := by decide +kernel

private def box17503_11_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1024_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_11_gram1024_run8 : Option (Grid 11) := box17503_11_gram1024_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1024_run8_eq : (box17503_11_gram1024_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_11_gram1024_run8 := by decide +kernel

private theorem box17503_11_gram1024_run : box17503_11_gram1023_left.bind (run row17503Orientation.signs 9 0x938143819031503153a891a851a884a1a381) = box17503_11_gram1024_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938143819031503153a891a851a884a1a381 box17503_11_gram1024_run0_eq (box17503_11_gram1024_run8_eq)

private def box17503_11_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1024_run8 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1024_left : Option (Grid 11) := box17503_11_gram1024_leftRows.map Grid.ofRows
private theorem box17503_11_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1024_run8 0 0 1 10 (136994537865100) false = box17503_11_gram1024_left := by decide +kernel

private def box17503_11_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1024_run8 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1024_right : Option (Grid 11) := box17503_11_gram1024_rightRows.map Grid.ofRows
private theorem box17503_11_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1024_run8 0 0 1 10 (136994537865100) true = box17503_11_gram1024_right := by decide +kernel

private def box17503_11_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1024_left.bind (run row17503Orientation.signs 7 0x619464a995a8954384a154a1a941))).map Grid.toRows)
private def box17503_11_gram1025_run0 : Option (Grid 11) := box17503_11_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1025_run0_eq : (box17503_11_gram1024_left.bind (run row17503Orientation.signs 7 0x619464a995a8954384a154a1a941)) = box17503_11_gram1025_run0 := by decide +kernel

private theorem box17503_11_gram1025_run : box17503_11_gram1024_left.bind (run row17503Orientation.signs 7 0x619464a995a8954384a154a1a941) = box17503_11_gram1025_run0 :=
  box17503_11_gram1025_run0_eq

private def box17503_11_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1025_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1025_left : Option (Grid 11) := box17503_11_gram1025_leftRows.map Grid.ofRows
private theorem box17503_11_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1025_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1025_left := by decide +kernel

private def box17503_11_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1025_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1025_right : Option (Grid 11) := box17503_11_gram1025_rightRows.map Grid.ofRows
private theorem box17503_11_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1025_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1025_right := by decide +kernel

private def box17503_11_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1025_left.bind (run row17503Orientation.signs 8 0x6130632063103210217661946152605265716480612061946052657164806120605265717251403175a14381867161a850a85198718387a184a1a0818031))).map Grid.toRows)
private def box17503_11_gram1026_run0 : Option (Grid 11) := box17503_11_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1026_run0_eq : (box17503_11_gram1025_left.bind (run row17503Orientation.signs 8 0x6130632063103210217661946152605265716480612061946052657164806120605265717251403175a14381867161a850a85198718387a184a1a0818031)) = box17503_11_gram1026_run0 := by decide +kernel

private def box17503_11_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1026_run0.bind (run row17503Orientation.signs 8 0x6130632063103210217661946152605265716480612061946052657164806120605265717251403175a143818671))).map Grid.toRows)
private def box17503_11_gram1026_run8 : Option (Grid 11) := box17503_11_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1026_run8_eq : (box17503_11_gram1026_run0.bind (run row17503Orientation.signs 8 0x6130632063103210217661946152605265716480612061946052657164806120605265717251403175a143818671)) = box17503_11_gram1026_run8 := by decide +kernel

private def box17503_11_gram1026_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1026_run8.bind (run row17503Orientation.signs 8 0x613063206310321021766194615260526571648061206194605265716480))).map Grid.toRows)
private def box17503_11_gram1026_run16 : Option (Grid 11) := box17503_11_gram1026_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1026_run16_eq : (box17503_11_gram1026_run8.bind (run row17503Orientation.signs 8 0x613063206310321021766194615260526571648061206194605265716480)) = box17503_11_gram1026_run16 := by decide +kernel

private def box17503_11_gram1026_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1026_run16.bind (run row17503Orientation.signs 7 0x6130632063103210217661946152))).map Grid.toRows)
private def box17503_11_gram1026_run24 : Option (Grid 11) := box17503_11_gram1026_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1026_run24_eq : (box17503_11_gram1026_run16.bind (run row17503Orientation.signs 7 0x6130632063103210217661946152)) = box17503_11_gram1026_run24 := by decide +kernel

private theorem box17503_11_gram1026_run : box17503_11_gram1025_left.bind (run row17503Orientation.signs 31 0x6130632063103210217661946152605265716480612061946052657164806120605265717251403175a14381867161a850a85198718387a184a1a0818031) = box17503_11_gram1026_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x6130632063103210217661946152605265716480612061946052657164806120605265717251403175a14381867161a850a85198718387a184a1a0818031 box17503_11_gram1026_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x6130632063103210217661946152605265716480612061946052657164806120605265717251403175a143818671 box17503_11_gram1026_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x613063206310321021766194615260526571648061206194605265716480 box17503_11_gram1026_run16_eq (box17503_11_gram1026_run24_eq)))

def box17503_11_gram1026 : Tree 11 := .close 31 0x6130632063103210217661946152605265716480612061946052657164806120605265717251403175a14381867161a850a85198718387a184a1a0818031
private theorem box17503_11_gram1026_checked : box17503_11_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1025_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1026_run (by decide +kernel)

private def box17503_11_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1025_right.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a891a851a890a850a85198718387a184a140a1a981a3814381a081908184318031))).map Grid.toRows)
private def box17503_11_gram1027_run0 : Option (Grid 11) := box17503_11_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1027_run0_eq : (box17503_11_gram1025_right.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a891a851a890a850a85198718387a184a140a1a981a3814381a081908184318031)) = box17503_11_gram1027_run0 := by decide +kernel

private def box17503_11_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1027_run0.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a891a851a890a850a85198718387a184a1))).map Grid.toRows)
private def box17503_11_gram1027_run8 : Option (Grid 11) := box17503_11_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1027_run8_eq : (box17503_11_gram1027_run0.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a891a851a890a850a85198718387a184a1)) = box17503_11_gram1027_run8 := by decide +kernel

private def box17503_11_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1027_run8.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a8))).map Grid.toRows)
private def box17503_11_gram1027_run16 : Option (Grid 11) := box17503_11_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1027_run16_eq : (box17503_11_gram1027_run8.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a8)) = box17503_11_gram1027_run16 := by decide +kernel

private def box17503_11_gram1027_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1027_run16.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a1))).map Grid.toRows)
private def box17503_11_gram1027_run24 : Option (Grid 11) := box17503_11_gram1027_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1027_run24_eq : (box17503_11_gram1027_run16.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a1)) = box17503_11_gram1027_run24 := by decide +kernel

private def box17503_11_gram1027_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1027_run24.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a251503121503210))).map Grid.toRows)
private def box17503_11_gram1027_run32 : Option (Grid 11) := box17503_11_gram1027_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1027_run32_eq : (box17503_11_gram1027_run24.bind (run row17503Orientation.signs 8 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a251503121503210)) = box17503_11_gram1027_run32 := by decide +kernel

private def box17503_11_gram1027_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1027_run32.bind (run row17503Orientation.signs 8 0x10766194608470626152605265717261869064802130612032956194))).map Grid.toRows)
private def box17503_11_gram1027_run40 : Option (Grid 11) := box17503_11_gram1027_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1027_run40_eq : (box17503_11_gram1027_run32.bind (run row17503Orientation.signs 8 0x10766194608470626152605265717261869064802130612032956194)) = box17503_11_gram1027_run40 := by decide +kernel

private def box17503_11_gram1027_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1027_run40.bind (run row17503Orientation.signs 6 0x107661946084706261526052))).map Grid.toRows)
private def box17503_11_gram1027_run48 : Option (Grid 11) := box17503_11_gram1027_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1027_run48_eq : (box17503_11_gram1027_run40.bind (run row17503Orientation.signs 6 0x107661946084706261526052)) = box17503_11_gram1027_run48 := by decide +kernel

private theorem box17503_11_gram1027_run : box17503_11_gram1025_right.bind (run row17503Orientation.signs 54 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a891a851a890a850a85198718387a184a140a1a981a3814381a081908184318031) = box17503_11_gram1027_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a891a851a890a850a85198718387a184a140a1a981a3814381a081908184318031 box17503_11_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a891a851a890a850a85198718387a184a1 box17503_11_gram1027_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a8 box17503_11_gram1027_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a1 box17503_11_gram1027_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a251503121503210 box17503_11_gram1027_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x10766194608470626152605265717261869064802130612032956194 box17503_11_gram1027_run40_eq (box17503_11_gram1027_run48_eq))))))

def box17503_11_gram1027 : Tree 11 := .close 54 0x1076619460847062615260526571726186906480213061203295619492a3605286716571a25150312150321064a961a995a851986194504375a154a193814381a9414031215064a995a853a891a851a890a850a85198718387a184a140a1a981a3814381a081908184318031
private theorem box17503_11_gram1027_checked : box17503_11_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1025_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1027_run (by decide +kernel)

def box17503_11_gram1025 : Tree 11 := .split 7 0x619464a995a8954384a154a1a941 1 8 (163049309957412) box17503_11_gram1026 box17503_11_gram1027
private theorem box17503_11_gram1025_checked : box17503_11_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1024_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1025_run box17503_11_gram1025_left_eq box17503_11_gram1025_right_eq box17503_11_gram1026_checked box17503_11_gram1027_checked

private def box17503_11_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1024_right.bind (run row17503Orientation.signs 8 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a8619484919381a941a31064a975a891a891a47183954387a184a154a140a1a081a941a031))).map Grid.toRows)
private def box17503_11_gram1028_run0 : Option (Grid 11) := box17503_11_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1028_run0_eq : (box17503_11_gram1024_right.bind (run row17503Orientation.signs 8 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a8619484919381a941a31064a975a891a891a47183954387a184a154a140a1a081a941a031)) = box17503_11_gram1028_run0 := by decide +kernel

private def box17503_11_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1028_run0.bind (run row17503Orientation.signs 8 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a8619484919381a941a31064a975a891a891a47183))).map Grid.toRows)
private def box17503_11_gram1028_run8 : Option (Grid 11) := box17503_11_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1028_run8_eq : (box17503_11_gram1028_run0.bind (run row17503Orientation.signs 8 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a8619484919381a941a31064a975a891a891a47183)) = box17503_11_gram1028_run8 := by decide +kernel

private def box17503_11_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1028_run8.bind (run row17503Orientation.signs 8 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a861948491))).map Grid.toRows)
private def box17503_11_gram1028_run16 : Option (Grid 11) := box17503_11_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1028_run16_eq : (box17503_11_gram1028_run8.bind (run row17503Orientation.signs 8 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a861948491)) = box17503_11_gram1028_run16 := by decide +kernel

private def box17503_11_gram1028_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1028_run16.bind (run row17503Orientation.signs 8 0x86308610631060846052657186906130631050986394619460849062869064806084906260528671657150315198928561946084))).map Grid.toRows)
private def box17503_11_gram1028_run24 : Option (Grid 11) := box17503_11_gram1028_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1028_run24_eq : (box17503_11_gram1028_run16.bind (run row17503Orientation.signs 8 0x86308610631060846052657186906130631050986394619460849062869064806084906260528671657150315198928561946084)) = box17503_11_gram1028_run24 := by decide +kernel

private def box17503_11_gram1028_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1028_run24.bind (run row17503Orientation.signs 8 0x863086106310608460526571869061306310509863946194608490628690648060849062))).map Grid.toRows)
private def box17503_11_gram1028_run32 : Option (Grid 11) := box17503_11_gram1028_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1028_run32_eq : (box17503_11_gram1028_run24.bind (run row17503Orientation.signs 8 0x863086106310608460526571869061306310509863946194608490628690648060849062)) = box17503_11_gram1028_run32 := by decide +kernel

private def box17503_11_gram1028_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1028_run32.bind (run row17503Orientation.signs 8 0x8630861063106084605265718690613063105098))).map Grid.toRows)
private def box17503_11_gram1028_run40 : Option (Grid 11) := box17503_11_gram1028_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1028_run40_eq : (box17503_11_gram1028_run32.bind (run row17503Orientation.signs 8 0x8630861063106084605265718690613063105098)) = box17503_11_gram1028_run40 := by decide +kernel

private def box17503_11_gram1028_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1028_run40.bind (run row17503Orientation.signs 2 0x86308610))).map Grid.toRows)
private def box17503_11_gram1028_run48 : Option (Grid 11) := box17503_11_gram1028_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1028_run48_eq : (box17503_11_gram1028_run40.bind (run row17503Orientation.signs 2 0x86308610)) = box17503_11_gram1028_run48 := by decide +kernel

private theorem box17503_11_gram1028_run : box17503_11_gram1024_right.bind (run row17503Orientation.signs 50 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a8619484919381a941a31064a975a891a891a47183954387a184a154a140a1a081a941a031) = box17503_11_gram1028_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a8619484919381a941a31064a975a891a891a47183954387a184a154a140a1a081a941a031 box17503_11_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a8619484919381a941a31064a975a891a891a47183 box17503_11_gram1028_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a861948491 box17503_11_gram1028_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x86308610631060846052657186906130631050986394619460849062869064806084906260528671657150315198928561946084 box17503_11_gram1028_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x863086106310608460526571869061306310509863946194608490628690648060849062 box17503_11_gram1028_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x8630861063106084605265718690613063105098 box17503_11_gram1028_run40_eq (box17503_11_gram1028_run48_eq))))))

def box17503_11_gram1028 : Tree 11 := .close 50 0x863086106310608460526571869061306310509863946194608490628690648060849062605286716571503151989285619460848671903164a961a995a853a8619484919381a941a31064a975a891a891a47183954387a184a154a140a1a081a941a031
private theorem box17503_11_gram1028_checked : box17503_11_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1024_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1028_run (by decide +kernel)

def box17503_11_gram1024 : Tree 11 := .split 9 0x938143819031503153a891a851a884a1a381 1 10 (136994537865100) box17503_11_gram1025 box17503_11_gram1028
private theorem box17503_11_gram1024_checked : box17503_11_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1023_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1024_run box17503_11_gram1024_left_eq box17503_11_gram1024_right_eq box17503_11_gram1025_checked box17503_11_gram1028_checked

private def box17503_11_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1023_right.bind (run row17503Orientation.signs 2 0x903191a8))).map Grid.toRows)
private def box17503_11_gram1029_run0 : Option (Grid 11) := box17503_11_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1029_run0_eq : (box17503_11_gram1023_right.bind (run row17503Orientation.signs 2 0x903191a8)) = box17503_11_gram1029_run0 := by decide +kernel

private theorem box17503_11_gram1029_run : box17503_11_gram1023_right.bind (run row17503Orientation.signs 2 0x903191a8) = box17503_11_gram1029_run0 :=
  box17503_11_gram1029_run0_eq

private def box17503_11_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1029_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1029_left : Option (Grid 11) := box17503_11_gram1029_leftRows.map Grid.ofRows
private theorem box17503_11_gram1029_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1029_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1029_left := by decide +kernel

private def box17503_11_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1029_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1029_right : Option (Grid 11) := box17503_11_gram1029_rightRows.map Grid.ofRows
private theorem box17503_11_gram1029_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1029_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1029_right := by decide +kernel

private def box17503_11_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1029_left.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_11_gram1030_run0 : Option (Grid 11) := box17503_11_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1030_run0_eq : (box17503_11_gram1029_left.bind (run row17503Orientation.signs 1 0xa941)) = box17503_11_gram1030_run0 := by decide +kernel

private theorem box17503_11_gram1030_run : box17503_11_gram1029_left.bind (run row17503Orientation.signs 1 0xa941) = box17503_11_gram1030_run0 :=
  box17503_11_gram1030_run0_eq

private def box17503_11_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1030_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1030_left : Option (Grid 11) := box17503_11_gram1030_leftRows.map Grid.ofRows
private theorem box17503_11_gram1030_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1030_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1030_left := by decide +kernel

private def box17503_11_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1030_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1030_right : Option (Grid 11) := box17503_11_gram1030_rightRows.map Grid.ofRows
private theorem box17503_11_gram1030_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1030_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1030_right := by decide +kernel

private def box17503_11_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1030_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a041954354a14081a25153a851a887a184a1a381938143818031))).map Grid.toRows)
private def box17503_11_gram1031_run0 : Option (Grid 11) := box17503_11_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1031_run0_eq : (box17503_11_gram1030_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a041954354a14081a25153a851a887a184a1a381938143818031)) = box17503_11_gram1031_run0 := by decide +kernel

private def box17503_11_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1031_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a041954354a14081a251))).map Grid.toRows)
private def box17503_11_gram1031_run8 : Option (Grid 11) := box17503_11_gram1031_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1031_run8_eq : (box17503_11_gram1031_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a041954354a14081a251)) = box17503_11_gram1031_run8 := by decide +kernel

private def box17503_11_gram1031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1031_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_11_gram1031_run16 : Option (Grid 11) := box17503_11_gram1031_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1031_run16_eq : (box17503_11_gram1031_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_11_gram1031_run16 := by decide +kernel

private theorem box17503_11_gram1031_run : box17503_11_gram1030_left.bind (run row17503Orientation.signs 18 0xa25121a0a25121a0a081a041954354a14081a25153a851a887a184a1a381938143818031) = box17503_11_gram1031_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a0a25121a0a081a041954354a14081a25153a851a887a184a1a381938143818031 box17503_11_gram1031_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a081a041954354a14081a251 box17503_11_gram1031_run8_eq (box17503_11_gram1031_run16_eq))

private def box17503_11_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1031_run16 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram1031_left : Option (Grid 11) := box17503_11_gram1031_leftRows.map Grid.ofRows
private theorem box17503_11_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1031_run16 0 0 8 10 (-105803749436503) false = box17503_11_gram1031_left := by decide +kernel

private def box17503_11_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1031_run16 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram1031_right : Option (Grid 11) := box17503_11_gram1031_rightRows.map Grid.ofRows
private theorem box17503_11_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1031_run16 0 0 8 10 (-105803749436503) true = box17503_11_gram1031_right := by decide +kernel

private def box17503_11_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1031_left.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a143819081a251a94121a053a891a851a850a8718387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1032_run0 : Option (Grid 11) := box17503_11_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run0_eq : (box17503_11_gram1031_left.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a143819081a251a94121a053a891a851a850a8718387a184a1a381a081a25121a0)) = box17503_11_gram1032_run0 := by decide +kernel

private def box17503_11_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run0.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a143819081a251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_11_gram1032_run8 : Option (Grid 11) := box17503_11_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run8_eq : (box17503_11_gram1032_run0.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a143819081a251a94121a053a891a851a8)) = box17503_11_gram1032_run8 := by decide +kernel

private def box17503_11_gram1032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run8.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a1))).map Grid.toRows)
private def box17503_11_gram1032_run16 : Option (Grid 11) := box17503_11_gram1032_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run16_eq : (box17503_11_gram1032_run8.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a1)) = box17503_11_gram1032_run16 := by decide +kernel

private def box17503_11_gram1032_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run16.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a132518231213032103251213032103251213032103251))).map Grid.toRows)
private def box17503_11_gram1032_run24 : Option (Grid 11) := box17503_11_gram1032_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run24_eq : (box17503_11_gram1032_run16.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a132518231213032103251213032103251213032103251)) = box17503_11_gram1032_run24 := by decide +kernel

private def box17503_11_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run24.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a1325182312130))).map Grid.toRows)
private def box17503_11_gram1032_run32 : Option (Grid 11) := box17503_11_gram1032_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run32_eq : (box17503_11_gram1032_run24.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a1325182312130)) = box17503_11_gram1032_run32 := by decide +kernel

private def box17503_11_gram1032_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run32.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a1725132518231))).map Grid.toRows)
private def box17503_11_gram1032_run40 : Option (Grid 11) := box17503_11_gram1032_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run40_eq : (box17503_11_gram1032_run32.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a1725132518231)) = box17503_11_gram1032_run40 := by decide +kernel

private def box17503_11_gram1032_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run40.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210))).map Grid.toRows)
private def box17503_11_gram1032_run48 : Option (Grid 11) := box17503_11_gram1032_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run48_eq : (box17503_11_gram1032_run40.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210)) = box17503_11_gram1032_run48 := by decide +kernel

private def box17503_11_gram1032_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run48.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a9418231752191802130321072969052))).map Grid.toRows)
private def box17503_11_gram1032_run56 : Option (Grid 11) := box17503_11_gram1032_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run56_eq : (box17503_11_gram1032_run48.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a9418231752191802130321072969052)) = box17503_11_gram1032_run56 := by decide +kernel

private def box17503_11_gram1032_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run56.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381))).map Grid.toRows)
private def box17503_11_gram1032_run64 : Option (Grid 11) := box17503_11_gram1032_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run64_eq : (box17503_11_gram1032_run56.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381)) = box17503_11_gram1032_run64 := by decide +kernel

private def box17503_11_gram1032_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run64.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a17251918021303210))).map Grid.toRows)
private def box17503_11_gram1032_run72 : Option (Grid 11) := box17503_11_gram1032_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run72_eq : (box17503_11_gram1032_run64.bind (run row17503Orientation.signs 8 0x217661947183645365926372615292a17251918021303210)) = box17503_11_gram1032_run72 := by decide +kernel

private def box17503_11_gram1032_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1032_run72.bind (run row17503Orientation.signs 4 0x2176619471836453))).map Grid.toRows)
private def box17503_11_gram1032_run80 : Option (Grid 11) := box17503_11_gram1032_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1032_run80_eq : (box17503_11_gram1032_run72.bind (run row17503Orientation.signs 4 0x2176619471836453)) = box17503_11_gram1032_run80 := by decide +kernel

private theorem box17503_11_gram1032_run : box17503_11_gram1031_left.bind (run row17503Orientation.signs 84 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a143819081a251a94121a053a891a851a850a8718387a184a1a381a081a25121a0) = box17503_11_gram1032_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a143819081a251a94121a053a891a851a850a8718387a184a1a381a081a25121a0 box17503_11_gram1032_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a143819081a251a94121a053a891a851a8 box17503_11_gram1032_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a1 box17503_11_gram1032_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a132518231213032103251213032103251213032103251 box17503_11_gram1032_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a1325182312130 box17503_11_gram1032_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a1725132518231 box17503_11_gram1032_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210 box17503_11_gram1032_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a9418231752191802130321072969052 box17503_11_gram1032_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381 box17503_11_gram1032_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x217661947183645365926372615292a17251918021303210 box17503_11_gram1032_run72_eq (box17503_11_gram1032_run80_eq))))))))))

def box17503_11_gram1032 : Tree 11 := .close 84 0x217661947183645365926372615292a1725191802130321032a9729687a5a2859762905292a19381a941823175219180213032107296905297a175a192a13251a941918021303210a28571839762905292a17251325182312130321087a5a28575a13251823121303210325121303210325121303210325121303210325121303210325121a054a143819081a251a94121a053a891a851a850a8718387a184a1a381a081a25121a0
private theorem box17503_11_gram1032_checked : box17503_11_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1031_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1032_run (by decide +kernel)

private def box17503_11_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1031_right.bind (run row17503Orientation.signs 8 0x718387a5905275a1718392a195a887a5a94375a19081718321a0a2856052438182a051a850a8a28584a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1033_run0 : Option (Grid 11) := box17503_11_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1033_run0_eq : (box17503_11_gram1031_right.bind (run row17503Orientation.signs 8 0x718387a5905275a1718392a195a887a5a94375a19081718321a0a2856052438182a051a850a8a28584a1a381a08182a0)) = box17503_11_gram1033_run0 := by decide +kernel

private def box17503_11_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1033_run0.bind (run row17503Orientation.signs 8 0x718387a5905275a1718392a195a887a5a94375a19081718321a0a28560524381))).map Grid.toRows)
private def box17503_11_gram1033_run8 : Option (Grid 11) := box17503_11_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1033_run8_eq : (box17503_11_gram1033_run0.bind (run row17503Orientation.signs 8 0x718387a5905275a1718392a195a887a5a94375a19081718321a0a28560524381)) = box17503_11_gram1033_run8 := by decide +kernel

private def box17503_11_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1033_run8.bind (run row17503Orientation.signs 8 0x718387a5905275a1718392a195a887a5))).map Grid.toRows)
private def box17503_11_gram1033_run16 : Option (Grid 11) := box17503_11_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1033_run16_eq : (box17503_11_gram1033_run8.bind (run row17503Orientation.signs 8 0x718387a5905275a1718392a195a887a5)) = box17503_11_gram1033_run16 := by decide +kernel

private theorem box17503_11_gram1033_run : box17503_11_gram1031_right.bind (run row17503Orientation.signs 24 0x718387a5905275a1718392a195a887a5a94375a19081718321a0a2856052438182a051a850a8a28584a1a381a08182a0) = box17503_11_gram1033_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x718387a5905275a1718392a195a887a5a94375a19081718321a0a2856052438182a051a850a8a28584a1a381a08182a0 box17503_11_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x718387a5905275a1718392a195a887a5a94375a19081718321a0a28560524381 box17503_11_gram1033_run8_eq (box17503_11_gram1033_run16_eq))

private def box17503_11_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1033_run16 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1033_left : Option (Grid 11) := box17503_11_gram1033_leftRows.map Grid.ofRows
private theorem box17503_11_gram1033_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1033_run16 0 0 1 10 (130756380179380) false = box17503_11_gram1033_left := by decide +kernel

private def box17503_11_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1033_run16 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1033_right : Option (Grid 11) := box17503_11_gram1033_rightRows.map Grid.ofRows
private theorem box17503_11_gram1033_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1033_run16 0 0 1 10 (130756380179380) true = box17503_11_gram1033_right := by decide +kernel

private def box17503_11_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1033_left.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a091806120321053a851a87296918487a3905297a175a184a192a1a381a08121a09180))).map Grid.toRows)
private def box17503_11_gram1034_run0 : Option (Grid 11) := box17503_11_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1034_run0_eq : (box17503_11_gram1033_left.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a091806120321053a851a87296918487a3905297a175a184a192a1a381a08121a09180)) = box17503_11_gram1034_run0 := by decide +kernel

private def box17503_11_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1034_run0.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a091806120321053a851a87296918487a39052))).map Grid.toRows)
private def box17503_11_gram1034_run8 : Option (Grid 11) := box17503_11_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1034_run8_eq : (box17503_11_gram1034_run0.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a091806120321053a851a87296918487a39052)) = box17503_11_gram1034_run8 := by decide +kernel

private def box17503_11_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1034_run8.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a09180))).map Grid.toRows)
private def box17503_11_gram1034_run16 : Option (Grid 11) := box17503_11_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1034_run16_eq : (box17503_11_gram1034_run8.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a09180)) = box17503_11_gram1034_run16 := by decide +kernel

private def box17503_11_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1034_run16.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183645365926372976297a154a192a1))).map Grid.toRows)
private def box17503_11_gram1034_run24 : Option (Grid 11) := box17503_11_gram1034_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1034_run24_eq : (box17503_11_gram1034_run16.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183645365926372976297a154a192a1)) = box17503_11_gram1034_run24 := by decide +kernel

private def box17503_11_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1034_run24.bind (run row17503Orientation.signs 6 0x21a7729692762176a2856194))).map Grid.toRows)
private def box17503_11_gram1034_run32 : Option (Grid 11) := box17503_11_gram1034_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1034_run32_eq : (box17503_11_gram1034_run24.bind (run row17503Orientation.signs 6 0x21a7729692762176a2856194)) = box17503_11_gram1034_run32 := by decide +kernel

private theorem box17503_11_gram1034_run : box17503_11_gram1033_left.bind (run row17503Orientation.signs 38 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a091806120321053a851a87296918487a3905297a175a184a192a1a381a08121a09180) = box17503_11_gram1034_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a091806120321053a851a87296918487a3905297a175a184a192a1a381a08121a09180 box17503_11_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a091806120321053a851a87296918487a39052 box17503_11_gram1034_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a09180 box17503_11_gram1034_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7729692762176a28561947183645365926372976297a154a192a1 box17503_11_gram1034_run24_eq (box17503_11_gram1034_run32_eq))))

def box17503_11_gram1034 : Tree 11 := .close 38 0x21a7729692762176a28561947183645365926372976297a154a192a14381a25172513251a94182a021a091806120321053a851a87296918487a3905297a175a184a192a1a381a08121a09180
private theorem box17503_11_gram1034_checked : box17503_11_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1033_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1034_run (by decide +kernel)

private def box17503_11_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1033_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a14381725151a891a4718387a184a1a381))).map Grid.toRows)
private def box17503_11_gram1035_run0 : Option (Grid 11) := box17503_11_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1035_run0_eq : (box17503_11_gram1033_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a94397a14381725151a891a4718387a184a1a381)) = box17503_11_gram1035_run0 := by decide +kernel

private def box17503_11_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1035_run0.bind (run row17503Orientation.signs 7 0x312032a921a993a89276a94397a1))).map Grid.toRows)
private def box17503_11_gram1035_run8 : Option (Grid 11) := box17503_11_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1035_run8_eq : (box17503_11_gram1035_run0.bind (run row17503Orientation.signs 7 0x312032a921a993a89276a94397a1)) = box17503_11_gram1035_run8 := by decide +kernel

private theorem box17503_11_gram1035_run : box17503_11_gram1033_right.bind (run row17503Orientation.signs 15 0x312032a921a993a89276a94397a14381725151a891a4718387a184a1a381) = box17503_11_gram1035_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a89276a94397a14381725151a891a4718387a184a1a381 box17503_11_gram1035_run0_eq (box17503_11_gram1035_run8_eq)

def box17503_11_gram1035 : Tree 11 := .close 15 0x312032a921a993a89276a94397a14381725151a891a4718387a184a1a381
private theorem box17503_11_gram1035_checked : box17503_11_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1033_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1035_run (by decide +kernel)

def box17503_11_gram1033 : Tree 11 := .split 24 0x718387a5905275a1718392a195a887a5a94375a19081718321a0a2856052438182a051a850a8a28584a1a381a08182a0 1 10 (130756380179380) box17503_11_gram1034 box17503_11_gram1035
private theorem box17503_11_gram1033_checked : box17503_11_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1031_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1033_run box17503_11_gram1033_left_eq box17503_11_gram1033_right_eq box17503_11_gram1034_checked box17503_11_gram1035_checked

def box17503_11_gram1031 : Tree 11 := .split 18 0xa25121a0a25121a0a081a041954354a14081a25153a851a887a184a1a381938143818031 8 10 (-105803749436503) box17503_11_gram1032 box17503_11_gram1033
private theorem box17503_11_gram1031_checked : box17503_11_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1030_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1031_run box17503_11_gram1031_left_eq box17503_11_gram1031_right_eq box17503_11_gram1032_checked box17503_11_gram1033_checked

private def box17503_11_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1030_right.bind (run row17503Orientation.signs 8 0x619475a1403164a95198954354a193814381a94153a891a851a8718387a184a1a38184318031))).map Grid.toRows)
private def box17503_11_gram1036_run0 : Option (Grid 11) := box17503_11_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1036_run0_eq : (box17503_11_gram1030_right.bind (run row17503Orientation.signs 8 0x619475a1403164a95198954354a193814381a94153a891a851a8718387a184a1a38184318031)) = box17503_11_gram1036_run0 := by decide +kernel

private def box17503_11_gram1036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1036_run0.bind (run row17503Orientation.signs 8 0x619475a1403164a95198954354a193814381a94153a8))).map Grid.toRows)
private def box17503_11_gram1036_run8 : Option (Grid 11) := box17503_11_gram1036_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1036_run8_eq : (box17503_11_gram1036_run0.bind (run row17503Orientation.signs 8 0x619475a1403164a95198954354a193814381a94153a8)) = box17503_11_gram1036_run8 := by decide +kernel

private def box17503_11_gram1036_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1036_run8.bind (run row17503Orientation.signs 3 0x619475a14031))).map Grid.toRows)
private def box17503_11_gram1036_run16 : Option (Grid 11) := box17503_11_gram1036_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1036_run16_eq : (box17503_11_gram1036_run8.bind (run row17503Orientation.signs 3 0x619475a14031)) = box17503_11_gram1036_run16 := by decide +kernel

private theorem box17503_11_gram1036_run : box17503_11_gram1030_right.bind (run row17503Orientation.signs 19 0x619475a1403164a95198954354a193814381a94153a891a851a8718387a184a1a38184318031) = box17503_11_gram1036_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x619475a1403164a95198954354a193814381a94153a891a851a8718387a184a1a38184318031 box17503_11_gram1036_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x619475a1403164a95198954354a193814381a94153a8 box17503_11_gram1036_run8_eq (box17503_11_gram1036_run16_eq))

private def box17503_11_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1036_run16 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram1036_left : Option (Grid 11) := box17503_11_gram1036_leftRows.map Grid.ofRows
private theorem box17503_11_gram1036_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1036_run16 0 0 8 10 (-105803749436503) false = box17503_11_gram1036_left := by decide +kernel

private def box17503_11_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1036_run16 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram1036_right : Option (Grid 11) := box17503_11_gram1036_rightRows.map Grid.ofRows
private theorem box17503_11_gram1036_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1036_run16 0 0 8 10 (-105803749436503) true = box17503_11_gram1036_right := by decide +kernel

private def box17503_11_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1036_left.bind (run row17503Orientation.signs 8 0x8640863086106310619460526571403164806120619460526571435164806194605275a186716571503153a891a861a851a8718387a184a1a381))).map Grid.toRows)
private def box17503_11_gram1037_run0 : Option (Grid 11) := box17503_11_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1037_run0_eq : (box17503_11_gram1036_left.bind (run row17503Orientation.signs 8 0x8640863086106310619460526571403164806120619460526571435164806194605275a186716571503153a891a861a851a8718387a184a1a381)) = box17503_11_gram1037_run0 := by decide +kernel

private def box17503_11_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1037_run0.bind (run row17503Orientation.signs 8 0x8640863086106310619460526571403164806120619460526571435164806194605275a1867165715031))).map Grid.toRows)
private def box17503_11_gram1037_run8 : Option (Grid 11) := box17503_11_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1037_run8_eq : (box17503_11_gram1037_run0.bind (run row17503Orientation.signs 8 0x8640863086106310619460526571403164806120619460526571435164806194605275a1867165715031)) = box17503_11_gram1037_run8 := by decide +kernel

private def box17503_11_gram1037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1037_run8.bind (run row17503Orientation.signs 8 0x8640863086106310619460526571403164806120619460526571))).map Grid.toRows)
private def box17503_11_gram1037_run16 : Option (Grid 11) := box17503_11_gram1037_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1037_run16_eq : (box17503_11_gram1037_run8.bind (run row17503Orientation.signs 8 0x8640863086106310619460526571403164806120619460526571)) = box17503_11_gram1037_run16 := by decide +kernel

private def box17503_11_gram1037_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1037_run16.bind (run row17503Orientation.signs 5 0x86408630861063106194))).map Grid.toRows)
private def box17503_11_gram1037_run24 : Option (Grid 11) := box17503_11_gram1037_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1037_run24_eq : (box17503_11_gram1037_run16.bind (run row17503Orientation.signs 5 0x86408630861063106194)) = box17503_11_gram1037_run24 := by decide +kernel

private theorem box17503_11_gram1037_run : box17503_11_gram1036_left.bind (run row17503Orientation.signs 29 0x8640863086106310619460526571403164806120619460526571435164806194605275a186716571503153a891a861a851a8718387a184a1a381) = box17503_11_gram1037_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8640863086106310619460526571403164806120619460526571435164806194605275a186716571503153a891a861a851a8718387a184a1a381 box17503_11_gram1037_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8640863086106310619460526571403164806120619460526571435164806194605275a1867165715031 box17503_11_gram1037_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8640863086106310619460526571403164806120619460526571 box17503_11_gram1037_run16_eq (box17503_11_gram1037_run24_eq)))

def box17503_11_gram1037 : Tree 11 := .close 29 0x8640863086106310619460526571403164806120619460526571435164806194605275a186716571503153a891a861a851a8718387a184a1a381
private theorem box17503_11_gram1037_checked : box17503_11_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1036_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1037_run (by decide +kernel)

private def box17503_11_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1036_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_11_gram1038_run0 : Option (Grid 11) := box17503_11_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1038_run0_eq : (box17503_11_gram1036_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_11_gram1038_run0 := by decide +kernel

private theorem box17503_11_gram1038_run : box17503_11_gram1036_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_11_gram1038_run0 :=
  box17503_11_gram1038_run0_eq

private def box17503_11_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1038_run0 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1038_left : Option (Grid 11) := box17503_11_gram1038_leftRows.map Grid.ofRows
private theorem box17503_11_gram1038_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1038_run0 0 0 1 10 (130756380179380) false = box17503_11_gram1038_left := by decide +kernel

private def box17503_11_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1038_run0 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1038_right : Option (Grid 11) := box17503_11_gram1038_rightRows.map Grid.ofRows
private theorem box17503_11_gram1038_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1038_run0 0 0 1 10 (130756380179380) true = box17503_11_gram1038_right := by decide +kernel

private def box17503_11_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1038_left.bind (run row17503Orientation.signs 8 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1a08186716571a251a0315031215095a853a861a851a8504375a154a1a381a941))).map Grid.toRows)
private def box17503_11_gram1039_run0 : Option (Grid 11) := box17503_11_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1039_run0_eq : (box17503_11_gram1038_left.bind (run row17503Orientation.signs 8 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1a08186716571a251a0315031215095a853a861a851a8504375a154a1a381a941)) = box17503_11_gram1039_run0 := by decide +kernel

private def box17503_11_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1039_run0.bind (run row17503Orientation.signs 8 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1a08186716571a251a0315031215095a8))).map Grid.toRows)
private def box17503_11_gram1039_run8 : Option (Grid 11) := box17503_11_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1039_run8_eq : (box17503_11_gram1039_run0.bind (run row17503Orientation.signs 8 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1a08186716571a251a0315031215095a8)) = box17503_11_gram1039_run8 := by decide +kernel

private def box17503_11_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1039_run8.bind (run row17503Orientation.signs 8 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1))).map Grid.toRows)
private def box17503_11_gram1039_run16 : Option (Grid 11) := box17503_11_gram1039_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1039_run16_eq : (box17503_11_gram1039_run8.bind (run row17503Orientation.signs 8 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1)) = box17503_11_gram1039_run16 := by decide +kernel

private def box17503_11_gram1039_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1039_run16.bind (run row17503Orientation.signs 8 0x3210217661947183615265717251325164802130))).map Grid.toRows)
private def box17503_11_gram1039_run24 : Option (Grid 11) := box17503_11_gram1039_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1039_run24_eq : (box17503_11_gram1039_run16.bind (run row17503Orientation.signs 8 0x3210217661947183615265717251325164802130)) = box17503_11_gram1039_run24 := by decide +kernel

private def box17503_11_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1039_run24.bind (run row17503Orientation.signs 2 0x32102176))).map Grid.toRows)
private def box17503_11_gram1039_run32 : Option (Grid 11) := box17503_11_gram1039_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1039_run32_eq : (box17503_11_gram1039_run24.bind (run row17503Orientation.signs 2 0x32102176)) = box17503_11_gram1039_run32 := by decide +kernel

private theorem box17503_11_gram1039_run : box17503_11_gram1038_left.bind (run row17503Orientation.signs 34 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1a08186716571a251a0315031215095a853a861a851a8504375a154a1a381a941) = box17503_11_gram1039_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1a08186716571a251a0315031215095a853a861a851a8504375a154a1a381a941 box17503_11_gram1039_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1a08186716571a251a0315031215095a8 box17503_11_gram1039_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1 box17503_11_gram1039_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x3210217661947183615265717251325164802130 box17503_11_gram1039_run24_eq (box17503_11_gram1039_run32_eq))))

def box17503_11_gram1039 : Tree 11 := .close 34 0x3210217661947183615265717251325164802130321032a887a58295605275a192a140a1a08186716571a251a0315031215095a853a861a851a8504375a154a1a381a941
private theorem box17503_11_gram1039_checked : box17503_11_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1038_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1039_run (by decide +kernel)

private def box17503_11_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1038_right.bind (run row17503Orientation.signs 8 0x217661946152657172516480213032103295605275a192a193816571a2515031215095a853a891a861a851a850a8519886a791a47183504387a184a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1040_run0 : Option (Grid 11) := box17503_11_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1040_run0_eq : (box17503_11_gram1038_right.bind (run row17503Orientation.signs 8 0x217661946152657172516480213032103295605275a192a193816571a2515031215095a853a891a861a851a850a8519886a791a47183504387a184a1a381a081a941)) = box17503_11_gram1040_run0 := by decide +kernel

private def box17503_11_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1040_run0.bind (run row17503Orientation.signs 8 0x217661946152657172516480213032103295605275a192a193816571a2515031215095a853a891a861a851a850a8519886a7))).map Grid.toRows)
private def box17503_11_gram1040_run8 : Option (Grid 11) := box17503_11_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1040_run8_eq : (box17503_11_gram1040_run0.bind (run row17503Orientation.signs 8 0x217661946152657172516480213032103295605275a192a193816571a2515031215095a853a891a861a851a850a8519886a7)) = box17503_11_gram1040_run8 := by decide +kernel

private def box17503_11_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1040_run8.bind (run row17503Orientation.signs 8 0x217661946152657172516480213032103295605275a192a193816571a25150312150))).map Grid.toRows)
private def box17503_11_gram1040_run16 : Option (Grid 11) := box17503_11_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1040_run16_eq : (box17503_11_gram1040_run8.bind (run row17503Orientation.signs 8 0x217661946152657172516480213032103295605275a192a193816571a25150312150)) = box17503_11_gram1040_run16 := by decide +kernel

private def box17503_11_gram1040_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1040_run16.bind (run row17503Orientation.signs 8 0x217661946152657172516480213032103295))).map Grid.toRows)
private def box17503_11_gram1040_run24 : Option (Grid 11) := box17503_11_gram1040_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1040_run24_eq : (box17503_11_gram1040_run16.bind (run row17503Orientation.signs 8 0x217661946152657172516480213032103295)) = box17503_11_gram1040_run24 := by decide +kernel

private def box17503_11_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1040_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_11_gram1040_run32 : Option (Grid 11) := box17503_11_gram1040_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1040_run32_eq : (box17503_11_gram1040_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_11_gram1040_run32 := by decide +kernel

private theorem box17503_11_gram1040_run : box17503_11_gram1038_right.bind (run row17503Orientation.signs 33 0x217661946152657172516480213032103295605275a192a193816571a2515031215095a853a891a861a851a850a8519886a791a47183504387a184a1a381a081a941) = box17503_11_gram1040_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x217661946152657172516480213032103295605275a192a193816571a2515031215095a853a891a861a851a850a8519886a791a47183504387a184a1a381a081a941 box17503_11_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x217661946152657172516480213032103295605275a192a193816571a2515031215095a853a891a861a851a850a8519886a7 box17503_11_gram1040_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x217661946152657172516480213032103295605275a192a193816571a25150312150 box17503_11_gram1040_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x217661946152657172516480213032103295 box17503_11_gram1040_run24_eq (box17503_11_gram1040_run32_eq))))

def box17503_11_gram1040 : Tree 11 := .close 33 0x217661946152657172516480213032103295605275a192a193816571a2515031215095a853a891a861a851a850a8519886a791a47183504387a184a1a381a081a941
private theorem box17503_11_gram1040_checked : box17503_11_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1038_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1040_run (by decide +kernel)

def box17503_11_gram1038 : Tree 11 := .split 1 0x53a8 1 10 (130756380179380) box17503_11_gram1039 box17503_11_gram1040
private theorem box17503_11_gram1038_checked : box17503_11_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1036_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1038_run box17503_11_gram1038_left_eq box17503_11_gram1038_right_eq box17503_11_gram1039_checked box17503_11_gram1040_checked

def box17503_11_gram1036 : Tree 11 := .split 19 0x619475a1403164a95198954354a193814381a94153a891a851a8718387a184a1a38184318031 8 10 (-105803749436503) box17503_11_gram1037 box17503_11_gram1038
private theorem box17503_11_gram1036_checked : box17503_11_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1030_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1036_run box17503_11_gram1036_left_eq box17503_11_gram1036_right_eq box17503_11_gram1037_checked box17503_11_gram1038_checked

def box17503_11_gram1030 : Tree 11 := .split 1 0xa941 1 8 (163049309957412) box17503_11_gram1031 box17503_11_gram1036
private theorem box17503_11_gram1030_checked : box17503_11_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1029_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1030_run box17503_11_gram1030_left_eq box17503_11_gram1030_right_eq box17503_11_gram1031_checked box17503_11_gram1036_checked

private def box17503_11_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1029_right.bind (run row17503Orientation.signs 8 0x619464a995a895a1a941503153a891a851a891a451a4718387a140a1a381a081a031))).map Grid.toRows)
private def box17503_11_gram1041_run0 : Option (Grid 11) := box17503_11_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1041_run0_eq : (box17503_11_gram1029_right.bind (run row17503Orientation.signs 8 0x619464a995a895a1a941503153a891a851a891a451a4718387a140a1a381a081a031)) = box17503_11_gram1041_run0 := by decide +kernel

private def box17503_11_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1041_run0.bind (run row17503Orientation.signs 8 0x619464a995a895a1a941503153a891a851a8))).map Grid.toRows)
private def box17503_11_gram1041_run8 : Option (Grid 11) := box17503_11_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1041_run8_eq : (box17503_11_gram1041_run0.bind (run row17503Orientation.signs 8 0x619464a995a895a1a941503153a891a851a8)) = box17503_11_gram1041_run8 := by decide +kernel

private def box17503_11_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1041_run8.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_11_gram1041_run16 : Option (Grid 11) := box17503_11_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1041_run16_eq : (box17503_11_gram1041_run8.bind (run row17503Orientation.signs 1 0x6194)) = box17503_11_gram1041_run16 := by decide +kernel

private theorem box17503_11_gram1041_run : box17503_11_gram1029_right.bind (run row17503Orientation.signs 17 0x619464a995a895a1a941503153a891a851a891a451a4718387a140a1a381a081a031) = box17503_11_gram1041_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x619464a995a895a1a941503153a891a851a891a451a4718387a140a1a381a081a031 box17503_11_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x619464a995a895a1a941503153a891a851a8 box17503_11_gram1041_run8_eq (box17503_11_gram1041_run16_eq))

private def box17503_11_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1041_run16 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1041_left : Option (Grid 11) := box17503_11_gram1041_leftRows.map Grid.ofRows
private theorem box17503_11_gram1041_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1041_run16 0 0 1 8 (163049309957412) false = box17503_11_gram1041_left := by decide +kernel

private def box17503_11_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1041_run16 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1041_right : Option (Grid 11) := box17503_11_gram1041_rightRows.map Grid.ofRows
private theorem box17503_11_gram1041_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1041_run16 0 0 1 8 (163049309957412) true = box17503_11_gram1041_right := by decide +kernel

private def box17503_11_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1041_left.bind (run row17503Orientation.signs 6 0x75a15198718384a1a0818031))).map Grid.toRows)
private def box17503_11_gram1042_run0 : Option (Grid 11) := box17503_11_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1042_run0_eq : (box17503_11_gram1041_left.bind (run row17503Orientation.signs 6 0x75a15198718384a1a0818031)) = box17503_11_gram1042_run0 := by decide +kernel

private theorem box17503_11_gram1042_run : box17503_11_gram1041_left.bind (run row17503Orientation.signs 6 0x75a15198718384a1a0818031) = box17503_11_gram1042_run0 :=
  box17503_11_gram1042_run0_eq

private def box17503_11_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1042_run0 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram1042_left : Option (Grid 11) := box17503_11_gram1042_leftRows.map Grid.ofRows
private theorem box17503_11_gram1042_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1042_run0 0 0 8 10 (-105803749436503) false = box17503_11_gram1042_left := by decide +kernel

private def box17503_11_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1042_run0 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram1042_right : Option (Grid 11) := box17503_11_gram1042_rightRows.map Grid.ofRows
private theorem box17503_11_gram1042_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1042_run0 0 0 8 10 (-105803749436503) true = box17503_11_gram1042_right := by decide +kernel

private def box17503_11_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1042_left.bind (run row17503Orientation.signs 8 0x21766194615272516480213032106052657132515031215053a891a861a851a850a8a381a081))).map Grid.toRows)
private def box17503_11_gram1043_run0 : Option (Grid 11) := box17503_11_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1043_run0_eq : (box17503_11_gram1042_left.bind (run row17503Orientation.signs 8 0x21766194615272516480213032106052657132515031215053a891a861a851a850a8a381a081)) = box17503_11_gram1043_run0 := by decide +kernel

private def box17503_11_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1043_run0.bind (run row17503Orientation.signs 8 0x21766194615272516480213032106052657132515031))).map Grid.toRows)
private def box17503_11_gram1043_run8 : Option (Grid 11) := box17503_11_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1043_run8_eq : (box17503_11_gram1043_run0.bind (run row17503Orientation.signs 8 0x21766194615272516480213032106052657132515031)) = box17503_11_gram1043_run8 := by decide +kernel

private def box17503_11_gram1043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1043_run8.bind (run row17503Orientation.signs 3 0x217661946152))).map Grid.toRows)
private def box17503_11_gram1043_run16 : Option (Grid 11) := box17503_11_gram1043_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1043_run16_eq : (box17503_11_gram1043_run8.bind (run row17503Orientation.signs 3 0x217661946152)) = box17503_11_gram1043_run16 := by decide +kernel

private theorem box17503_11_gram1043_run : box17503_11_gram1042_left.bind (run row17503Orientation.signs 19 0x21766194615272516480213032106052657132515031215053a891a861a851a850a8a381a081) = box17503_11_gram1043_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21766194615272516480213032106052657132515031215053a891a861a851a850a8a381a081 box17503_11_gram1043_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194615272516480213032106052657132515031 box17503_11_gram1043_run8_eq (box17503_11_gram1043_run16_eq))

def box17503_11_gram1043 : Tree 11 := .close 19 0x21766194615272516480213032106052657132515031215053a891a861a851a850a8a381a081
private theorem box17503_11_gram1043_checked : box17503_11_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1042_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1043_run (by decide +kernel)

private def box17503_11_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1042_right.bind (run row17503Orientation.signs 8 0xa2102176619461526571a251725164802130612032103295605292a1938186716571a251215095a853a891a861a851a850a8a381))).map Grid.toRows)
private def box17503_11_gram1044_run0 : Option (Grid 11) := box17503_11_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1044_run0_eq : (box17503_11_gram1042_right.bind (run row17503Orientation.signs 8 0xa2102176619461526571a251725164802130612032103295605292a1938186716571a251215095a853a891a861a851a850a8a381)) = box17503_11_gram1044_run0 := by decide +kernel

private def box17503_11_gram1044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1044_run0.bind (run row17503Orientation.signs 8 0xa2102176619461526571a251725164802130612032103295605292a1938186716571a251))).map Grid.toRows)
private def box17503_11_gram1044_run8 : Option (Grid 11) := box17503_11_gram1044_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1044_run8_eq : (box17503_11_gram1044_run0.bind (run row17503Orientation.signs 8 0xa2102176619461526571a251725164802130612032103295605292a1938186716571a251)) = box17503_11_gram1044_run8 := by decide +kernel

private def box17503_11_gram1044_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1044_run8.bind (run row17503Orientation.signs 8 0xa2102176619461526571a2517251648021306120))).map Grid.toRows)
private def box17503_11_gram1044_run16 : Option (Grid 11) := box17503_11_gram1044_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1044_run16_eq : (box17503_11_gram1044_run8.bind (run row17503Orientation.signs 8 0xa2102176619461526571a2517251648021306120)) = box17503_11_gram1044_run16 := by decide +kernel

private def box17503_11_gram1044_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1044_run16.bind (run row17503Orientation.signs 2 0xa2102176))).map Grid.toRows)
private def box17503_11_gram1044_run24 : Option (Grid 11) := box17503_11_gram1044_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1044_run24_eq : (box17503_11_gram1044_run16.bind (run row17503Orientation.signs 2 0xa2102176)) = box17503_11_gram1044_run24 := by decide +kernel

private theorem box17503_11_gram1044_run : box17503_11_gram1042_right.bind (run row17503Orientation.signs 26 0xa2102176619461526571a251725164802130612032103295605292a1938186716571a251215095a853a891a861a851a850a8a381) = box17503_11_gram1044_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa2102176619461526571a251725164802130612032103295605292a1938186716571a251215095a853a891a861a851a850a8a381 box17503_11_gram1044_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa2102176619461526571a251725164802130612032103295605292a1938186716571a251 box17503_11_gram1044_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa2102176619461526571a2517251648021306120 box17503_11_gram1044_run16_eq (box17503_11_gram1044_run24_eq)))

def box17503_11_gram1044 : Tree 11 := .close 26 0xa2102176619461526571a251725164802130612032103295605292a1938186716571a251215095a853a891a861a851a850a8a381
private theorem box17503_11_gram1044_checked : box17503_11_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1042_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1044_run (by decide +kernel)

def box17503_11_gram1042 : Tree 11 := .split 6 0x75a15198718384a1a0818031 8 10 (-105803749436503) box17503_11_gram1043 box17503_11_gram1044
private theorem box17503_11_gram1042_checked : box17503_11_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1041_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1042_run box17503_11_gram1042_left_eq box17503_11_gram1042_right_eq box17503_11_gram1043_checked box17503_11_gram1044_checked

private def box17503_11_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1041_right.bind (run row17503Orientation.signs 8 0x7261725121306120321032a9619460526571a2515031213064a951983295619492a375a19381a251a94164a995a853a891a861a851a85198a981a381))).map Grid.toRows)
private def box17503_11_gram1045_run0 : Option (Grid 11) := box17503_11_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1045_run0_eq : (box17503_11_gram1041_right.bind (run row17503Orientation.signs 8 0x7261725121306120321032a9619460526571a2515031213064a951983295619492a375a19381a251a94164a995a853a891a861a851a85198a981a381)) = box17503_11_gram1045_run0 := by decide +kernel

private def box17503_11_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1045_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a9619460526571a2515031213064a951983295619492a375a19381a251a94164a9))).map Grid.toRows)
private def box17503_11_gram1045_run8 : Option (Grid 11) := box17503_11_gram1045_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1045_run8_eq : (box17503_11_gram1045_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a9619460526571a2515031213064a951983295619492a375a19381a251a94164a9)) = box17503_11_gram1045_run8 := by decide +kernel

private def box17503_11_gram1045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1045_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a9619460526571a2515031213064a95198))).map Grid.toRows)
private def box17503_11_gram1045_run16 : Option (Grid 11) := box17503_11_gram1045_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1045_run16_eq : (box17503_11_gram1045_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a9619460526571a2515031213064a95198)) = box17503_11_gram1045_run16 := by decide +kernel

private def box17503_11_gram1045_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1045_run16.bind (run row17503Orientation.signs 6 0x7261725121306120321032a9))).map Grid.toRows)
private def box17503_11_gram1045_run24 : Option (Grid 11) := box17503_11_gram1045_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1045_run24_eq : (box17503_11_gram1045_run16.bind (run row17503Orientation.signs 6 0x7261725121306120321032a9)) = box17503_11_gram1045_run24 := by decide +kernel

private theorem box17503_11_gram1045_run : box17503_11_gram1041_right.bind (run row17503Orientation.signs 30 0x7261725121306120321032a9619460526571a2515031213064a951983295619492a375a19381a251a94164a995a853a891a861a851a85198a981a381) = box17503_11_gram1045_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x7261725121306120321032a9619460526571a2515031213064a951983295619492a375a19381a251a94164a995a853a891a861a851a85198a981a381 box17503_11_gram1045_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x7261725121306120321032a9619460526571a2515031213064a951983295619492a375a19381a251a94164a9 box17503_11_gram1045_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x7261725121306120321032a9619460526571a2515031213064a95198 box17503_11_gram1045_run16_eq (box17503_11_gram1045_run24_eq)))

def box17503_11_gram1045 : Tree 11 := .close 30 0x7261725121306120321032a9619460526571a2515031213064a951983295619492a375a19381a251a94164a995a853a891a861a851a85198a981a381
private theorem box17503_11_gram1045_checked : box17503_11_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1041_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1045_run (by decide +kernel)

def box17503_11_gram1041 : Tree 11 := .split 17 0x619464a995a895a1a941503153a891a851a891a451a4718387a140a1a381a081a031 1 8 (163049309957412) box17503_11_gram1042 box17503_11_gram1045
private theorem box17503_11_gram1041_checked : box17503_11_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1029_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1041_run box17503_11_gram1041_left_eq box17503_11_gram1041_right_eq box17503_11_gram1042_checked box17503_11_gram1045_checked

def box17503_11_gram1029 : Tree 11 := .split 2 0x903191a8 1 10 (136994537865100) box17503_11_gram1030 box17503_11_gram1041
private theorem box17503_11_gram1029_checked : box17503_11_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1023_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1029_run box17503_11_gram1029_left_eq box17503_11_gram1029_right_eq box17503_11_gram1030_checked box17503_11_gram1041_checked

def box17503_11_gram1023 : Tree 11 := .split 2 0x93818031 8 10 (-112041907122223) box17503_11_gram1024 box17503_11_gram1029
private theorem box17503_11_gram1023_checked : box17503_11_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1022_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1023_run box17503_11_gram1023_left_eq box17503_11_gram1023_right_eq box17503_11_gram1024_checked box17503_11_gram1029_checked

private def box17503_11_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1022_right.bind (run row17503Orientation.signs 8 0x954354a193814381a31053a891a8519884a1a381a08184318031))).map Grid.toRows)
private def box17503_11_gram1046_run0 : Option (Grid 11) := box17503_11_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1046_run0_eq : (box17503_11_gram1022_right.bind (run row17503Orientation.signs 8 0x954354a193814381a31053a891a8519884a1a381a08184318031)) = box17503_11_gram1046_run0 := by decide +kernel

private def box17503_11_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1046_run0.bind (run row17503Orientation.signs 5 0x954354a193814381a310))).map Grid.toRows)
private def box17503_11_gram1046_run8 : Option (Grid 11) := box17503_11_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1046_run8_eq : (box17503_11_gram1046_run0.bind (run row17503Orientation.signs 5 0x954354a193814381a310)) = box17503_11_gram1046_run8 := by decide +kernel

private theorem box17503_11_gram1046_run : box17503_11_gram1022_right.bind (run row17503Orientation.signs 13 0x954354a193814381a31053a891a8519884a1a381a08184318031) = box17503_11_gram1046_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x954354a193814381a31053a891a8519884a1a381a08184318031 box17503_11_gram1046_run0_eq (box17503_11_gram1046_run8_eq)

private def box17503_11_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1046_run8 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram1046_left : Option (Grid 11) := box17503_11_gram1046_leftRows.map Grid.ofRows
private theorem box17503_11_gram1046_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1046_run8 0 0 8 10 (-112041907122223) false = box17503_11_gram1046_left := by decide +kernel

private def box17503_11_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1046_run8 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram1046_right : Option (Grid 11) := box17503_11_gram1046_rightRows.map Grid.ofRows
private theorem box17503_11_gram1046_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1046_run8 0 0 8 10 (-112041907122223) true = box17503_11_gram1046_right := by decide +kernel

private def box17503_11_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1046_left.bind (run row17503Orientation.signs 8 0x86212130321086a981a961a932a886a7a69782a5619497a187a1a251a94121a0a310a21064a991a851a8a198a981a081))).map Grid.toRows)
private def box17503_11_gram1047_run0 : Option (Grid 11) := box17503_11_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1047_run0_eq : (box17503_11_gram1046_left.bind (run row17503Orientation.signs 8 0x86212130321086a981a961a932a886a7a69782a5619497a187a1a251a94121a0a310a21064a991a851a8a198a981a081)) = box17503_11_gram1047_run0 := by decide +kernel

private def box17503_11_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1047_run0.bind (run row17503Orientation.signs 8 0x86212130321086a981a961a932a886a7a69782a5619497a187a1a251a94121a0))).map Grid.toRows)
private def box17503_11_gram1047_run8 : Option (Grid 11) := box17503_11_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1047_run8_eq : (box17503_11_gram1047_run0.bind (run row17503Orientation.signs 8 0x86212130321086a981a961a932a886a7a69782a5619497a187a1a251a94121a0)) = box17503_11_gram1047_run8 := by decide +kernel

private def box17503_11_gram1047_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1047_run8.bind (run row17503Orientation.signs 8 0x86212130321086a981a961a932a886a7))).map Grid.toRows)
private def box17503_11_gram1047_run16 : Option (Grid 11) := box17503_11_gram1047_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1047_run16_eq : (box17503_11_gram1047_run8.bind (run row17503Orientation.signs 8 0x86212130321086a981a961a932a886a7)) = box17503_11_gram1047_run16 := by decide +kernel

private theorem box17503_11_gram1047_run : box17503_11_gram1046_left.bind (run row17503Orientation.signs 24 0x86212130321086a981a961a932a886a7a69782a5619497a187a1a251a94121a0a310a21064a991a851a8a198a981a081) = box17503_11_gram1047_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x86212130321086a981a961a932a886a7a69782a5619497a187a1a251a94121a0a310a21064a991a851a8a198a981a081 box17503_11_gram1047_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x86212130321086a981a961a932a886a7a69782a5619497a187a1a251a94121a0 box17503_11_gram1047_run8_eq (box17503_11_gram1047_run16_eq))

def box17503_11_gram1047 : Tree 11 := .close 24 0x86212130321086a981a961a932a886a7a69782a5619497a187a1a251a94121a0a310a21064a991a851a8a198a981a081
private theorem box17503_11_gram1047_checked : box17503_11_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1046_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1047_run (by decide +kernel)

private def box17503_11_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1046_right.bind (run row17503Orientation.signs 8 0x40316052435154a15031659851986194903164a995a8a94153a891a8))).map Grid.toRows)
private def box17503_11_gram1048_run0 : Option (Grid 11) := box17503_11_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1048_run0_eq : (box17503_11_gram1046_right.bind (run row17503Orientation.signs 8 0x40316052435154a15031659851986194903164a995a8a94153a891a8)) = box17503_11_gram1048_run0 := by decide +kernel

private def box17503_11_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1048_run0.bind (run row17503Orientation.signs 6 0x40316052435154a150316598))).map Grid.toRows)
private def box17503_11_gram1048_run8 : Option (Grid 11) := box17503_11_gram1048_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1048_run8_eq : (box17503_11_gram1048_run0.bind (run row17503Orientation.signs 6 0x40316052435154a150316598)) = box17503_11_gram1048_run8 := by decide +kernel

private theorem box17503_11_gram1048_run : box17503_11_gram1046_right.bind (run row17503Orientation.signs 14 0x40316052435154a15031659851986194903164a995a8a94153a891a8) = box17503_11_gram1048_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x40316052435154a15031659851986194903164a995a8a94153a891a8 box17503_11_gram1048_run0_eq (box17503_11_gram1048_run8_eq)

private def box17503_11_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1048_run8 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1048_left : Option (Grid 11) := box17503_11_gram1048_leftRows.map Grid.ofRows
private theorem box17503_11_gram1048_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1048_run8 0 0 1 10 (136994537865100) false = box17503_11_gram1048_left := by decide +kernel

private def box17503_11_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1048_run8 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1048_right : Option (Grid 11) := box17503_11_gram1048_rightRows.map Grid.ofRows
private theorem box17503_11_gram1048_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1048_run8 0 0 1 10 (136994537865100) true = box17503_11_gram1048_right := by decide +kernel

private def box17503_11_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1048_left.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a1867143514031659851989285619450438671435164a961a995a887a184a154a140a1a941))).map Grid.toRows)
private def box17503_11_gram1049_run0 : Option (Grid 11) := box17503_11_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run0_eq : (box17503_11_gram1048_left.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a1867143514031659851989285619450438671435164a961a995a887a184a154a140a1a941)) = box17503_11_gram1049_run0 := by decide +kernel

private def box17503_11_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run0.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a18671435140316598519892856194504386714351))).map Grid.toRows)
private def box17503_11_gram1049_run8 : Option (Grid 11) := box17503_11_gram1049_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run8_eq : (box17503_11_gram1049_run0.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a18671435140316598519892856194504386714351)) = box17503_11_gram1049_run8 := by decide +kernel

private def box17503_11_gram1049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run8.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a186714351))).map Grid.toRows)
private def box17503_11_gram1049_run16 : Option (Grid 11) := box17503_11_gram1049_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run16_eq : (box17503_11_gram1049_run8.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a186714351)) = box17503_11_gram1049_run16 := by decide +kernel

private def box17503_11_gram1049_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run16.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a25165216480613021306084325460528690648065984296639461946084924390626052867142516480215065984296619460849243504360528671425140316480215061203210429661946084504360524351))).map Grid.toRows)
private def box17503_11_gram1049_run24 : Option (Grid 11) := box17503_11_gram1049_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run24_eq : (box17503_11_gram1049_run16.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a25165216480613021306084325460528690648065984296639461946084924390626052867142516480215065984296619460849243504360528671425140316480215061203210429661946084504360524351)) = box17503_11_gram1049_run24 := by decide +kernel

private def box17503_11_gram1049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run24.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150))).map Grid.toRows)
private def box17503_11_gram1049_run32 : Option (Grid 11) := box17503_11_gram1049_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run32_eq : (box17503_11_gram1049_run24.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150)) = box17503_11_gram1049_run32 := by decide +kernel

private def box17503_11_gram1049_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run32.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a2516521648061302130608432546052869064806598429663946194608492439062605286714251648021506598429661946084))).map Grid.toRows)
private def box17503_11_gram1049_run40 : Option (Grid 11) := box17503_11_gram1049_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run40_eq : (box17503_11_gram1049_run32.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a2516521648061302130608432546052869064806598429663946194608492439062605286714251648021506598429661946084)) = box17503_11_gram1049_run40 := by decide +kernel

private def box17503_11_gram1049_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run40.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a25165216480613021306084325460528690648065984296639461946084924390626052))).map Grid.toRows)
private def box17503_11_gram1049_run48 : Option (Grid 11) := box17503_11_gram1049_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run48_eq : (box17503_11_gram1049_run40.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a25165216480613021306084325460528690648065984296639461946084924390626052)) = box17503_11_gram1049_run48 := by decide +kernel

private def box17503_11_gram1049_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run48.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480))).map Grid.toRows)
private def box17503_11_gram1049_run56 : Option (Grid 11) := box17503_11_gram1049_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run56_eq : (box17503_11_gram1049_run48.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480)) = box17503_11_gram1049_run56 := by decide +kernel

private def box17503_11_gram1049_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run56.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a2516521))).map Grid.toRows)
private def box17503_11_gram1049_run64 : Option (Grid 11) := box17503_11_gram1049_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run64_eq : (box17503_11_gram1049_run56.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a2516521)) = box17503_11_gram1049_run64 := by decide +kernel

private def box17503_11_gram1049_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run64.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a5))).map Grid.toRows)
private def box17503_11_gram1049_run72 : Option (Grid 11) := box17503_11_gram1049_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run72_eq : (box17503_11_gram1049_run64.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a85098a387429687a5)) = box17503_11_gram1049_run72 := by decide +kernel

private def box17503_11_gram1049_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1049_run72.bind (run row17503Orientation.signs 2 0xa251a241))).map Grid.toRows)
private def box17503_11_gram1049_run80 : Option (Grid 11) := box17503_11_gram1049_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1049_run80_eq : (box17503_11_gram1049_run72.bind (run row17503Orientation.signs 2 0xa251a241)) = box17503_11_gram1049_run80 := by decide +kernel

private theorem box17503_11_gram1049_run : box17503_11_gram1048_left.bind (run row17503Orientation.signs 82 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a1867143514031659851989285619450438671435164a961a995a887a184a154a140a1a941) = box17503_11_gram1049_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a1867143514031659851989285619450438671435164a961a995a887a184a154a140a1a941 box17503_11_gram1049_run0_eq (run_from_eq row17503Orientation.signs 8 66 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a18671435140316598519892856194504386714351 box17503_11_gram1049_run8_eq (run_from_eq row17503Orientation.signs 8 58 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a186714351 box17503_11_gram1049_run16_eq (run_from_eq row17503Orientation.signs 8 50 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a25165216480613021306084325460528690648065984296639461946084924390626052867142516480215065984296619460849243504360528671425140316480215061203210429661946084504360524351 box17503_11_gram1049_run24_eq (run_from_eq row17503Orientation.signs 8 42 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150 box17503_11_gram1049_run32_eq (run_from_eq row17503Orientation.signs 8 34 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a2516521648061302130608432546052869064806598429663946194608492439062605286714251648021506598429661946084 box17503_11_gram1049_run40_eq (run_from_eq row17503Orientation.signs 8 26 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a25165216480613021306084325460528690648065984296639461946084924390626052 box17503_11_gram1049_run48_eq (run_from_eq row17503Orientation.signs 8 18 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480 box17503_11_gram1049_run56_eq (run_from_eq row17503Orientation.signs 8 10 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a2516521 box17503_11_gram1049_run64_eq (run_from_eq row17503Orientation.signs 8 2 0xa251a24121305120321032a85098a387429687a5 box17503_11_gram1049_run72_eq (box17503_11_gram1049_run80_eq))))))))))

def box17503_11_gram1049 : Tree 11 := .close 82 0xa251a24121305120321032a85098a387429687a582a5906292a1a27175617261a251652164806130213060843254605286906480659842966394619460849243906260528671425164802150659842966194608492435043605286714251403164802150612032104296619460845043605243516480215065985043605254a1867143514031659851989285619450438671435164a961a995a887a184a154a140a1a941
private theorem box17503_11_gram1049_checked : box17503_11_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1048_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1049_run (by decide +kernel)

private def box17503_11_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1048_right.bind (run row17503Orientation.signs 8 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a21075a893a853a891a861a851a8a19886a791a451a4708387a170a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1050_run0 : Option (Grid 11) := box17503_11_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1050_run0_eq : (box17503_11_gram1048_right.bind (run row17503Orientation.signs 8 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a21075a893a853a891a861a851a8a19886a791a451a4708387a170a1a381a081a941)) = box17503_11_gram1050_run0 := by decide +kernel

private def box17503_11_gram1050_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1050_run0.bind (run row17503Orientation.signs 8 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a21075a893a853a891a861a851a8a19886a7))).map Grid.toRows)
private def box17503_11_gram1050_run8 : Option (Grid 11) := box17503_11_gram1050_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1050_run8_eq : (box17503_11_gram1050_run0.bind (run row17503Orientation.signs 8 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a21075a893a853a891a861a851a8a19886a7)) = box17503_11_gram1050_run8 := by decide +kernel

private def box17503_11_gram1050_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1050_run8.bind (run row17503Orientation.signs 8 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a210))).map Grid.toRows)
private def box17503_11_gram1050_run16 : Option (Grid 11) := box17503_11_gram1050_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1050_run16_eq : (box17503_11_gram1050_run8.bind (run row17503Orientation.signs 8 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a210)) = box17503_11_gram1050_run16 := by decide +kernel

private def box17503_11_gram1050_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1050_run16.bind (run row17503Orientation.signs 8 0x2096609440939062605292a140a1938165716071))).map Grid.toRows)
private def box17503_11_gram1050_run24 : Option (Grid 11) := box17503_11_gram1050_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1050_run24_eq : (box17503_11_gram1050_run16.bind (run row17503Orientation.signs 8 0x2096609440939062605292a140a1938165716071)) = box17503_11_gram1050_run24 := by decide +kernel

private def box17503_11_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1050_run24.bind (run row17503Orientation.signs 2 0x20966094))).map Grid.toRows)
private def box17503_11_gram1050_run32 : Option (Grid 11) := box17503_11_gram1050_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1050_run32_eq : (box17503_11_gram1050_run24.bind (run row17503Orientation.signs 2 0x20966094)) = box17503_11_gram1050_run32 := by decide +kernel

private theorem box17503_11_gram1050_run : box17503_11_gram1048_right.bind (run row17503Orientation.signs 34 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a21075a893a853a891a861a851a8a19886a791a451a4708387a170a1a381a081a941) = box17503_11_gram1050_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a21075a893a853a891a861a851a8a19886a791a451a4708387a170a1a381a081a941 box17503_11_gram1050_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a21075a893a853a891a861a851a8a19886a7 box17503_11_gram1050_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a210 box17503_11_gram1050_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x2096609440939062605292a140a1938165716071 box17503_11_gram1050_run24_eq (box17503_11_gram1050_run32_eq))))

def box17503_11_gram1050 : Tree 11 := .close 34 0x2096609440939062605292a140a1938165716071a251a03190315031502121a06480a21075a893a853a891a861a851a8a19886a791a451a4708387a170a1a381a081a941
private theorem box17503_11_gram1050_checked : box17503_11_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1048_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1050_run (by decide +kernel)

def box17503_11_gram1048 : Tree 11 := .split 14 0x40316052435154a15031659851986194903164a995a8a94153a891a8 1 10 (136994537865100) box17503_11_gram1049 box17503_11_gram1050
private theorem box17503_11_gram1048_checked : box17503_11_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1046_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1048_run box17503_11_gram1048_left_eq box17503_11_gram1048_right_eq box17503_11_gram1049_checked box17503_11_gram1050_checked

def box17503_11_gram1046 : Tree 11 := .split 13 0x954354a193814381a31053a891a8519884a1a381a08184318031 8 10 (-112041907122223) box17503_11_gram1047 box17503_11_gram1048
private theorem box17503_11_gram1046_checked : box17503_11_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1022_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1046_run box17503_11_gram1046_left_eq box17503_11_gram1046_right_eq box17503_11_gram1047_checked box17503_11_gram1048_checked

def box17503_11_gram1022 : Tree 11 := .split 2 0x91a451a4 1 8 (175158244879040) box17503_11_gram1023 box17503_11_gram1046
theorem box17503_11_gram1022_checked : box17503_11_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram956_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1022_run box17503_11_gram1022_left_eq box17503_11_gram1022_right_eq box17503_11_gram1023_checked box17503_11_gram1046_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
