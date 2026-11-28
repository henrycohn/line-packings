module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box15.Bounds

/-! # Gram checks for row 30657 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30657_15_gram6_run : box30657_15_gram0_right.bind (run row30657Orientation.signs 0 0x0) = box30657_15_gram0_right :=
  run_from_zero row30657Orientation.signs 0 box30657_15_gram0_right

private def box30657_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram0_right 0 0 6 7 (105542010454214) false).map Grid.toRows)
private def box30657_15_gram6_left : Option (Grid 12) := box30657_15_gram6_leftRows.map Grid.ofRows
private theorem box30657_15_gram6_left_eq : splitChild? row30657Orientation.signs box30657_15_gram0_right 0 0 6 7 (105542010454214) false = box30657_15_gram6_left := by decide +kernel

private def box30657_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram0_right 0 0 6 7 (105542010454214) true).map Grid.toRows)
private def box30657_15_gram6_right : Option (Grid 12) := box30657_15_gram6_rightRows.map Grid.ofRows
private theorem box30657_15_gram6_right_eq : splitChild? row30657Orientation.signs box30657_15_gram0_right 0 0 6 7 (105542010454214) true = box30657_15_gram6_right := by decide +kernel

private def box30657_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram6_left.bind (run row30657Orientation.signs 3 0xb07286b7b276))).map Grid.toRows)
private def box30657_15_gram7_run0 : Option (Grid 12) := box30657_15_gram7_run0Rows.map Grid.ofRows
private theorem box30657_15_gram7_run0_eq : (box30657_15_gram6_left.bind (run row30657Orientation.signs 3 0xb07286b7b276)) = box30657_15_gram7_run0 := by decide +kernel

private theorem box30657_15_gram7_run : box30657_15_gram6_left.bind (run row30657Orientation.signs 3 0xb07286b7b276) = box30657_15_gram7_run0 :=
  box30657_15_gram7_run0_eq

private def box30657_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram7_run0 0 0 6 7 (92931070704112) false).map Grid.toRows)
private def box30657_15_gram7_left : Option (Grid 12) := box30657_15_gram7_leftRows.map Grid.ofRows
private theorem box30657_15_gram7_left_eq : splitChild? row30657Orientation.signs box30657_15_gram7_run0 0 0 6 7 (92931070704112) false = box30657_15_gram7_left := by decide +kernel

private def box30657_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram7_run0 0 0 6 7 (92931070704112) true).map Grid.toRows)
private def box30657_15_gram7_right : Option (Grid 12) := box30657_15_gram7_rightRows.map Grid.ofRows
private theorem box30657_15_gram7_right_eq : splitChild? row30657Orientation.signs box30657_15_gram7_run0 0 0 6 7 (92931070704112) true = box30657_15_gram7_right := by decide +kernel

private def box30657_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram7_left.bind (run row30657Orientation.signs 32 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b1757194538691a5a175b1656083b073807385ba75baa9b695b6b5a67386708263b9a6b786b782b742b7b397a68797b6b276))).map Grid.toRows)
private def box30657_15_gram8_run0 : Option (Grid 12) := box30657_15_gram8_run0Rows.map Grid.ofRows
private theorem box30657_15_gram8_run0_eq : (box30657_15_gram7_left.bind (run row30657Orientation.signs 32 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b1757194538691a5a175b1656083b073807385ba75baa9b695b6b5a67386708263b9a6b786b782b742b7b397a68797b6b276)) = box30657_15_gram8_run0 := by decide +kernel

private def box30657_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram8_run0.bind (run row30657Orientation.signs 7 0xb07370b2b07370b2b07370b2b073))).map Grid.toRows)
private def box30657_15_gram8_run32 : Option (Grid 12) := box30657_15_gram8_run32Rows.map Grid.ofRows
private theorem box30657_15_gram8_run32_eq : (box30657_15_gram8_run0.bind (run row30657Orientation.signs 7 0xb07370b2b07370b2b07370b2b073)) = box30657_15_gram8_run32 := by decide +kernel

private theorem box30657_15_gram8_run : box30657_15_gram7_left.bind (run row30657Orientation.signs 39 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b1757194538691a5a175b1656083b073807385ba75baa9b695b6b5a67386708263b9a6b786b782b742b7b397a68797b6b276) = box30657_15_gram8_run32 :=
  run_from_eq row30657Orientation.signs 32 7 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b1757194538691a5a175b1656083b073807385ba75baa9b695b6b5a67386708263b9a6b786b782b742b7b397a68797b6b276 box30657_15_gram8_run0_eq (box30657_15_gram8_run32_eq)

private def box30657_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram8_run32 0 0 6 7 (86625600829061) false).map Grid.toRows)
private def box30657_15_gram8_left : Option (Grid 12) := box30657_15_gram8_leftRows.map Grid.ofRows
private theorem box30657_15_gram8_left_eq : splitChild? row30657Orientation.signs box30657_15_gram8_run32 0 0 6 7 (86625600829061) false = box30657_15_gram8_left := by decide +kernel

private def box30657_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram8_run32 0 0 6 7 (86625600829061) true).map Grid.toRows)
private def box30657_15_gram8_right : Option (Grid 12) := box30657_15_gram8_rightRows.map Grid.ofRows
private theorem box30657_15_gram8_right_eq : splitChild? row30657Orientation.signs box30657_15_gram8_run32 0 0 6 7 (86625600829061) true = box30657_15_gram8_right := by decide +kernel

private def box30657_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram8_left.bind (run row30657Orientation.signs 32 0x208770949074809390b270b240b2b042804280324051504132a94297a28798a65486b4769276b073507370b240b285ba75ba53a9a3b8a6b786b782b784a7b497a4976497b3974297b09797b695b67386b576b2769276b07370b27062))).map Grid.toRows)
private def box30657_15_gram9_run0 : Option (Grid 12) := box30657_15_gram9_run0Rows.map Grid.ofRows
private theorem box30657_15_gram9_run0_eq : (box30657_15_gram8_left.bind (run row30657Orientation.signs 32 0x208770949074809390b270b240b2b042804280324051504132a94297a28798a65486b4769276b073507370b240b285ba75ba53a9a3b8a6b786b782b784a7b497a4976497b3974297b09797b695b67386b576b2769276b07370b27062)) = box30657_15_gram9_run0 := by decide +kernel

private def box30657_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram9_run0.bind (run row30657Orientation.signs 14 0x208770949074809390b270b240b2b042804280324051504132a94297))).map Grid.toRows)
private def box30657_15_gram9_run32 : Option (Grid 12) := box30657_15_gram9_run32Rows.map Grid.ofRows
private theorem box30657_15_gram9_run32_eq : (box30657_15_gram9_run0.bind (run row30657Orientation.signs 14 0x208770949074809390b270b240b2b042804280324051504132a94297)) = box30657_15_gram9_run32 := by decide +kernel

private theorem box30657_15_gram9_run : box30657_15_gram8_left.bind (run row30657Orientation.signs 46 0x208770949074809390b270b240b2b042804280324051504132a94297a28798a65486b4769276b073507370b240b285ba75ba53a9a3b8a6b786b782b784a7b497a4976497b3974297b09797b695b67386b576b2769276b07370b27062) = box30657_15_gram9_run32 :=
  run_from_eq row30657Orientation.signs 32 14 0x208770949074809390b270b240b2b042804280324051504132a94297a28798a65486b4769276b073507370b240b285ba75ba53a9a3b8a6b786b782b784a7b497a4976497b3974297b09797b695b67386b576b2769276b07370b27062 box30657_15_gram9_run0_eq (box30657_15_gram9_run32_eq)

def box30657_15_gram9 : Tree 12 := .close 46 0x208770949074809390b270b240b2b042804280324051504132a94297a28798a65486b4769276b073507370b240b285ba75ba53a9a3b8a6b786b782b784a7b497a4976497b3974297b09797b695b67386b576b2769276b07370b27062
private theorem box30657_15_gram9_checked : box30657_15_gram9.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box30657_15_gram9_run (by decide +kernel)

private def box30657_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram8_right.bind (run row30657Orientation.signs 32 0x842181302130312032a9a3863175806521b48154715460735073816370b253415431312085ba75ba63a953a932a984a743a74297a287a9b695b6b5a65486a38673869276b175317571b421b463b963a9a3b8a6b786b7a4b782b742b784a7b497a4976497b39797b6b276))).map Grid.toRows)
private def box30657_15_gram10_run0 : Option (Grid 12) := box30657_15_gram10_run0Rows.map Grid.ofRows
private theorem box30657_15_gram10_run0_eq : (box30657_15_gram8_right.bind (run row30657Orientation.signs 32 0x842181302130312032a9a3863175806521b48154715460735073816370b253415431312085ba75ba63a953a932a984a743a74297a287a9b695b6b5a65486a38673869276b175317571b421b463b963a9a3b8a6b786b7a4b782b742b784a7b497a4976497b39797b6b276)) = box30657_15_gram10_run0 := by decide +kernel

private def box30657_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram10_run0.bind (run row30657Orientation.signs 21 0x842181302130312032a9a3863175806521b48154715460735073816370b253415431312085ba75ba63a9))).map Grid.toRows)
private def box30657_15_gram10_run32 : Option (Grid 12) := box30657_15_gram10_run32Rows.map Grid.ofRows
private theorem box30657_15_gram10_run32_eq : (box30657_15_gram10_run0.bind (run row30657Orientation.signs 21 0x842181302130312032a9a3863175806521b48154715460735073816370b253415431312085ba75ba63a9)) = box30657_15_gram10_run32 := by decide +kernel

private theorem box30657_15_gram10_run : box30657_15_gram8_right.bind (run row30657Orientation.signs 53 0x842181302130312032a9a3863175806521b48154715460735073816370b253415431312085ba75ba63a953a932a984a743a74297a287a9b695b6b5a65486a38673869276b175317571b421b463b963a9a3b8a6b786b7a4b782b742b784a7b497a4976497b39797b6b276) = box30657_15_gram10_run32 :=
  run_from_eq row30657Orientation.signs 32 21 0x842181302130312032a9a3863175806521b48154715460735073816370b253415431312085ba75ba63a953a932a984a743a74297a287a9b695b6b5a65486a38673869276b175317571b421b463b963a9a3b8a6b786b7a4b782b742b784a7b497a4976497b39797b6b276 box30657_15_gram10_run0_eq (box30657_15_gram10_run32_eq)

def box30657_15_gram10 : Tree 12 := .close 53 0x842181302130312032a9a3863175806521b48154715460735073816370b253415431312085ba75ba63a953a932a984a743a74297a287a9b695b6b5a65486a38673869276b175317571b421b463b963a9a3b8a6b786b7a4b782b742b784a7b497a4976497b39797b6b276
private theorem box30657_15_gram10_checked : box30657_15_gram10.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box30657_15_gram10_run (by decide +kernel)

def box30657_15_gram8 : Tree 12 := .split 39 0xb07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b07370b2b1757194538691a5a175b1656083b073807385ba75baa9b695b6b5a67386708263b9a6b786b782b742b7b397a68797b6b276 6 7 (86625600829061) box30657_15_gram9 box30657_15_gram10
private theorem box30657_15_gram8_checked : box30657_15_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box30657_15_gram8_run box30657_15_gram8_left_eq box30657_15_gram8_right_eq box30657_15_gram9_checked box30657_15_gram10_checked

private def box30657_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram7_right.bind (run row30657Orientation.signs 17 0x91a5a175a07275ba63a9a2875287a9b695b6b5a67082a6b786b782b7a6877586b276))).map Grid.toRows)
private def box30657_15_gram11_run0 : Option (Grid 12) := box30657_15_gram11_run0Rows.map Grid.ofRows
private theorem box30657_15_gram11_run0_eq : (box30657_15_gram7_right.bind (run row30657Orientation.signs 17 0x91a5a175a07275ba63a9a2875287a9b695b6b5a67082a6b786b782b7a6877586b276)) = box30657_15_gram11_run0 := by decide +kernel

private theorem box30657_15_gram11_run : box30657_15_gram7_right.bind (run row30657Orientation.signs 17 0x91a5a175a07275ba63a9a2875287a9b695b6b5a67082a6b786b782b7a6877586b276) = box30657_15_gram11_run0 :=
  box30657_15_gram11_run0_eq

private def box30657_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram11_run0 0 0 6 7 (99236540579163) false).map Grid.toRows)
private def box30657_15_gram11_left : Option (Grid 12) := box30657_15_gram11_leftRows.map Grid.ofRows
private theorem box30657_15_gram11_left_eq : splitChild? row30657Orientation.signs box30657_15_gram11_run0 0 0 6 7 (99236540579163) false = box30657_15_gram11_left := by decide +kernel

private def box30657_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram11_run0 0 0 6 7 (99236540579163) true).map Grid.toRows)
private def box30657_15_gram11_right : Option (Grid 12) := box30657_15_gram11_rightRows.map Grid.ofRows
private theorem box30657_15_gram11_right_eq : splitChild? row30657Orientation.signs box30657_15_gram11_run0 0 0 6 7 (99236540579163) true = box30657_15_gram11_right := by decide +kernel

private def box30657_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram11_left.bind (run row30657Orientation.signs 32 0xa062a0426042a0324051504132a942b75486a386507370b240b2b0a2b492b0526052a0325032532085ba75ba63a953a932a9a3b884a7b3974297a2875287a9b695b6b5a652a6a38673869276507385ba63b963a9b398a9b798b7a6b786b7a4b782b742b798a7b4976497b09797b6a38673865386b276))).map Grid.toRows)
private def box30657_15_gram12_run0 : Option (Grid 12) := box30657_15_gram12_run0Rows.map Grid.ofRows
private theorem box30657_15_gram12_run0_eq : (box30657_15_gram11_left.bind (run row30657Orientation.signs 32 0xa062a0426042a0324051504132a942b75486a386507370b240b2b0a2b492b0526052a0325032532085ba75ba63a953a932a9a3b884a7b3974297a2875287a9b695b6b5a652a6a38673869276507385ba63b963a9b398a9b798b7a6b786b7a4b782b742b798a7b4976497b09797b6a38673865386b276)) = box30657_15_gram12_run0 := by decide +kernel

private def box30657_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram12_run0.bind (run row30657Orientation.signs 27 0xa062a0426042a0324051504132a942b75486a386507370b240b2b0a2b492b0526052a0325032532085ba75ba63a953a932a9a3b884a7))).map Grid.toRows)
private def box30657_15_gram12_run32 : Option (Grid 12) := box30657_15_gram12_run32Rows.map Grid.ofRows
private theorem box30657_15_gram12_run32_eq : (box30657_15_gram12_run0.bind (run row30657Orientation.signs 27 0xa062a0426042a0324051504132a942b75486a386507370b240b2b0a2b492b0526052a0325032532085ba75ba63a953a932a9a3b884a7)) = box30657_15_gram12_run32 := by decide +kernel

private theorem box30657_15_gram12_run : box30657_15_gram11_left.bind (run row30657Orientation.signs 59 0xa062a0426042a0324051504132a942b75486a386507370b240b2b0a2b492b0526052a0325032532085ba75ba63a953a932a9a3b884a7b3974297a2875287a9b695b6b5a652a6a38673869276507385ba63b963a9b398a9b798b7a6b786b7a4b782b742b798a7b4976497b09797b6a38673865386b276) = box30657_15_gram12_run32 :=
  run_from_eq row30657Orientation.signs 32 27 0xa062a0426042a0324051504132a942b75486a386507370b240b2b0a2b492b0526052a0325032532085ba75ba63a953a932a9a3b884a7b3974297a2875287a9b695b6b5a652a6a38673869276507385ba63b963a9b398a9b798b7a6b786b7a4b782b742b798a7b4976497b09797b6a38673865386b276 box30657_15_gram12_run0_eq (box30657_15_gram12_run32_eq)

def box30657_15_gram12 : Tree 12 := .close 59 0xa062a0426042a0324051504132a942b75486a386507370b240b2b0a2b492b0526052a0325032532085ba75ba63a953a932a9a3b884a7b3974297a2875287a9b695b6b5a652a6a38673869276507385ba63b963a9b398a9b798b7a6b786b7a4b782b742b798a7b4976497b09797b6a38673865386b276
private theorem box30657_15_gram12_checked : box30657_15_gram12.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box30657_15_gram12_run (by decide +kernel)

private def box30657_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram11_right.bind (run row30657Orientation.signs 32 0x7321713021303120321032a92197a38673863186817691a561a58175a1657194a1749174617481637162213063a932a9a38691a561a5a175317571b471947032532085ba75ba63a953a932a95287a9b695b6b5a652a6a3867386927691a5b175a175719485ba75ba63a9a6b786b7a4b7b497649797b6a386b576))).map Grid.toRows)
private def box30657_15_gram13_run0 : Option (Grid 12) := box30657_15_gram13_run0Rows.map Grid.ofRows
private theorem box30657_15_gram13_run0_eq : (box30657_15_gram11_right.bind (run row30657Orientation.signs 32 0x7321713021303120321032a92197a38673863186817691a561a58175a1657194a1749174617481637162213063a932a9a38691a561a5a175317571b471947032532085ba75ba63a953a932a95287a9b695b6b5a652a6a3867386927691a5b175a175719485ba75ba63a9a6b786b7a4b7b497649797b6a386b576)) = box30657_15_gram13_run0 := by decide +kernel

private def box30657_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram13_run0.bind (run row30657Orientation.signs 29 0x7321713021303120321032a92197a38673863186817691a561a58175a1657194a1749174617481637162213063a932a9a38691a561a5a1753175))).map Grid.toRows)
private def box30657_15_gram13_run32 : Option (Grid 12) := box30657_15_gram13_run32Rows.map Grid.ofRows
private theorem box30657_15_gram13_run32_eq : (box30657_15_gram13_run0.bind (run row30657Orientation.signs 29 0x7321713021303120321032a92197a38673863186817691a561a58175a1657194a1749174617481637162213063a932a9a38691a561a5a1753175)) = box30657_15_gram13_run32 := by decide +kernel

private theorem box30657_15_gram13_run : box30657_15_gram11_right.bind (run row30657Orientation.signs 61 0x7321713021303120321032a92197a38673863186817691a561a58175a1657194a1749174617481637162213063a932a9a38691a561a5a175317571b471947032532085ba75ba63a953a932a95287a9b695b6b5a652a6a3867386927691a5b175a175719485ba75ba63a9a6b786b7a4b7b497649797b6a386b576) = box30657_15_gram13_run32 :=
  run_from_eq row30657Orientation.signs 32 29 0x7321713021303120321032a92197a38673863186817691a561a58175a1657194a1749174617481637162213063a932a9a38691a561a5a175317571b471947032532085ba75ba63a953a932a95287a9b695b6b5a652a6a3867386927691a5b175a175719485ba75ba63a9a6b786b7a4b7b497649797b6a386b576 box30657_15_gram13_run0_eq (box30657_15_gram13_run32_eq)

def box30657_15_gram13 : Tree 12 := .close 61 0x7321713021303120321032a92197a38673863186817691a561a58175a1657194a1749174617481637162213063a932a9a38691a561a5a175317571b471947032532085ba75ba63a953a932a95287a9b695b6b5a652a6a3867386927691a5b175a175719485ba75ba63a9a6b786b7a4b7b497649797b6a386b576
private theorem box30657_15_gram13_checked : box30657_15_gram13.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box30657_15_gram13_run (by decide +kernel)

def box30657_15_gram11 : Tree 12 := .split 17 0x91a5a175a07275ba63a9a2875287a9b695b6b5a67082a6b786b782b7a6877586b276 6 7 (99236540579163) box30657_15_gram12 box30657_15_gram13
private theorem box30657_15_gram11_checked : box30657_15_gram11.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box30657_15_gram11_run box30657_15_gram11_left_eq box30657_15_gram11_right_eq box30657_15_gram12_checked box30657_15_gram13_checked

def box30657_15_gram7 : Tree 12 := .split 3 0xb07286b7b276 6 7 (92931070704112) box30657_15_gram8 box30657_15_gram11
private theorem box30657_15_gram7_checked : box30657_15_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box30657_15_gram7_run box30657_15_gram7_left_eq box30657_15_gram7_right_eq box30657_15_gram8_checked box30657_15_gram11_checked

private def box30657_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram6_right.bind (run row30657Orientation.signs 20 0x81a691a56185a175817571b4a9b6a6b781b5b1a5a68576858675b175a17585ba75ba95b67586b576))).map Grid.toRows)
private def box30657_15_gram14_run0 : Option (Grid 12) := box30657_15_gram14_run0Rows.map Grid.ofRows
private theorem box30657_15_gram14_run0_eq : (box30657_15_gram6_right.bind (run row30657Orientation.signs 20 0x81a691a56185a175817571b4a9b6a6b781b5b1a5a68576858675b175a17585ba75ba95b67586b576)) = box30657_15_gram14_run0 := by decide +kernel

private theorem box30657_15_gram14_run : box30657_15_gram6_right.bind (run row30657Orientation.signs 20 0x81a691a56185a175817571b4a9b6a6b781b5b1a5a68576858675b175a17585ba75ba95b67586b576) = box30657_15_gram14_run0 :=
  box30657_15_gram14_run0_eq

private def box30657_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram14_run0 0 0 6 7 (116212125085696) false).map Grid.toRows)
private def box30657_15_gram14_left : Option (Grid 12) := box30657_15_gram14_leftRows.map Grid.ofRows
private theorem box30657_15_gram14_left_eq : splitChild? row30657Orientation.signs box30657_15_gram14_run0 0 0 6 7 (116212125085696) false = box30657_15_gram14_left := by decide +kernel

private def box30657_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram14_run0 0 0 6 7 (116212125085696) true).map Grid.toRows)
private def box30657_15_gram14_right : Option (Grid 12) := box30657_15_gram14_rightRows.map Grid.ofRows
private theorem box30657_15_gram14_right_eq : splitChild? row30657Orientation.signs box30657_15_gram14_run0 0 0 6 7 (116212125085696) true = box30657_15_gram14_right := by decide +kernel

private def box30657_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram14_left.bind (run row30657Orientation.signs 32 0x3186817661857162213031868176618571622130a386318681766185817571947162213063a932a9a3863186817691a5618581757194a1627162213063a932a992a6a386318691a56185a17581757162213063a932a9a287a9b6a386318692768175719463a9a6b786b782b797b6b276))).map Grid.toRows)
private def box30657_15_gram15_run0 : Option (Grid 12) := box30657_15_gram15_run0Rows.map Grid.ofRows
private theorem box30657_15_gram15_run0_eq : (box30657_15_gram14_left.bind (run row30657Orientation.signs 32 0x3186817661857162213031868176618571622130a386318681766185817571947162213063a932a9a3863186817691a5618581757194a1627162213063a932a992a6a386318691a56185a17581757162213063a932a9a287a9b6a386318692768175719463a9a6b786b782b797b6b276)) = box30657_15_gram15_run0 := by decide +kernel

private def box30657_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram15_run0.bind (run row30657Orientation.signs 24 0x3186817661857162213031868176618571622130a386318681766185817571947162213063a932a9a3863186817691a5))).map Grid.toRows)
private def box30657_15_gram15_run32 : Option (Grid 12) := box30657_15_gram15_run32Rows.map Grid.ofRows
private theorem box30657_15_gram15_run32_eq : (box30657_15_gram15_run0.bind (run row30657Orientation.signs 24 0x3186817661857162213031868176618571622130a386318681766185817571947162213063a932a9a3863186817691a5)) = box30657_15_gram15_run32 := by decide +kernel

private theorem box30657_15_gram15_run : box30657_15_gram14_left.bind (run row30657Orientation.signs 56 0x3186817661857162213031868176618571622130a386318681766185817571947162213063a932a9a3863186817691a5618581757194a1627162213063a932a992a6a386318691a56185a17581757162213063a932a9a287a9b6a386318692768175719463a9a6b786b782b797b6b276) = box30657_15_gram15_run32 :=
  run_from_eq row30657Orientation.signs 32 24 0x3186817661857162213031868176618571622130a386318681766185817571947162213063a932a9a3863186817691a5618581757194a1627162213063a932a992a6a386318691a56185a17581757162213063a932a9a287a9b6a386318692768175719463a9a6b786b782b797b6b276 box30657_15_gram15_run0_eq (box30657_15_gram15_run32_eq)

private def box30657_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram15_run32 0 0 6 7 (110877067769955) false).map Grid.toRows)
private def box30657_15_gram15_left : Option (Grid 12) := box30657_15_gram15_leftRows.map Grid.ofRows
private theorem box30657_15_gram15_left_eq : splitChild? row30657Orientation.signs box30657_15_gram15_run32 0 0 6 7 (110877067769955) false = box30657_15_gram15_left := by decide +kernel

private def box30657_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_15_gram15_run32 0 0 6 7 (110877067769955) true).map Grid.toRows)
private def box30657_15_gram15_right : Option (Grid 12) := box30657_15_gram15_rightRows.map Grid.ofRows
private theorem box30657_15_gram15_right_eq : splitChild? row30657Orientation.signs box30657_15_gram15_run32 0 0 6 7 (110877067769955) true = box30657_15_gram15_right := by decide +kernel

private def box30657_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram15_left.bind (run row30657Orientation.signs 9 0x7195719491747162213032a9a9b797b69276))).map Grid.toRows)
private def box30657_15_gram16_run0 : Option (Grid 12) := box30657_15_gram16_run0Rows.map Grid.ofRows
private theorem box30657_15_gram16_run0_eq : (box30657_15_gram15_left.bind (run row30657Orientation.signs 9 0x7195719491747162213032a9a9b797b69276)) = box30657_15_gram16_run0 := by decide +kernel

private theorem box30657_15_gram16_run : box30657_15_gram15_left.bind (run row30657Orientation.signs 9 0x7195719491747162213032a9a9b797b69276) = box30657_15_gram16_run0 :=
  box30657_15_gram16_run0_eq

def box30657_15_gram16 : Tree 12 := .close 9 0x7195719491747162213032a9a9b797b69276
private theorem box30657_15_gram16_checked : box30657_15_gram16.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box30657_15_gram16_run (by decide +kernel)

private def box30657_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram15_right.bind (run row30657Orientation.signs 32 0x76212130312032a9a287a9b6a3863186927621766185817571947162213085ba75ba63a932a9a9b7a6b786b782b797b63186b576b27692768176618571622130))).map Grid.toRows)
private def box30657_15_gram17_run0 : Option (Grid 12) := box30657_15_gram17_run0Rows.map Grid.ofRows
private theorem box30657_15_gram17_run0_eq : (box30657_15_gram15_right.bind (run row30657Orientation.signs 32 0x76212130312032a9a287a9b6a3863186927621766185817571947162213085ba75ba63a932a9a9b7a6b786b782b797b63186b576b27692768176618571622130)) = box30657_15_gram17_run0 := by decide +kernel

private theorem box30657_15_gram17_run : box30657_15_gram15_right.bind (run row30657Orientation.signs 32 0x76212130312032a9a287a9b6a3863186927621766185817571947162213085ba75ba63a932a9a9b7a6b786b782b797b63186b576b27692768176618571622130) = box30657_15_gram17_run0 :=
  box30657_15_gram17_run0_eq

def box30657_15_gram17 : Tree 12 := .close 32 0x76212130312032a9a287a9b6a3863186927621766185817571947162213085ba75ba63a932a9a9b7a6b786b782b797b63186b576b27692768176618571622130
private theorem box30657_15_gram17_checked : box30657_15_gram17.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box30657_15_gram17_run (by decide +kernel)

def box30657_15_gram15 : Tree 12 := .split 56 0x3186817661857162213031868176618571622130a386318681766185817571947162213063a932a9a3863186817691a5618581757194a1627162213063a932a992a6a386318691a56185a17581757162213063a932a9a287a9b6a386318692768175719463a9a6b786b782b797b6b276 6 7 (110877067769955) box30657_15_gram16 box30657_15_gram17
private theorem box30657_15_gram15_checked : box30657_15_gram15.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box30657_15_gram15_run box30657_15_gram15_left_eq box30657_15_gram15_right_eq box30657_15_gram16_checked box30657_15_gram17_checked

private def box30657_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_15_gram14_right.bind (run row30657Orientation.signs 1 0xb576))).map Grid.toRows)
private def box30657_15_gram18_run0 : Option (Grid 12) := box30657_15_gram18_run0Rows.map Grid.ofRows
private theorem box30657_15_gram18_run0_eq : (box30657_15_gram14_right.bind (run row30657Orientation.signs 1 0xb576)) = box30657_15_gram18_run0 := by decide +kernel

private theorem box30657_15_gram18_run : box30657_15_gram14_right.bind (run row30657Orientation.signs 1 0xb576) = box30657_15_gram18_run0 :=
  box30657_15_gram18_run0_eq

def box30657_15_gram18 : Tree 12 := .close 1 0xb576
private theorem box30657_15_gram18_checked : box30657_15_gram18.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box30657_15_gram18_run (by decide +kernel)

def box30657_15_gram14 : Tree 12 := .split 20 0x81a691a56185a175817571b4a9b6a6b781b5b1a5a68576858675b175a17585ba75ba95b67586b576 6 7 (116212125085696) box30657_15_gram15 box30657_15_gram18
private theorem box30657_15_gram14_checked : box30657_15_gram14.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box30657_15_gram14_run box30657_15_gram14_left_eq box30657_15_gram14_right_eq box30657_15_gram15_checked box30657_15_gram18_checked

def box30657_15_gram6 : Tree 12 := .split 0 0x0 6 7 (105542010454214) box30657_15_gram7 box30657_15_gram14
theorem box30657_15_gram6_checked : box30657_15_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_15_gram6_run box30657_15_gram6_left_eq box30657_15_gram6_right_eq box30657_15_gram7_checked box30657_15_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
