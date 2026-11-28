module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds

/-! # Gram checks for row 17479 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram0_right.bind (run row17479Orientation.signs 11 0x5032425121303210513221303210213032102185b581))).map Grid.toRows)
private def box17479_14_gram30_run0 : Option (Grid 12) := box17479_14_gram30_run0Rows.map Grid.ofRows
private theorem box17479_14_gram30_run0_eq : (box17479_14_gram0_right.bind (run row17479Orientation.signs 11 0x5032425121303210513221303210213032102185b581)) = box17479_14_gram30_run0 := by decide +kernel

private theorem box17479_14_gram30_run : box17479_14_gram0_right.bind (run row17479Orientation.signs 11 0x5032425121303210513221303210213032102185b581) = box17479_14_gram30_run0 :=
  box17479_14_gram30_run0_eq

private def box17479_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram30_run0 0 0 0 5 (121187763945704) false).map Grid.toRows)
private def box17479_14_gram30_left : Option (Grid 12) := box17479_14_gram30_leftRows.map Grid.ofRows
private theorem box17479_14_gram30_left_eq : splitChild? row17479Orientation.signs box17479_14_gram30_run0 0 0 0 5 (121187763945704) false = box17479_14_gram30_left := by decide +kernel

private def box17479_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram30_run0 0 0 0 5 (121187763945704) true).map Grid.toRows)
private def box17479_14_gram30_right : Option (Grid 12) := box17479_14_gram30_rightRows.map Grid.ofRows
private theorem box17479_14_gram30_right_eq : splitChild? row17479Orientation.signs box17479_14_gram30_run0 0 0 0 5 (121187763945704) true = box17479_14_gram30_right := by decide +kernel

private def box17479_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram30_left.bind (run row17479Orientation.signs 10 0x9562923192439143432194606052405150215120))).map Grid.toRows)
private def box17479_14_gram31_run0 : Option (Grid 12) := box17479_14_gram31_run0Rows.map Grid.ofRows
private theorem box17479_14_gram31_run0_eq : (box17479_14_gram30_left.bind (run row17479Orientation.signs 10 0x9562923192439143432194606052405150215120)) = box17479_14_gram31_run0 := by decide +kernel

private theorem box17479_14_gram31_run : box17479_14_gram30_left.bind (run row17479Orientation.signs 10 0x9562923192439143432194606052405150215120) = box17479_14_gram31_run0 :=
  box17479_14_gram31_run0_eq

private def box17479_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram31_run0 0 0 0 5 (91903883928142) false).map Grid.toRows)
private def box17479_14_gram31_left : Option (Grid 12) := box17479_14_gram31_leftRows.map Grid.ofRows
private theorem box17479_14_gram31_left_eq : splitChild? row17479Orientation.signs box17479_14_gram31_run0 0 0 0 5 (91903883928142) false = box17479_14_gram31_left := by decide +kernel

private def box17479_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram31_run0 0 0 0 5 (91903883928142) true).map Grid.toRows)
private def box17479_14_gram31_right : Option (Grid 12) := box17479_14_gram31_rightRows.map Grid.ofRows
private theorem box17479_14_gram31_right_eq : splitChild? row17479Orientation.signs box17479_14_gram31_run0 0 0 0 5 (91903883928142) true = box17479_14_gram31_right := by decide +kernel

private def box17479_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram31_left.bind (run row17479Orientation.signs 6 0x215021303210502121505120))).map Grid.toRows)
private def box17479_14_gram32_run0 : Option (Grid 12) := box17479_14_gram32_run0Rows.map Grid.ofRows
private theorem box17479_14_gram32_run0_eq : (box17479_14_gram31_left.bind (run row17479Orientation.signs 6 0x215021303210502121505120)) = box17479_14_gram32_run0 := by decide +kernel

private theorem box17479_14_gram32_run : box17479_14_gram31_left.bind (run row17479Orientation.signs 6 0x215021303210502121505120) = box17479_14_gram32_run0 :=
  box17479_14_gram32_run0_eq

def box17479_14_gram32 : Tree 12 := .close 6 0x215021303210502121505120
private theorem box17479_14_gram32_checked : box17479_14_gram32.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram32_run (by decide +kernel)

private def box17479_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram31_right.bind (run row17479Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17479_14_gram33_run0 : Option (Grid 12) := box17479_14_gram33_run0Rows.map Grid.ofRows
private theorem box17479_14_gram33_run0_eq : (box17479_14_gram31_right.bind (run row17479Orientation.signs 1 0x6052)) = box17479_14_gram33_run0 := by decide +kernel

private theorem box17479_14_gram33_run : box17479_14_gram31_right.bind (run row17479Orientation.signs 1 0x6052) = box17479_14_gram33_run0 :=
  box17479_14_gram33_run0_eq

private def box17479_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram33_run0 0 0 1 5 (143852734906673) false).map Grid.toRows)
private def box17479_14_gram33_left : Option (Grid 12) := box17479_14_gram33_leftRows.map Grid.ofRows
private theorem box17479_14_gram33_left_eq : splitChild? row17479Orientation.signs box17479_14_gram33_run0 0 0 1 5 (143852734906673) false = box17479_14_gram33_left := by decide +kernel

private def box17479_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram33_run0 0 0 1 5 (143852734906673) true).map Grid.toRows)
private def box17479_14_gram33_right : Option (Grid 12) := box17479_14_gram33_rightRows.map Grid.ofRows
private theorem box17479_14_gram33_right_eq : splitChild? row17479Orientation.signs box17479_14_gram33_run0 0 0 1 5 (143852734906673) true = box17479_14_gram33_right := by decide +kernel

private def box17479_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram33_left.bind (run row17479Orientation.signs 4 0x82658651b0546152))).map Grid.toRows)
private def box17479_14_gram34_run0 : Option (Grid 12) := box17479_14_gram34_run0Rows.map Grid.ofRows
private theorem box17479_14_gram34_run0_eq : (box17479_14_gram33_left.bind (run row17479Orientation.signs 4 0x82658651b0546152)) = box17479_14_gram34_run0 := by decide +kernel

private theorem box17479_14_gram34_run : box17479_14_gram33_left.bind (run row17479Orientation.signs 4 0x82658651b0546152) = box17479_14_gram34_run0 :=
  box17479_14_gram34_run0_eq

private def box17479_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram34_run0 0 0 0 5 (106545823936923) false).map Grid.toRows)
private def box17479_14_gram34_left : Option (Grid 12) := box17479_14_gram34_leftRows.map Grid.ofRows
private theorem box17479_14_gram34_left_eq : splitChild? row17479Orientation.signs box17479_14_gram34_run0 0 0 0 5 (106545823936923) false = box17479_14_gram34_left := by decide +kernel

private def box17479_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram34_run0 0 0 0 5 (106545823936923) true).map Grid.toRows)
private def box17479_14_gram34_right : Option (Grid 12) := box17479_14_gram34_rightRows.map Grid.ofRows
private theorem box17479_14_gram34_right_eq : splitChild? row17479Orientation.signs box17479_14_gram34_run0 0 0 0 5 (106545823936923) true = box17479_14_gram34_right := by decide +kernel

private def box17479_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram34_left.bind (run row17479Orientation.signs 32 0xb2a3b283a27373a2b3827382a37287b171203210b2a7a395b3a4ba7474a3a273a543a24373827432813287b182514251432195602130532071205120321073a5a395739570954253a543904381324251432140219560946097506450735021305320321097a5a395b154605242514051956021505310))).map Grid.toRows)
private def box17479_14_gram35_run0 : Option (Grid 12) := box17479_14_gram35_run0Rows.map Grid.ofRows
private theorem box17479_14_gram35_run0_eq : (box17479_14_gram34_left.bind (run row17479Orientation.signs 32 0xb2a3b283a27373a2b3827382a37287b171203210b2a7a395b3a4ba7474a3a273a543a24373827432813287b182514251432195602130532071205120321073a5a395739570954253a543904381324251432140219560946097506450735021305320321097a5a395b154605242514051956021505310)) = box17479_14_gram35_run0 := by decide +kernel

private def box17479_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram35_run0.bind (run row17479Orientation.signs 27 0xb2a3b283a27373a2b3827382a37287b171203210b2a7a395b3a4ba7474a3a273a543a24373827432813287b182514251432195602130))).map Grid.toRows)
private def box17479_14_gram35_run32 : Option (Grid 12) := box17479_14_gram35_run32Rows.map Grid.ofRows
private theorem box17479_14_gram35_run32_eq : (box17479_14_gram35_run0.bind (run row17479Orientation.signs 27 0xb2a3b283a27373a2b3827382a37287b171203210b2a7a395b3a4ba7474a3a273a543a24373827432813287b182514251432195602130)) = box17479_14_gram35_run32 := by decide +kernel

private theorem box17479_14_gram35_run : box17479_14_gram34_left.bind (run row17479Orientation.signs 59 0xb2a3b283a27373a2b3827382a37287b171203210b2a7a395b3a4ba7474a3a273a543a24373827432813287b182514251432195602130532071205120321073a5a395739570954253a543904381324251432140219560946097506450735021305320321097a5a395b154605242514051956021505310) = box17479_14_gram35_run32 :=
  run_from_eq row17479Orientation.signs 32 27 0xb2a3b283a27373a2b3827382a37287b171203210b2a7a395b3a4ba7474a3a273a543a24373827432813287b182514251432195602130532071205120321073a5a395739570954253a543904381324251432140219560946097506450735021305320321097a5a395b154605242514051956021505310 box17479_14_gram35_run0_eq (box17479_14_gram35_run32_eq)

def box17479_14_gram35 : Tree 12 := .close 59 0xb2a3b283a27373a2b3827382a37287b171203210b2a7a395b3a4ba7474a3a273a543a24373827432813287b182514251432195602130532071205120321073a5a395739570954253a543904381324251432140219560946097506450735021305320321097a5a395b154605242514051956021505310
private theorem box17479_14_gram35_checked : box17479_14_gram35.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram35_run (by decide +kernel)

private def box17479_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram34_right.bind (run row17479Orientation.signs 32 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053a5437592813242514321a69095609750925021306310321097a5a395a0957095a07592659053a5437592425143219560975092502130321097a5a395a095709592659053a54395602130321097a5a395b6858265b15490536352b9428651425143219560946064509250615021303210905360524251b0514051956021505310))).map Grid.toRows)
private def box17479_14_gram36_run0 : Option (Grid 12) := box17479_14_gram36_run0Rows.map Grid.ofRows
private theorem box17479_14_gram36_run0_eq : (box17479_14_gram34_right.bind (run row17479Orientation.signs 32 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053a5437592813242514321a69095609750925021306310321097a5a395a0957095a07592659053a5437592425143219560975092502130321097a5a395a095709592659053a54395602130321097a5a395b6858265b15490536352b9428651425143219560946064509250615021303210905360524251b0514051956021505310)) = box17479_14_gram36_run0 := by decide +kernel

private def box17479_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram36_run0.bind (run row17479Orientation.signs 32 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053a5437592813242514321a69095609750925021306310321097a5a395a0957095a07592659053a5437592425143219560975092502130321097a5a395a0957095))).map Grid.toRows)
private def box17479_14_gram36_run32 : Option (Grid 12) := box17479_14_gram36_run32Rows.map Grid.ofRows
private theorem box17479_14_gram36_run32_eq : (box17479_14_gram36_run0.bind (run row17479Orientation.signs 32 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053a5437592813242514321a69095609750925021306310321097a5a395a0957095a07592659053a5437592425143219560975092502130321097a5a395a0957095)) = box17479_14_gram36_run32 := by decide +kernel

private def box17479_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram36_run32.bind (run row17479Orientation.signs 26 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053))).map Grid.toRows)
private def box17479_14_gram36_run64 : Option (Grid 12) := box17479_14_gram36_run64Rows.map Grid.ofRows
private theorem box17479_14_gram36_run64_eq : (box17479_14_gram36_run32.bind (run row17479Orientation.signs 26 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053)) = box17479_14_gram36_run64 := by decide +kernel

private theorem box17479_14_gram36_run : box17479_14_gram34_right.bind (run row17479Orientation.signs 90 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053a5437592813242514321a69095609750925021306310321097a5a395a0957095a07592659053a5437592425143219560975092502130321097a5a395a095709592659053a54395602130321097a5a395b6858265b15490536352b9428651425143219560946064509250615021303210905360524251b0514051956021505310) = box17479_14_gram36_run64 :=
  run_from_eq row17479Orientation.signs 32 58 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053a5437592813242514321a69095609750925021306310321097a5a395a0957095a07592659053a5437592425143219560975092502130321097a5a395a095709592659053a54395602130321097a5a395b6858265b15490536352b9428651425143219560946064509250615021303210905360524251b0514051956021505310 box17479_14_gram36_run0_eq (run_from_eq row17479Orientation.signs 32 26 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053a5437592813242514321a69095609750925021306310321097a5a395a0957095a07592659053a5437592425143219560975092502130321097a5a395a0957095 box17479_14_gram36_run32_eq (box17479_14_gram36_run64_eq))

private def box17479_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram36_run64 0 0 1 5 (132438102596631) false).map Grid.toRows)
private def box17479_14_gram36_left : Option (Grid 12) := box17479_14_gram36_leftRows.map Grid.ofRows
private theorem box17479_14_gram36_left_eq : splitChild? row17479Orientation.signs box17479_14_gram36_run64 0 0 1 5 (132438102596631) false = box17479_14_gram36_left := by decide +kernel

private def box17479_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram36_run64 0 0 1 5 (132438102596631) true).map Grid.toRows)
private def box17479_14_gram36_right : Option (Grid 12) := box17479_14_gram36_rightRows.map Grid.ofRows
private theorem box17479_14_gram36_right_eq : splitChild? row17479Orientation.signs box17479_14_gram36_run64 0 0 1 5 (132438102596631) true = box17479_14_gram36_right := by decide +kernel

private def box17479_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram36_left.bind (run row17479Orientation.signs 32 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543a2437592b3828132b68142514321b690a690ba60956097509250634032402130a0b7b9a7b2a7a09697a5a3959265a6b4b3a4b06461939053a543a24375928132b6814321b690a690ba60b96095606450925063403240b9a797a5a395a095a0758265b064619342539053a5436352b68186514251b0514051a690ba6061505310))).map Grid.toRows)
private def box17479_14_gram37_run0 : Option (Grid 12) := box17479_14_gram37_run0Rows.map Grid.ofRows
private theorem box17479_14_gram37_run0_eq : (box17479_14_gram36_left.bind (run row17479Orientation.signs 32 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543a2437592b3828132b68142514321b690a690ba60956097509250634032402130a0b7b9a7b2a7a09697a5a3959265a6b4b3a4b06461939053a543a24375928132b6814321b690a690ba60b96095606450925063403240b9a797a5a395a095a0758265b064619342539053a5436352b68186514251b0514051a690ba6061505310)) = box17479_14_gram37_run0 := by decide +kernel

private def box17479_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram37_run0.bind (run row17479Orientation.signs 32 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543a2437592b3828132b68142514321b690a690ba60956097509250634032402130a0b7b9a7b2a7a09697a5a3959265a6b4b3a4b06461939053a543a24375928132))).map Grid.toRows)
private def box17479_14_gram37_run32 : Option (Grid 12) := box17479_14_gram37_run32Rows.map Grid.ofRows
private theorem box17479_14_gram37_run32_eq : (box17479_14_gram37_run0.bind (run row17479Orientation.signs 32 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543a2437592b3828132b68142514321b690a690ba60956097509250634032402130a0b7b9a7b2a7a09697a5a3959265a6b4b3a4b06461939053a543a24375928132)) = box17479_14_gram37_run32 := by decide +kernel

private def box17479_14_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram37_run32.bind (run row17479Orientation.signs 32 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543))).map Grid.toRows)
private def box17479_14_gram37_run64 : Option (Grid 12) := box17479_14_gram37_run64Rows.map Grid.ofRows
private theorem box17479_14_gram37_run64_eq : (box17479_14_gram37_run32.bind (run row17479Orientation.signs 32 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543)) = box17479_14_gram37_run64 := by decide +kernel

private def box17479_14_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram37_run64.bind (run row17479Orientation.signs 17 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7))).map Grid.toRows)
private def box17479_14_gram37_run96 : Option (Grid 12) := box17479_14_gram37_run96Rows.map Grid.ofRows
private theorem box17479_14_gram37_run96_eq : (box17479_14_gram37_run64.bind (run row17479Orientation.signs 17 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7)) = box17479_14_gram37_run96 := by decide +kernel

private theorem box17479_14_gram37_run : box17479_14_gram36_left.bind (run row17479Orientation.signs 113 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543a2437592b3828132b68142514321b690a690ba60956097509250634032402130a0b7b9a7b2a7a09697a5a3959265a6b4b3a4b06461939053a543a24375928132b6814321b690a690ba60b96095606450925063403240b9a797a5a395a095a0758265b064619342539053a5436352b68186514251b0514051a690ba6061505310) = box17479_14_gram37_run96 :=
  run_from_eq row17479Orientation.signs 32 81 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543a2437592b3828132b68142514321b690a690ba60956097509250634032402130a0b7b9a7b2a7a09697a5a3959265a6b4b3a4b06461939053a543a24375928132b6814321b690a690ba60b96095606450925063403240b9a797a5a395a095a0758265b064619342539053a5436352b68186514251b0514051a690ba6061505310 box17479_14_gram37_run0_eq (run_from_eq row17479Orientation.signs 32 49 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543a2437592b3828132b68142514321b690a690ba60956097509250634032402130a0b7b9a7b2a7a09697a5a3959265a6b4b3a4b06461939053a543a24375928132 box17479_14_gram37_run32_eq (run_from_eq row17479Orientation.signs 32 17 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543 box17479_14_gram37_run64_eq (box17479_14_gram37_run96_eq)))

def box17479_14_gram37 : Tree 12 := .close 113 0x85a686a5a865a8b4a5b4b54384b2b382b532843242514321a69032402130a0b7b2a7a297b09797a570954285a5b4b3a4b06482b3b953ba43b543a24384b27592b382b532b6814251432132402130b2a7a29797a5a3959265b3a4ba646193ba43a543a2437592b3828132b68142514321b690a690ba60956097509250634032402130a0b7b9a7b2a7a09697a5a3959265a6b4b3a4b06461939053a543a24375928132b6814321b690a690ba60b96095606450925063403240b9a797a5a395a095a0758265b064619342539053a5436352b68186514251b0514051a690ba6061505310
private theorem box17479_14_gram37_checked : box17479_14_gram37.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram37_run (by decide +kernel)

private def box17479_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram36_right.bind (run row17479Orientation.signs 32 0x917397537592978273827182987281529132713287b1825192319860956021307120321097a573a5a39521858065b15498539053a54375928152b581865182519231b5214321735021505310))).map Grid.toRows)
private def box17479_14_gram38_run0 : Option (Grid 12) := box17479_14_gram38_run0Rows.map Grid.ofRows
private theorem box17479_14_gram38_run0_eq : (box17479_14_gram36_right.bind (run row17479Orientation.signs 32 0x917397537592978273827182987281529132713287b1825192319860956021307120321097a573a5a39521858065b15498539053a54375928152b581865182519231b5214321735021505310)) = box17479_14_gram38_run0 := by decide +kernel

private def box17479_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram38_run0.bind (run row17479Orientation.signs 6 0x917397537592978273827182))).map Grid.toRows)
private def box17479_14_gram38_run32 : Option (Grid 12) := box17479_14_gram38_run32Rows.map Grid.ofRows
private theorem box17479_14_gram38_run32_eq : (box17479_14_gram38_run0.bind (run row17479Orientation.signs 6 0x917397537592978273827182)) = box17479_14_gram38_run32 := by decide +kernel

private theorem box17479_14_gram38_run : box17479_14_gram36_right.bind (run row17479Orientation.signs 38 0x917397537592978273827182987281529132713287b1825192319860956021307120321097a573a5a39521858065b15498539053a54375928152b581865182519231b5214321735021505310) = box17479_14_gram38_run32 :=
  run_from_eq row17479Orientation.signs 32 6 0x917397537592978273827182987281529132713287b1825192319860956021307120321097a573a5a39521858065b15498539053a54375928152b581865182519231b5214321735021505310 box17479_14_gram38_run0_eq (box17479_14_gram38_run32_eq)

def box17479_14_gram38 : Tree 12 := .close 38 0x917397537592978273827182987281529132713287b1825192319860956021307120321097a573a5a39521858065b15498539053a54375928152b581865182519231b5214321735021505310
private theorem box17479_14_gram38_checked : box17479_14_gram38.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram38_run (by decide +kernel)

def box17479_14_gram36 : Tree 12 := .split 90 0x97a5a3957095a0759265a54375929560925097a5a395926561939053a5437592975097a595609250915021303210a39592659053a5437592813242514321a69095609750925021306310321097a5a395a0957095a07592659053a5437592425143219560975092502130321097a5a395a095709592659053a54395602130321097a5a395b6858265b15490536352b9428651425143219560946064509250615021303210905360524251b0514051956021505310 1 5 (132438102596631) box17479_14_gram37 box17479_14_gram38
private theorem box17479_14_gram36_checked : box17479_14_gram36.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box17479_14_gram36_run box17479_14_gram36_left_eq box17479_14_gram36_right_eq box17479_14_gram37_checked box17479_14_gram38_checked

def box17479_14_gram34 : Tree 12 := .split 4 0x82658651b0546152 0 5 (106545823936923) box17479_14_gram35 box17479_14_gram36
private theorem box17479_14_gram34_checked : box17479_14_gram34.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram34_run box17479_14_gram34_left_eq box17479_14_gram34_right_eq box17479_14_gram35_checked box17479_14_gram36_checked

private def box17479_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram33_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_14_gram39_run0 : Option (Grid 12) := box17479_14_gram39_run0Rows.map Grid.ofRows
private theorem box17479_14_gram39_run0_eq : (box17479_14_gram33_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_14_gram39_run0 := by decide +kernel

private theorem box17479_14_gram39_run : box17479_14_gram33_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_14_gram39_run0 :=
  box17479_14_gram39_run0_eq

def box17479_14_gram39 : Tree 12 := .close 1 0x2185
private theorem box17479_14_gram39_checked : box17479_14_gram39.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram39_run (by decide +kernel)

def box17479_14_gram33 : Tree 12 := .split 1 0x6052 1 5 (143852734906673) box17479_14_gram34 box17479_14_gram39
private theorem box17479_14_gram33_checked : box17479_14_gram33.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box17479_14_gram33_run box17479_14_gram33_left_eq box17479_14_gram33_right_eq box17479_14_gram34_checked box17479_14_gram39_checked

def box17479_14_gram31 : Tree 12 := .split 10 0x9562923192439143432194606052405150215120 0 5 (91903883928142) box17479_14_gram32 box17479_14_gram33
private theorem box17479_14_gram31_checked : box17479_14_gram31.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram31_run box17479_14_gram31_left_eq box17479_14_gram31_right_eq box17479_14_gram32_checked box17479_14_gram33_checked

private def box17479_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram30_right.bind (run row17479Orientation.signs 8 0x95629231924391439460403143216052))).map Grid.toRows)
private def box17479_14_gram40_run0 : Option (Grid 12) := box17479_14_gram40_run0Rows.map Grid.ofRows
private theorem box17479_14_gram40_run0_eq : (box17479_14_gram30_right.bind (run row17479Orientation.signs 8 0x95629231924391439460403143216052)) = box17479_14_gram40_run0 := by decide +kernel

private theorem box17479_14_gram40_run : box17479_14_gram30_right.bind (run row17479Orientation.signs 8 0x95629231924391439460403143216052) = box17479_14_gram40_run0 :=
  box17479_14_gram40_run0_eq

private def box17479_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram40_run0 0 0 0 5 (151272035906292) false).map Grid.toRows)
private def box17479_14_gram40_left : Option (Grid 12) := box17479_14_gram40_leftRows.map Grid.ofRows
private theorem box17479_14_gram40_left_eq : splitChild? row17479Orientation.signs box17479_14_gram40_run0 0 0 0 5 (151272035906292) false = box17479_14_gram40_left := by decide +kernel

private def box17479_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram40_run0 0 0 0 5 (151272035906292) true).map Grid.toRows)
private def box17479_14_gram40_right : Option (Grid 12) := box17479_14_gram40_rightRows.map Grid.ofRows
private theorem box17479_14_gram40_right_eq : splitChild? row17479Orientation.signs box17479_14_gram40_run0 0 0 0 5 (151272035906292) true = box17479_14_gram40_right := by decide +kernel

private def box17479_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram40_left.bind (run row17479Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17479_14_gram41_run0 : Option (Grid 12) := box17479_14_gram41_run0Rows.map Grid.ofRows
private theorem box17479_14_gram41_run0_eq : (box17479_14_gram40_left.bind (run row17479Orientation.signs 1 0x6052)) = box17479_14_gram41_run0 := by decide +kernel

private theorem box17479_14_gram41_run : box17479_14_gram40_left.bind (run row17479Orientation.signs 1 0x6052) = box17479_14_gram41_run0 :=
  box17479_14_gram41_run0_eq

private def box17479_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram41_run0 0 0 1 5 (147140394008679) false).map Grid.toRows)
private def box17479_14_gram41_left : Option (Grid 12) := box17479_14_gram41_leftRows.map Grid.ofRows
private theorem box17479_14_gram41_left_eq : splitChild? row17479Orientation.signs box17479_14_gram41_run0 0 0 1 5 (147140394008679) false = box17479_14_gram41_left := by decide +kernel

private def box17479_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram41_run0 0 0 1 5 (147140394008679) true).map Grid.toRows)
private def box17479_14_gram41_right : Option (Grid 12) := box17479_14_gram41_rightRows.map Grid.ofRows
private theorem box17479_14_gram41_right_eq : splitChild? row17479Orientation.signs box17479_14_gram41_run0 0 0 1 5 (147140394008679) true = box17479_14_gram41_right := by decide +kernel

private def box17479_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram41_left.bind (run row17479Orientation.signs 4 0x905397a595605310))).map Grid.toRows)
private def box17479_14_gram42_run0 : Option (Grid 12) := box17479_14_gram42_run0Rows.map Grid.ofRows
private theorem box17479_14_gram42_run0_eq : (box17479_14_gram41_left.bind (run row17479Orientation.signs 4 0x905397a595605310)) = box17479_14_gram42_run0 := by decide +kernel

private theorem box17479_14_gram42_run : box17479_14_gram41_left.bind (run row17479Orientation.signs 4 0x905397a595605310) = box17479_14_gram42_run0 :=
  box17479_14_gram42_run0_eq

private def box17479_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram42_run0 0 0 0 5 (136229899925998) false).map Grid.toRows)
private def box17479_14_gram42_left : Option (Grid 12) := box17479_14_gram42_leftRows.map Grid.ofRows
private theorem box17479_14_gram42_left_eq : splitChild? row17479Orientation.signs box17479_14_gram42_run0 0 0 0 5 (136229899925998) false = box17479_14_gram42_left := by decide +kernel

private def box17479_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram42_run0 0 0 0 5 (136229899925998) true).map Grid.toRows)
private def box17479_14_gram42_right : Option (Grid 12) := box17479_14_gram42_rightRows.map Grid.ofRows
private theorem box17479_14_gram42_right_eq : splitChild? row17479Orientation.signs box17479_14_gram42_run0 0 0 0 5 (136229899925998) true = box17479_14_gram42_right := by decide +kernel

private def box17479_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram42_left.bind (run row17479Orientation.signs 32 0xb2a797a5b382ba32b2a77592ba32b2a7a28797a5a895a395a543a24387927592b38287b1b2a797a5a395ba85a8b4b3a481934253a543a24387927592843243219560975092509150a895a395ba8592658265b154845342539053a54397a5a895a395a543432186909560908398604250712086103210a3957095806561939853a25390536352605240519560915021505310))).map Grid.toRows)
private def box17479_14_gram43_run0 : Option (Grid 12) := box17479_14_gram43_run0Rows.map Grid.ofRows
private theorem box17479_14_gram43_run0_eq : (box17479_14_gram42_left.bind (run row17479Orientation.signs 32 0xb2a797a5b382ba32b2a77592ba32b2a7a28797a5a895a395a543a24387927592b38287b1b2a797a5a395ba85a8b4b3a481934253a543a24387927592843243219560975092509150a895a395ba8592658265b154845342539053a54397a5a895a395a543432186909560908398604250712086103210a3957095806561939853a25390536352605240519560915021505310)) = box17479_14_gram43_run0 := by decide +kernel

private def box17479_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram43_run0.bind (run row17479Orientation.signs 32 0xb2a797a5b382ba32b2a77592ba32b2a7a28797a5a895a395a543a24387927592b38287b1b2a797a5a395ba85a8b4b3a481934253a543a24387927592843243219560975092509150a895a395ba8592658265))).map Grid.toRows)
private def box17479_14_gram43_run32 : Option (Grid 12) := box17479_14_gram43_run32Rows.map Grid.ofRows
private theorem box17479_14_gram43_run32_eq : (box17479_14_gram43_run0.bind (run row17479Orientation.signs 32 0xb2a797a5b382ba32b2a77592ba32b2a7a28797a5a895a395a543a24387927592b38287b1b2a797a5a395ba85a8b4b3a481934253a543a24387927592843243219560975092509150a895a395ba8592658265)) = box17479_14_gram43_run32 := by decide +kernel

private def box17479_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram43_run32.bind (run row17479Orientation.signs 9 0xb2a797a5b382ba32b2a77592ba32b2a7a287))).map Grid.toRows)
private def box17479_14_gram43_run64 : Option (Grid 12) := box17479_14_gram43_run64Rows.map Grid.ofRows
private theorem box17479_14_gram43_run64_eq : (box17479_14_gram43_run32.bind (run row17479Orientation.signs 9 0xb2a797a5b382ba32b2a77592ba32b2a7a287)) = box17479_14_gram43_run64 := by decide +kernel

private theorem box17479_14_gram43_run : box17479_14_gram42_left.bind (run row17479Orientation.signs 73 0xb2a797a5b382ba32b2a77592ba32b2a7a28797a5a895a395a543a24387927592b38287b1b2a797a5a395ba85a8b4b3a481934253a543a24387927592843243219560975092509150a895a395ba8592658265b154845342539053a54397a5a895a395a543432186909560908398604250712086103210a3957095806561939853a25390536352605240519560915021505310) = box17479_14_gram43_run64 :=
  run_from_eq row17479Orientation.signs 32 41 0xb2a797a5b382ba32b2a77592ba32b2a7a28797a5a895a395a543a24387927592b38287b1b2a797a5a395ba85a8b4b3a481934253a543a24387927592843243219560975092509150a895a395ba8592658265b154845342539053a54397a5a895a395a543432186909560908398604250712086103210a3957095806561939853a25390536352605240519560915021505310 box17479_14_gram43_run0_eq (run_from_eq row17479Orientation.signs 32 9 0xb2a797a5b382ba32b2a77592ba32b2a7a28797a5a895a395a543a24387927592b38287b1b2a797a5a395ba85a8b4b3a481934253a543a24387927592843243219560975092509150a895a395ba8592658265 box17479_14_gram43_run32_eq (box17479_14_gram43_run64_eq))

private def box17479_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram43_run64 0 0 1 5 (134081932147634) false).map Grid.toRows)
private def box17479_14_gram43_left : Option (Grid 12) := box17479_14_gram43_leftRows.map Grid.ofRows
private theorem box17479_14_gram43_left_eq : splitChild? row17479Orientation.signs box17479_14_gram43_run64 0 0 1 5 (134081932147634) false = box17479_14_gram43_left := by decide +kernel

private def box17479_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram43_run64 0 0 1 5 (134081932147634) true).map Grid.toRows)
private def box17479_14_gram43_right : Option (Grid 12) := box17479_14_gram43_rightRows.map Grid.ofRows
private theorem box17479_14_gram43_right_eq : splitChild? row17479Orientation.signs box17479_14_gram43_run64 0 0 1 5 (134081932147634) true = box17479_14_gram43_right := by decide +kernel

private def box17479_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram43_left.bind (run row17479Orientation.signs 32 0x312032b8b2a7a287a895b3a4ba43a543a2438792b38287b18251923143219860956071203210b2a797a5a3958065b3a48193985391539053a543a2437592ba32b28186514251923143219150615021505310))).map Grid.toRows)
private def box17479_14_gram44_run0 : Option (Grid 12) := box17479_14_gram44_run0Rows.map Grid.ofRows
private theorem box17479_14_gram44_run0_eq : (box17479_14_gram43_left.bind (run row17479Orientation.signs 32 0x312032b8b2a7a287a895b3a4ba43a543a2438792b38287b18251923143219860956071203210b2a797a5a3958065b3a48193985391539053a543a2437592ba32b28186514251923143219150615021505310)) = box17479_14_gram44_run0 := by decide +kernel

private def box17479_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram44_run0.bind (run row17479Orientation.signs 9 0x312032b8b2a7a287a895b3a4ba43a543a243))).map Grid.toRows)
private def box17479_14_gram44_run32 : Option (Grid 12) := box17479_14_gram44_run32Rows.map Grid.ofRows
private theorem box17479_14_gram44_run32_eq : (box17479_14_gram44_run0.bind (run row17479Orientation.signs 9 0x312032b8b2a7a287a895b3a4ba43a543a243)) = box17479_14_gram44_run32 := by decide +kernel

private theorem box17479_14_gram44_run : box17479_14_gram43_left.bind (run row17479Orientation.signs 41 0x312032b8b2a7a287a895b3a4ba43a543a2438792b38287b18251923143219860956071203210b2a797a5a3958065b3a48193985391539053a543a2437592ba32b28186514251923143219150615021505310) = box17479_14_gram44_run32 :=
  run_from_eq row17479Orientation.signs 32 9 0x312032b8b2a7a287a895b3a4ba43a543a2438792b38287b18251923143219860956071203210b2a797a5a3958065b3a48193985391539053a543a2437592ba32b28186514251923143219150615021505310 box17479_14_gram44_run0_eq (box17479_14_gram44_run32_eq)

def box17479_14_gram44 : Tree 12 := .close 41 0x312032b8b2a7a287a895b3a4ba43a543a2438792b38287b18251923143219860956071203210b2a797a5a3958065b3a48193985391539053a543a2437592ba32b28186514251923143219150615021505310
private theorem box17479_14_gram44_checked : box17479_14_gram44.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram44_run (by decide +kernel)

private def box17479_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram43_right.bind (run row17479Orientation.signs 7 0x8251213051203210218581528251))).map Grid.toRows)
private def box17479_14_gram45_run0 : Option (Grid 12) := box17479_14_gram45_run0Rows.map Grid.ofRows
private theorem box17479_14_gram45_run0_eq : (box17479_14_gram43_right.bind (run row17479Orientation.signs 7 0x8251213051203210218581528251)) = box17479_14_gram45_run0 := by decide +kernel

private theorem box17479_14_gram45_run : box17479_14_gram43_right.bind (run row17479Orientation.signs 7 0x8251213051203210218581528251) = box17479_14_gram45_run0 :=
  box17479_14_gram45_run0_eq

def box17479_14_gram45 : Tree 12 := .close 7 0x8251213051203210218581528251
private theorem box17479_14_gram45_checked : box17479_14_gram45.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram45_run (by decide +kernel)

def box17479_14_gram43 : Tree 12 := .split 73 0xb2a797a5b382ba32b2a77592ba32b2a7a28797a5a895a395a543a24387927592b38287b1b2a797a5a395ba85a8b4b3a481934253a543a24387927592843243219560975092509150a895a395ba8592658265b154845342539053a54397a5a895a395a543432186909560908398604250712086103210a3957095806561939853a25390536352605240519560915021505310 1 5 (134081932147634) box17479_14_gram44 box17479_14_gram45
private theorem box17479_14_gram43_checked : box17479_14_gram43.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram43_run box17479_14_gram43_left_eq box17479_14_gram43_right_eq box17479_14_gram44_checked box17479_14_gram45_checked

private def box17479_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram42_right.bind (run row17479Orientation.signs 6 0x906590536052956095305310))).map Grid.toRows)
private def box17479_14_gram46_run0 : Option (Grid 12) := box17479_14_gram46_run0Rows.map Grid.ofRows
private theorem box17479_14_gram46_run0_eq : (box17479_14_gram42_right.bind (run row17479Orientation.signs 6 0x906590536052956095305310)) = box17479_14_gram46_run0 := by decide +kernel

private theorem box17479_14_gram46_run : box17479_14_gram42_right.bind (run row17479Orientation.signs 6 0x906590536052956095305310) = box17479_14_gram46_run0 :=
  box17479_14_gram46_run0_eq

def box17479_14_gram46 : Tree 12 := .close 6 0x906590536052956095305310
private theorem box17479_14_gram46_checked : box17479_14_gram46.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram46_run (by decide +kernel)

def box17479_14_gram42 : Tree 12 := .split 4 0x905397a595605310 0 5 (136229899925998) box17479_14_gram43 box17479_14_gram46
private theorem box17479_14_gram42_checked : box17479_14_gram42.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram42_run box17479_14_gram42_left_eq box17479_14_gram42_right_eq box17479_14_gram43_checked box17479_14_gram46_checked

private def box17479_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram41_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_14_gram47_run0 : Option (Grid 12) := box17479_14_gram47_run0Rows.map Grid.ofRows
private theorem box17479_14_gram47_run0_eq : (box17479_14_gram41_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_14_gram47_run0 := by decide +kernel

private theorem box17479_14_gram47_run : box17479_14_gram41_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_14_gram47_run0 :=
  box17479_14_gram47_run0_eq

def box17479_14_gram47 : Tree 12 := .close 1 0x2185
private theorem box17479_14_gram47_checked : box17479_14_gram47.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram47_run (by decide +kernel)

def box17479_14_gram41 : Tree 12 := .split 1 0x6052 1 5 (147140394008679) box17479_14_gram42 box17479_14_gram47
private theorem box17479_14_gram41_checked : box17479_14_gram41.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram41_run box17479_14_gram41_left_eq box17479_14_gram41_right_eq box17479_14_gram42_checked box17479_14_gram47_checked

private def box17479_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram40_right.bind (run row17479Orientation.signs 3 0x503151305120))).map Grid.toRows)
private def box17479_14_gram48_run0 : Option (Grid 12) := box17479_14_gram48_run0Rows.map Grid.ofRows
private theorem box17479_14_gram48_run0_eq : (box17479_14_gram40_right.bind (run row17479Orientation.signs 3 0x503151305120)) = box17479_14_gram48_run0 := by decide +kernel

private theorem box17479_14_gram48_run : box17479_14_gram40_right.bind (run row17479Orientation.signs 3 0x503151305120) = box17479_14_gram48_run0 :=
  box17479_14_gram48_run0_eq

def box17479_14_gram48 : Tree 12 := .close 3 0x503151305120
private theorem box17479_14_gram48_checked : box17479_14_gram48.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram48_run (by decide +kernel)

def box17479_14_gram40 : Tree 12 := .split 8 0x95629231924391439460403143216052 0 5 (151272035906292) box17479_14_gram41 box17479_14_gram48
private theorem box17479_14_gram40_checked : box17479_14_gram40.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box17479_14_gram40_run box17479_14_gram40_left_eq box17479_14_gram40_right_eq box17479_14_gram41_checked box17479_14_gram48_checked

def box17479_14_gram30 : Tree 12 := .split 11 0x5032425121303210513221303210213032102185b581 0 5 (121187763945704) box17479_14_gram31 box17479_14_gram40
theorem box17479_14_gram30_checked : box17479_14_gram30.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_14_gram30_run box17479_14_gram30_left_eq box17479_14_gram30_right_eq box17479_14_gram31_checked box17479_14_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
