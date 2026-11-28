module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

/-! # Gram checks for row 30373 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_13_gram19_run : box30373_13_gram18_left.bind (run row30373Orientation.signs 0 0x0) = box30373_13_gram18_left :=
  run_from_zero row30373Orientation.signs 0 box30373_13_gram18_left

private def box30373_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram18_left 0 0 0 9 (168650330234646) false).map Grid.toRows)
private def box30373_13_gram19_left : Option (Grid 12) := box30373_13_gram19_leftRows.map Grid.ofRows
private theorem box30373_13_gram19_left_eq : splitChild? row30373Orientation.signs box30373_13_gram18_left 0 0 0 9 (168650330234646) false = box30373_13_gram19_left := by decide +kernel

private def box30373_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram18_left 0 0 0 9 (168650330234646) true).map Grid.toRows)
private def box30373_13_gram19_right : Option (Grid 12) := box30373_13_gram19_rightRows.map Grid.ofRows
private theorem box30373_13_gram19_right_eq : splitChild? row30373Orientation.signs box30373_13_gram18_left 0 0 0 9 (168650330234646) true = box30373_13_gram19_right := by decide +kernel

private theorem box30373_13_gram20_run : box30373_13_gram19_left.bind (run row30373Orientation.signs 0 0x0) = box30373_13_gram19_left :=
  run_from_zero row30373Orientation.signs 0 box30373_13_gram19_left

private def box30373_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram19_left 0 0 0 5 (65264164944215) false).map Grid.toRows)
private def box30373_13_gram20_left : Option (Grid 12) := box30373_13_gram20_leftRows.map Grid.ofRows
private theorem box30373_13_gram20_left_eq : splitChild? row30373Orientation.signs box30373_13_gram19_left 0 0 0 5 (65264164944215) false = box30373_13_gram20_left := by decide +kernel

private def box30373_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram19_left 0 0 0 5 (65264164944215) true).map Grid.toRows)
private def box30373_13_gram20_right : Option (Grid 12) := box30373_13_gram20_rightRows.map Grid.ofRows
private theorem box30373_13_gram20_right_eq : splitChild? row30373Orientation.signs box30373_13_gram19_left 0 0 0 5 (65264164944215) true = box30373_13_gram20_right := by decide +kernel

private def box30373_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram20_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_13_gram21_run0 : Option (Grid 12) := box30373_13_gram21_run0Rows.map Grid.ofRows
private theorem box30373_13_gram21_run0_eq : (box30373_13_gram20_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_13_gram21_run0 := by decide +kernel

private theorem box30373_13_gram21_run : box30373_13_gram20_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_13_gram21_run0 :=
  box30373_13_gram21_run0_eq

def box30373_13_gram21 : Tree 12 := .close 1 0x2150
private theorem box30373_13_gram21_checked : box30373_13_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram21_run (by decide +kernel)

private def box30373_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram20_right.bind (run row30373Orientation.signs 9 0x718082108073705370859853805321509530))).map Grid.toRows)
private def box30373_13_gram22_run0 : Option (Grid 12) := box30373_13_gram22_run0Rows.map Grid.ofRows
private theorem box30373_13_gram22_run0_eq : (box30373_13_gram20_right.bind (run row30373Orientation.signs 9 0x718082108073705370859853805321509530)) = box30373_13_gram22_run0 := by decide +kernel

private theorem box30373_13_gram22_run : box30373_13_gram20_right.bind (run row30373Orientation.signs 9 0x718082108073705370859853805321509530) = box30373_13_gram22_run0 :=
  box30373_13_gram22_run0_eq

private def box30373_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram22_run0 0 0 0 9 (148495502434183) false).map Grid.toRows)
private def box30373_13_gram22_left : Option (Grid 12) := box30373_13_gram22_leftRows.map Grid.ofRows
private theorem box30373_13_gram22_left_eq : splitChild? row30373Orientation.signs box30373_13_gram22_run0 0 0 0 9 (148495502434183) false = box30373_13_gram22_left := by decide +kernel

private def box30373_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram22_run0 0 0 0 9 (148495502434183) true).map Grid.toRows)
private def box30373_13_gram22_right : Option (Grid 12) := box30373_13_gram22_rightRows.map Grid.ofRows
private theorem box30373_13_gram22_right_eq : splitChild? row30373Orientation.signs box30373_13_gram22_run0 0 0 0 9 (148495502434183) true = box30373_13_gram22_right := by decide +kernel

private def box30373_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram22_left.bind (run row30373Orientation.signs 5 0xb1979150918098709530))).map Grid.toRows)
private def box30373_13_gram23_run0 : Option (Grid 12) := box30373_13_gram23_run0Rows.map Grid.ofRows
private theorem box30373_13_gram23_run0_eq : (box30373_13_gram22_left.bind (run row30373Orientation.signs 5 0xb1979150918098709530)) = box30373_13_gram23_run0 := by decide +kernel

private theorem box30373_13_gram23_run : box30373_13_gram22_left.bind (run row30373Orientation.signs 5 0xb1979150918098709530) = box30373_13_gram23_run0 :=
  box30373_13_gram23_run0_eq

private def box30373_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram23_run0 0 0 0 5 (84055101365159) false).map Grid.toRows)
private def box30373_13_gram23_left : Option (Grid 12) := box30373_13_gram23_leftRows.map Grid.ofRows
private theorem box30373_13_gram23_left_eq : splitChild? row30373Orientation.signs box30373_13_gram23_run0 0 0 0 5 (84055101365159) false = box30373_13_gram23_left := by decide +kernel

private def box30373_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram23_run0 0 0 0 5 (84055101365159) true).map Grid.toRows)
private def box30373_13_gram23_right : Option (Grid 12) := box30373_13_gram23_rightRows.map Grid.ofRows
private theorem box30373_13_gram23_right_eq : splitChild? row30373Orientation.signs box30373_13_gram23_run0 0 0 0 5 (84055101365159) true = box30373_13_gram23_right := by decide +kernel

private def box30373_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram23_left.bind (run row30373Orientation.signs 8 0x31203275315072307053319091509530))).map Grid.toRows)
private def box30373_13_gram24_run0 : Option (Grid 12) := box30373_13_gram24_run0Rows.map Grid.ofRows
private theorem box30373_13_gram24_run0_eq : (box30373_13_gram23_left.bind (run row30373Orientation.signs 8 0x31203275315072307053319091509530)) = box30373_13_gram24_run0 := by decide +kernel

private theorem box30373_13_gram24_run : box30373_13_gram23_left.bind (run row30373Orientation.signs 8 0x31203275315072307053319091509530) = box30373_13_gram24_run0 :=
  box30373_13_gram24_run0_eq

def box30373_13_gram24 : Tree 12 := .close 8 0x31203275315072307053319091509530
private theorem box30373_13_gram24_checked : box30373_13_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram24_run (by decide +kernel)

private def box30373_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram23_right.bind (run row30373Orientation.signs 21 0x728582536372953292303210a08140515490815031508410807398537053405154903190915021509530))).map Grid.toRows)
private def box30373_13_gram25_run0 : Option (Grid 12) := box30373_13_gram25_run0Rows.map Grid.ofRows
private theorem box30373_13_gram25_run0_eq : (box30373_13_gram23_right.bind (run row30373Orientation.signs 21 0x728582536372953292303210a08140515490815031508410807398537053405154903190915021509530)) = box30373_13_gram25_run0 := by decide +kernel

private theorem box30373_13_gram25_run : box30373_13_gram23_right.bind (run row30373Orientation.signs 21 0x728582536372953292303210a08140515490815031508410807398537053405154903190915021509530) = box30373_13_gram25_run0 :=
  box30373_13_gram25_run0_eq

private def box30373_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram25_run0 0 0 0 9 (138418088533951) false).map Grid.toRows)
private def box30373_13_gram25_left : Option (Grid 12) := box30373_13_gram25_leftRows.map Grid.ofRows
private theorem box30373_13_gram25_left_eq : splitChild? row30373Orientation.signs box30373_13_gram25_run0 0 0 0 9 (138418088533951) false = box30373_13_gram25_left := by decide +kernel

private def box30373_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram25_run0 0 0 0 9 (138418088533951) true).map Grid.toRows)
private def box30373_13_gram25_right : Option (Grid 12) := box30373_13_gram25_rightRows.map Grid.ofRows
private theorem box30373_13_gram25_right_eq : splitChild? row30373Orientation.signs box30373_13_gram25_run0 0 0 0 9 (138418088533951) true = box30373_13_gram25_right := by decide +kernel

private def box30373_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram25_left.bind (run row30373Orientation.signs 32 0xa2b6a983a372a072ba80a2b663956582a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6ba80b780b097a08486b284904390b780b297b097978398539532405154909230))).map Grid.toRows)
private def box30373_13_gram26_run0 : Option (Grid 12) := box30373_13_gram26_run0Rows.map Grid.ofRows
private theorem box30373_13_gram26_run0_eq : (box30373_13_gram25_left.bind (run row30373Orientation.signs 32 0xa2b6a983a372a072ba80a2b663956582a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6ba80b780b097a08486b284904390b780b297b097978398539532405154909230)) = box30373_13_gram26_run0 := by decide +kernel

private def box30373_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram26_run0.bind (run row30373Orientation.signs 23 0xa2b6a983a372a072ba80a2b663956582a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780))).map Grid.toRows)
private def box30373_13_gram26_run32 : Option (Grid 12) := box30373_13_gram26_run32Rows.map Grid.ofRows
private theorem box30373_13_gram26_run32_eq : (box30373_13_gram26_run0.bind (run row30373Orientation.signs 23 0xa2b6a983a372a072ba80a2b663956582a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780)) = box30373_13_gram26_run32 := by decide +kernel

private theorem box30373_13_gram26_run : box30373_13_gram25_left.bind (run row30373Orientation.signs 55 0xa2b6a983a372a072ba80a2b663956582a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6ba80b780b097a08486b284904390b780b297b097978398539532405154909230) = box30373_13_gram26_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0xa2b6a983a372a072ba80a2b663956582a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6ba80b780b097a08486b284904390b780b297b097978398539532405154909230 box30373_13_gram26_run0_eq (box30373_13_gram26_run32_eq)

private def box30373_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram26_run32 0 0 0 5 (93450569575631) false).map Grid.toRows)
private def box30373_13_gram26_left : Option (Grid 12) := box30373_13_gram26_leftRows.map Grid.ofRows
private theorem box30373_13_gram26_left_eq : splitChild? row30373Orientation.signs box30373_13_gram26_run32 0 0 0 5 (93450569575631) false = box30373_13_gram26_left := by decide +kernel

private def box30373_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram26_run32 0 0 0 5 (93450569575631) true).map Grid.toRows)
private def box30373_13_gram26_right : Option (Grid 12) := box30373_13_gram26_rightRows.map Grid.ofRows
private theorem box30373_13_gram26_right_eq : splitChild? row30373Orientation.signs box30373_13_gram26_run32 0 0 0 5 (93450569575631) true = box30373_13_gram26_right := by decide +kernel

private def box30373_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram26_left.bind (run row30373Orientation.signs 32 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231b780b580b1809230713031203210b398b397b297b097a2b663b56395a19497839853a972a9429732953265324231ba80b780b5807180965081509230913021303120b398b397b097a2b663b560b56395b3857285a08497838073985384539253825370534392b372a0726532405142315490ba80b58092503250315021509530))).map Grid.toRows)
private def box30373_13_gram27_run0 : Option (Grid 12) := box30373_13_gram27_run0Rows.map Grid.ofRows
private theorem box30373_13_gram27_run0_eq : (box30373_13_gram26_left.bind (run row30373Orientation.signs 32 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231b780b580b1809230713031203210b398b397b297b097a2b663b56395a19497839853a972a9429732953265324231ba80b780b5807180965081509230913021303120b398b397b097a2b663b560b56395b3857285a08497838073985384539253825370534392b372a0726532405142315490ba80b58092503250315021509530)) = box30373_13_gram27_run0 := by decide +kernel

private def box30373_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram27_run0.bind (run row30373Orientation.signs 32 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231b780b580b1809230713031203210b398b397b297b097a2b663b56395a19497839853a972a9429732953265324231ba80b780b580718096508150923091302130))).map Grid.toRows)
private def box30373_13_gram27_run32 : Option (Grid 12) := box30373_13_gram27_run32Rows.map Grid.ofRows
private theorem box30373_13_gram27_run32_eq : (box30373_13_gram27_run0.bind (run row30373Orientation.signs 32 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231b780b580b1809230713031203210b398b397b297b097a2b663b56395a19497839853a972a9429732953265324231ba80b780b580718096508150923091302130)) = box30373_13_gram27_run32 := by decide +kernel

private def box30373_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram27_run32.bind (run row30373Orientation.signs 32 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231))).map Grid.toRows)
private def box30373_13_gram27_run64 : Option (Grid 12) := box30373_13_gram27_run64Rows.map Grid.ofRows
private theorem box30373_13_gram27_run64_eq : (box30373_13_gram27_run32.bind (run row30373Orientation.signs 32 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231)) = box30373_13_gram27_run64 := by decide +kernel

private def box30373_13_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram27_run64.bind (run row30373Orientation.signs 1 0xba63))).map Grid.toRows)
private def box30373_13_gram27_run96 : Option (Grid 12) := box30373_13_gram27_run96Rows.map Grid.ofRows
private theorem box30373_13_gram27_run96_eq : (box30373_13_gram27_run64.bind (run row30373Orientation.signs 1 0xba63)) = box30373_13_gram27_run96 := by decide +kernel

private theorem box30373_13_gram27_run : box30373_13_gram26_left.bind (run row30373Orientation.signs 97 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231b780b580b1809230713031203210b398b397b297b097a2b663b56395a19497839853a972a9429732953265324231ba80b780b5807180965081509230913021303120b398b397b097a2b663b560b56395b3857285a08497838073985384539253825370534392b372a0726532405142315490ba80b58092503250315021509530) = box30373_13_gram27_run96 :=
  run_from_eq row30373Orientation.signs 32 65 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231b780b580b1809230713031203210b398b397b297b097a2b663b56395a19497839853a972a9429732953265324231ba80b780b5807180965081509230913021303120b398b397b097a2b663b560b56395b3857285a08497838073985384539253825370534392b372a0726532405142315490ba80b58092503250315021509530 box30373_13_gram27_run0_eq (run_from_eq row30373Orientation.signs 32 33 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231b780b580b1809230713031203210b398b397b297b097a2b663b56395a19497839853a972a9429732953265324231ba80b780b580718096508150923091302130 box30373_13_gram27_run32_eq (run_from_eq row30373Orientation.signs 32 1 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231 box30373_13_gram27_run64_eq (box30373_13_gram27_run96_eq)))

def box30373_13_gram27 : Tree 12 := .close 97 0xba63b3a263a2ba72a372ba62a36263a1a271b780635061203210b398b297b097a2b663b560b57285a194978398538253a972a372ba62a94295326532ba71a2714231b780b580b1809230713031203210b398b397b297b097a2b663b56395a19497839853a972a9429732953265324231ba80b780b5807180965081509230913021303120b398b397b097a2b663b560b56395b3857285a08497838073985384539253825370534392b372a0726532405142315490ba80b58092503250315021509530
private theorem box30373_13_gram27_checked : box30373_13_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram27_run (by decide +kernel)

private def box30373_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram26_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b780b180b297b097a2b6a194a972ba71b780b180718081509130b097a2b67285a1949783985392538253715380537053a972a9424231ba80925032509150315021509530))).map Grid.toRows)
private def box30373_13_gram28_run0 : Option (Grid 12) := box30373_13_gram28_run0Rows.map Grid.ofRows
private theorem box30373_13_gram28_run0_eq : (box30373_13_gram26_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b780b180b297b097a2b6a194a972ba71b780b180718081509130b097a2b67285a1949783985392538253715380537053a972a9424231ba80925032509150315021509530)) = box30373_13_gram28_run0 := by decide +kernel

private def box30373_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram28_run0.bind (run row30373Orientation.signs 12 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b780b180))).map Grid.toRows)
private def box30373_13_gram28_run32 : Option (Grid 12) := box30373_13_gram28_run32Rows.map Grid.ofRows
private theorem box30373_13_gram28_run32_eq : (box30373_13_gram28_run0.bind (run row30373Orientation.signs 12 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b780b180)) = box30373_13_gram28_run32 := by decide +kernel

private theorem box30373_13_gram28_run : box30373_13_gram26_right.bind (run row30373Orientation.signs 44 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b780b180b297b097a2b6a194a972ba71b780b180718081509130b097a2b67285a1949783985392538253715380537053a972a9424231ba80925032509150315021509530) = box30373_13_gram28_run32 :=
  run_from_eq row30373Orientation.signs 32 12 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b780b180b297b097a2b6a194a972ba71b780b180718081509130b097a2b67285a1949783985392538253715380537053a972a9424231ba80925032509150315021509530 box30373_13_gram28_run0_eq (box30373_13_gram28_run32_eq)

def box30373_13_gram28 : Tree 12 := .close 44 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b780b180b297b097a2b6a194a972ba71b780b180718081509130b097a2b67285a1949783985392538253715380537053a972a9424231ba80925032509150315021509530
private theorem box30373_13_gram28_checked : box30373_13_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram28_run (by decide +kernel)

def box30373_13_gram26 : Tree 12 := .split 55 0xa2b6a983a372a072ba80a2b663956582a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6ba80b780b097a08486b284904390b780b297b097978398539532405154909230 0 5 (93450569575631) box30373_13_gram27 box30373_13_gram28
private theorem box30373_13_gram26_checked : box30373_13_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram26_run box30373_13_gram26_left_eq box30373_13_gram26_right_eq box30373_13_gram27_checked box30373_13_gram28_checked

private def box30373_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram25_right.bind (run row30373Orientation.signs 32 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b7807180b097a2b67285a08480939783985382539532a0818490ba80b780815092303210b297b097a0848093978398539253405184905490319095309130))).map Grid.toRows)
private def box30373_13_gram29_run0 : Option (Grid 12) := box30373_13_gram29_run0Rows.map Grid.ofRows
private theorem box30373_13_gram29_run0_eq : (box30373_13_gram25_right.bind (run row30373Orientation.signs 32 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b7807180b097a2b67285a08480939783985382539532a0818490ba80b780815092303210b297b097a0848093978398539253405184905490319095309130)) = box30373_13_gram29_run0 := by decide +kernel

private def box30373_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram29_run0.bind (run row30373Orientation.signs 32 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072))).map Grid.toRows)
private def box30373_13_gram29_run32 : Option (Grid 12) := box30373_13_gram29_run32Rows.map Grid.ofRows
private theorem box30373_13_gram29_run32_eq : (box30373_13_gram29_run0.bind (run row30373Orientation.signs 32 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072)) = box30373_13_gram29_run32 := by decide +kernel

private def box30373_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram29_run32.bind (run row30373Orientation.signs 32 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983))).map Grid.toRows)
private def box30373_13_gram29_run64 : Option (Grid 12) := box30373_13_gram29_run64Rows.map Grid.ofRows
private theorem box30373_13_gram29_run64_eq : (box30373_13_gram29_run32.bind (run row30373Orientation.signs 32 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983)) = box30373_13_gram29_run64 := by decide +kernel

private def box30373_13_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram29_run64.bind (run row30373Orientation.signs 13 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62))).map Grid.toRows)
private def box30373_13_gram29_run96 : Option (Grid 12) := box30373_13_gram29_run96Rows.map Grid.ofRows
private theorem box30373_13_gram29_run96_eq : (box30373_13_gram29_run64.bind (run row30373Orientation.signs 13 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62)) = box30373_13_gram29_run96 := by decide +kernel

private theorem box30373_13_gram29_run : box30373_13_gram25_right.bind (run row30373Orientation.signs 109 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b7807180b097a2b67285a08480939783985382539532a0818490ba80b780815092303210b297b097a0848093978398539253405184905490319095309130) = box30373_13_gram29_run96 :=
  run_from_eq row30373Orientation.signs 32 77 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b7807180b097a2b67285a08480939783985382539532a0818490ba80b780815092303210b297b097a0848093978398539253405184905490319095309130 box30373_13_gram29_run0_eq (run_from_eq row30373Orientation.signs 32 45 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072 box30373_13_gram29_run32_eq (run_from_eq row30373Orientation.signs 32 13 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983 box30373_13_gram29_run64_eq (box30373_13_gram29_run96_eq)))

def box30373_13_gram29 : Tree 12 := .close 109 0x91a4a972a172a2719230321021a7a2b6b2a6a19471a2a972ba62ba80a980a870a270a2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970a870a2b6a194a972a072a081ba80b780a970a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b7807180b097a2b67285a08480939783985382539532a0818490ba80b780815092303210b297b097a0848093978398539253405184905490319095309130
private theorem box30373_13_gram29_checked : box30373_13_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram29_run (by decide +kernel)

def box30373_13_gram25 : Tree 12 := .split 21 0x728582536372953292303210a08140515490815031508410807398537053405154903190915021509530 0 9 (138418088533951) box30373_13_gram26 box30373_13_gram29
private theorem box30373_13_gram25_checked : box30373_13_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram25_run box30373_13_gram25_left_eq box30373_13_gram25_right_eq box30373_13_gram26_checked box30373_13_gram29_checked

def box30373_13_gram23 : Tree 12 := .split 5 0xb1979150918098709530 0 5 (84055101365159) box30373_13_gram24 box30373_13_gram25
private theorem box30373_13_gram23_checked : box30373_13_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram23_run box30373_13_gram23_left_eq box30373_13_gram23_right_eq box30373_13_gram24_checked box30373_13_gram25_checked

private def box30373_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram22_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210))).map Grid.toRows)
private def box30373_13_gram30_run0 : Option (Grid 12) := box30373_13_gram30_run0Rows.map Grid.ofRows
private theorem box30373_13_gram30_run0_eq : (box30373_13_gram22_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210)) = box30373_13_gram30_run0 := by decide +kernel

private theorem box30373_13_gram30_run : box30373_13_gram22_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210) = box30373_13_gram30_run0 :=
  box30373_13_gram30_run0_eq

private def box30373_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram30_run0 0 0 0 5 (84055101365159) false).map Grid.toRows)
private def box30373_13_gram30_left : Option (Grid 12) := box30373_13_gram30_leftRows.map Grid.ofRows
private theorem box30373_13_gram30_left_eq : splitChild? row30373Orientation.signs box30373_13_gram30_run0 0 0 0 5 (84055101365159) false = box30373_13_gram30_left := by decide +kernel

private def box30373_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram30_run0 0 0 0 5 (84055101365159) true).map Grid.toRows)
private def box30373_13_gram30_right : Option (Grid 12) := box30373_13_gram30_rightRows.map Grid.ofRows
private theorem box30373_13_gram30_right_eq : splitChild? row30373Orientation.signs box30373_13_gram30_run0 0 0 0 5 (84055101365159) true = box30373_13_gram30_right := by decide +kernel

private def box30373_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram30_left.bind (run row30373Orientation.signs 8 0x31203275315072307053319091509530))).map Grid.toRows)
private def box30373_13_gram31_run0 : Option (Grid 12) := box30373_13_gram31_run0Rows.map Grid.ofRows
private theorem box30373_13_gram31_run0_eq : (box30373_13_gram30_left.bind (run row30373Orientation.signs 8 0x31203275315072307053319091509530)) = box30373_13_gram31_run0 := by decide +kernel

private theorem box30373_13_gram31_run : box30373_13_gram30_left.bind (run row30373Orientation.signs 8 0x31203275315072307053319091509530) = box30373_13_gram31_run0 :=
  box30373_13_gram31_run0_eq

def box30373_13_gram31 : Tree 12 := .close 8 0x31203275315072307053319091509530
private theorem box30373_13_gram31_checked : box30373_13_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram31_run (by decide +kernel)

private def box30373_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram30_right.bind (run row30373Orientation.signs 29 0x8450b097a0818490b7808150b0978093978398534392951092107285409191303210315092538253705342515490319032808250915021509530))).map Grid.toRows)
private def box30373_13_gram32_run0 : Option (Grid 12) := box30373_13_gram32_run0Rows.map Grid.ofRows
private theorem box30373_13_gram32_run0_eq : (box30373_13_gram30_right.bind (run row30373Orientation.signs 29 0x8450b097a0818490b7808150b0978093978398534392951092107285409191303210315092538253705342515490319032808250915021509530)) = box30373_13_gram32_run0 := by decide +kernel

private theorem box30373_13_gram32_run : box30373_13_gram30_right.bind (run row30373Orientation.signs 29 0x8450b097a0818490b7808150b0978093978398534392951092107285409191303210315092538253705342515490319032808250915021509530) = box30373_13_gram32_run0 :=
  box30373_13_gram32_run0_eq

private def box30373_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram32_run0 0 0 0 9 (158572916334414) false).map Grid.toRows)
private def box30373_13_gram32_left : Option (Grid 12) := box30373_13_gram32_leftRows.map Grid.ofRows
private theorem box30373_13_gram32_left_eq : splitChild? row30373Orientation.signs box30373_13_gram32_run0 0 0 0 9 (158572916334414) false = box30373_13_gram32_left := by decide +kernel

private def box30373_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram32_run0 0 0 0 9 (158572916334414) true).map Grid.toRows)
private def box30373_13_gram32_right : Option (Grid 12) := box30373_13_gram32_rightRows.map Grid.ofRows
private theorem box30373_13_gram32_right_eq : splitChild? row30373Orientation.signs box30373_13_gram32_run0 0 0 0 9 (158572916334414) true = box30373_13_gram32_right := by decide +kernel

private def box30373_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram32_left.bind (run row30373Orientation.signs 32 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942a081ba80b78042a7b097a2b6a194a9837492a972a372a072ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150923095103210b297b097a0848093978398539253425140514231849054903190b7809530923091309510))).map Grid.toRows)
private def box30373_13_gram33_run0 : Option (Grid 12) := box30373_13_gram33_run0Rows.map Grid.ofRows
private theorem box30373_13_gram33_run0_eq : (box30373_13_gram32_left.bind (run row30373Orientation.signs 32 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942a081ba80b78042a7b097a2b6a194a9837492a972a372a072ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150923095103210b297b097a0848093978398539253425140514231849054903190b7809530923091309510)) = box30373_13_gram33_run0 := by decide +kernel

private def box30373_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram33_run0.bind (run row30373Orientation.signs 32 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942a081ba80b78042a7b097a2b6a194a9837492a972a372a072ba80b78071808150b097a2b6))).map Grid.toRows)
private def box30373_13_gram33_run32 : Option (Grid 12) := box30373_13_gram33_run32Rows.map Grid.ofRows
private theorem box30373_13_gram33_run32_eq : (box30373_13_gram33_run0.bind (run row30373Orientation.signs 32 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942a081ba80b78042a7b097a2b6a194a9837492a972a372a072ba80b78071808150b097a2b6)) = box30373_13_gram33_run32 := by decide +kernel

private def box30373_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram33_run32.bind (run row30373Orientation.signs 32 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a194))).map Grid.toRows)
private def box30373_13_gram33_run64 : Option (Grid 12) := box30373_13_gram33_run64Rows.map Grid.ofRows
private theorem box30373_13_gram33_run64_eq : (box30373_13_gram33_run32.bind (run row30373Orientation.signs 32 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a194)) = box30373_13_gram33_run64 := by decide +kernel

private def box30373_13_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram33_run64.bind (run row30373Orientation.signs 10 0xa072a042a271405142315421a1203120321042a7))).map Grid.toRows)
private def box30373_13_gram33_run96 : Option (Grid 12) := box30373_13_gram33_run96Rows.map Grid.ofRows
private theorem box30373_13_gram33_run96_eq : (box30373_13_gram33_run64.bind (run row30373Orientation.signs 10 0xa072a042a271405142315421a1203120321042a7)) = box30373_13_gram33_run96 := by decide +kernel

private theorem box30373_13_gram33_run : box30373_13_gram32_left.bind (run row30373Orientation.signs 106 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942a081ba80b78042a7b097a2b6a194a9837492a972a372a072ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150923095103210b297b097a0848093978398539253425140514231849054903190b7809530923091309510) = box30373_13_gram33_run96 :=
  run_from_eq row30373Orientation.signs 32 74 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942a081ba80b78042a7b097a2b6a194a9837492a972a372a072ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150923095103210b297b097a0848093978398539253425140514231849054903190b7809530923091309510 box30373_13_gram33_run0_eq (run_from_eq row30373Orientation.signs 32 42 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942a081ba80b78042a7b097a2b6a194a9837492a972a372a072ba80b78071808150b097a2b6 box30373_13_gram33_run32_eq (run_from_eq row30373Orientation.signs 32 10 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a194 box30373_13_gram33_run64_eq (box30373_13_gram33_run96_eq)))

def box30373_13_gram33 : Tree 12 := .close 106 0xa072a042a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a072ba62a942a081a271ba80a180a87042a7b297b097a2b6a1947492a972a072a942a081ba80b780a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942a081ba80b78042a7b097a2b6a194a9837492a972a372a072ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150923095103210b297b097a0848093978398539253425140514231849054903190b7809530923091309510
private theorem box30373_13_gram33_checked : box30373_13_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram33_run (by decide +kernel)

private def box30373_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram32_right.bind (run row30373Orientation.signs 32 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942ba80b78042a7b097a2b6a0847492a972a07284318490ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150951092103210b297b097a084849380939783985392534392409142514231849054903190b78092509530913095109210))).map Grid.toRows)
private def box30373_13_gram34_run0 : Option (Grid 12) := box30373_13_gram34_run0Rows.map Grid.ofRows
private theorem box30373_13_gram34_run0_eq : (box30373_13_gram32_right.bind (run row30373Orientation.signs 32 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942ba80b78042a7b097a2b6a0847492a972a07284318490ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150951092103210b297b097a084849380939783985392534392409142514231849054903190b78092509530913095109210)) = box30373_13_gram34_run0 := by decide +kernel

private def box30373_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram34_run0.bind (run row30373Orientation.signs 32 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942ba80b78042a7b097a2b6a0847492a972a07284318490ba80b78071808150b097a2b67285a0848093))).map Grid.toRows)
private def box30373_13_gram34_run32 : Option (Grid 12) := box30373_13_gram34_run32Rows.map Grid.ofRows
private theorem box30373_13_gram34_run32_eq : (box30373_13_gram34_run0.bind (run row30373Orientation.signs 32 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942ba80b78042a7b097a2b6a0847492a972a07284318490ba80b78071808150b097a2b67285a0848093)) = box30373_13_gram34_run32 := by decide +kernel

private def box30373_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram34_run32.bind (run row30373Orientation.signs 29 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972))).map Grid.toRows)
private def box30373_13_gram34_run64 : Option (Grid 12) := box30373_13_gram34_run64Rows.map Grid.ofRows
private theorem box30373_13_gram34_run64_eq : (box30373_13_gram34_run32.bind (run row30373Orientation.signs 29 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972)) = box30373_13_gram34_run64 := by decide +kernel

private theorem box30373_13_gram34_run : box30373_13_gram32_right.bind (run row30373Orientation.signs 93 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942ba80b78042a7b097a2b6a0847492a972a07284318490ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150951092103210b297b097a084849380939783985392534392409142514231849054903190b78092509530913095109210) = box30373_13_gram34_run64 :=
  run_from_eq row30373Orientation.signs 32 61 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942ba80b78042a7b097a2b6a0847492a972a07284318490ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150951092103210b297b097a084849380939783985392534392409142514231849054903190b78092509530913095109210 box30373_13_gram34_run0_eq (run_from_eq row30373Orientation.signs 32 29 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942ba80b78042a7b097a2b6a0847492a972a07284318490ba80b78071808150b097a2b67285a0848093 box30373_13_gram34_run32_eq (box30373_13_gram34_run64_eq))

def box30373_13_gram34 : Tree 12 := .close 93 0x904343a24392a372a3424051a23154215420321042a721a7a2b6b2a6a19471a27492a972a372a942a271ba80a87042a7b097a2b6a1947492a972a072a942a081ba80b78042a7b097a2b6a194a972a072a942ba80b78042a7b097a2b6a0847492a972a07284318490ba80b78071808150b097a2b67285a0848093978398538253a0818490ba80b7808150951092103210b297b097a084849380939783985392534392409142514231849054903190b78092509530913095109210
private theorem box30373_13_gram34_checked : box30373_13_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram34_run (by decide +kernel)

def box30373_13_gram32 : Tree 12 := .split 29 0x8450b097a0818490b7808150b0978093978398534392951092107285409191303210315092538253705342515490319032808250915021509530 0 9 (158572916334414) box30373_13_gram33 box30373_13_gram34
private theorem box30373_13_gram32_checked : box30373_13_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram32_run box30373_13_gram32_left_eq box30373_13_gram32_right_eq box30373_13_gram33_checked box30373_13_gram34_checked

def box30373_13_gram30 : Tree 12 := .split 7 0x9180985391729870925095309210 0 5 (84055101365159) box30373_13_gram31 box30373_13_gram32
private theorem box30373_13_gram30_checked : box30373_13_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram30_run box30373_13_gram30_left_eq box30373_13_gram30_right_eq box30373_13_gram31_checked box30373_13_gram32_checked

def box30373_13_gram22 : Tree 12 := .split 9 0x718082108073705370859853805321509530 0 9 (148495502434183) box30373_13_gram23 box30373_13_gram30
private theorem box30373_13_gram22_checked : box30373_13_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram22_run box30373_13_gram22_left_eq box30373_13_gram22_right_eq box30373_13_gram23_checked box30373_13_gram30_checked

def box30373_13_gram20 : Tree 12 := .split 0 0x0 0 5 (65264164944215) box30373_13_gram21 box30373_13_gram22
private theorem box30373_13_gram20_checked : box30373_13_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram20_run box30373_13_gram20_left_eq box30373_13_gram20_right_eq box30373_13_gram21_checked box30373_13_gram22_checked

private theorem box30373_13_gram35_run : box30373_13_gram19_right.bind (run row30373Orientation.signs 0 0x0) = box30373_13_gram19_right :=
  run_from_zero row30373Orientation.signs 0 box30373_13_gram19_right

private def box30373_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram19_right 0 0 0 5 (65264164944215) false).map Grid.toRows)
private def box30373_13_gram35_left : Option (Grid 12) := box30373_13_gram35_leftRows.map Grid.ofRows
private theorem box30373_13_gram35_left_eq : splitChild? row30373Orientation.signs box30373_13_gram19_right 0 0 0 5 (65264164944215) false = box30373_13_gram35_left := by decide +kernel

private def box30373_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram19_right 0 0 0 5 (65264164944215) true).map Grid.toRows)
private def box30373_13_gram35_right : Option (Grid 12) := box30373_13_gram35_rightRows.map Grid.ofRows
private theorem box30373_13_gram35_right_eq : splitChild? row30373Orientation.signs box30373_13_gram19_right 0 0 0 5 (65264164944215) true = box30373_13_gram35_right := by decide +kernel

private def box30373_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram35_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_13_gram36_run0 : Option (Grid 12) := box30373_13_gram36_run0Rows.map Grid.ofRows
private theorem box30373_13_gram36_run0_eq : (box30373_13_gram35_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_13_gram36_run0 := by decide +kernel

private theorem box30373_13_gram36_run : box30373_13_gram35_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_13_gram36_run0 :=
  box30373_13_gram36_run0_eq

def box30373_13_gram36 : Tree 12 := .close 1 0x2150
private theorem box30373_13_gram36_checked : box30373_13_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram36_run (by decide +kernel)

private def box30373_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram35_right.bind (run row30373Orientation.signs 15 0x917271809230728532858073825370533270821070858053925021509530))).map Grid.toRows)
private def box30373_13_gram37_run0 : Option (Grid 12) := box30373_13_gram37_run0Rows.map Grid.ofRows
private theorem box30373_13_gram37_run0_eq : (box30373_13_gram35_right.bind (run row30373Orientation.signs 15 0x917271809230728532858073825370533270821070858053925021509530)) = box30373_13_gram37_run0 := by decide +kernel

private theorem box30373_13_gram37_run : box30373_13_gram35_right.bind (run row30373Orientation.signs 15 0x917271809230728532858073825370533270821070858053925021509530) = box30373_13_gram37_run0 :=
  box30373_13_gram37_run0_eq

private def box30373_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram37_run0 0 0 0 9 (188805158035109) false).map Grid.toRows)
private def box30373_13_gram37_left : Option (Grid 12) := box30373_13_gram37_leftRows.map Grid.ofRows
private theorem box30373_13_gram37_left_eq : splitChild? row30373Orientation.signs box30373_13_gram37_run0 0 0 0 9 (188805158035109) false = box30373_13_gram37_left := by decide +kernel

private def box30373_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram37_run0 0 0 0 9 (188805158035109) true).map Grid.toRows)
private def box30373_13_gram37_right : Option (Grid 12) := box30373_13_gram37_rightRows.map Grid.ofRows
private theorem box30373_13_gram37_right_eq : splitChild? row30373Orientation.signs box30373_13_gram37_run0 0 0 0 9 (188805158035109) true = box30373_13_gram37_right := by decide +kernel

private def box30373_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram37_left.bind (run row30373Orientation.signs 5 0x91809853915295109210))).map Grid.toRows)
private def box30373_13_gram38_run0 : Option (Grid 12) := box30373_13_gram38_run0Rows.map Grid.ofRows
private theorem box30373_13_gram38_run0_eq : (box30373_13_gram37_left.bind (run row30373Orientation.signs 5 0x91809853915295109210)) = box30373_13_gram38_run0 := by decide +kernel

private theorem box30373_13_gram38_run : box30373_13_gram37_left.bind (run row30373Orientation.signs 5 0x91809853915295109210) = box30373_13_gram38_run0 :=
  box30373_13_gram38_run0_eq

private def box30373_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram38_run0 0 0 0 5 (84055101365159) false).map Grid.toRows)
private def box30373_13_gram38_left : Option (Grid 12) := box30373_13_gram38_leftRows.map Grid.ofRows
private theorem box30373_13_gram38_left_eq : splitChild? row30373Orientation.signs box30373_13_gram38_run0 0 0 0 5 (84055101365159) false = box30373_13_gram38_left := by decide +kernel

private def box30373_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram38_run0 0 0 0 5 (84055101365159) true).map Grid.toRows)
private def box30373_13_gram38_right : Option (Grid 12) := box30373_13_gram38_rightRows.map Grid.ofRows
private theorem box30373_13_gram38_right_eq : splitChild? row30373Orientation.signs box30373_13_gram38_run0 0 0 0 5 (84055101365159) true = box30373_13_gram38_right := by decide +kernel

private def box30373_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram38_left.bind (run row30373Orientation.signs 3 0x905191509530))).map Grid.toRows)
private def box30373_13_gram39_run0 : Option (Grid 12) := box30373_13_gram39_run0Rows.map Grid.ofRows
private theorem box30373_13_gram39_run0_eq : (box30373_13_gram38_left.bind (run row30373Orientation.signs 3 0x905191509530)) = box30373_13_gram39_run0 := by decide +kernel

private theorem box30373_13_gram39_run : box30373_13_gram38_left.bind (run row30373Orientation.signs 3 0x905191509530) = box30373_13_gram39_run0 :=
  box30373_13_gram39_run0_eq

def box30373_13_gram39 : Tree 12 := .close 3 0x905191509530
private theorem box30373_13_gram39_checked : box30373_13_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram39_run (by decide +kernel)

private def box30373_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram38_right.bind (run row30373Orientation.signs 31 0x9541543131903150953050939053549195313190953090535430951054104093439140919051319095309130905191503150953095103180815080737053))).map Grid.toRows)
private def box30373_13_gram40_run0 : Option (Grid 12) := box30373_13_gram40_run0Rows.map Grid.ofRows
private theorem box30373_13_gram40_run0_eq : (box30373_13_gram38_right.bind (run row30373Orientation.signs 31 0x9541543131903150953050939053549195313190953090535430951054104093439140919051319095309130905191503150953095103180815080737053)) = box30373_13_gram40_run0 := by decide +kernel

private theorem box30373_13_gram40_run : box30373_13_gram38_right.bind (run row30373Orientation.signs 31 0x9541543131903150953050939053549195313190953090535430951054104093439140919051319095309130905191503150953095103180815080737053) = box30373_13_gram40_run0 :=
  box30373_13_gram40_run0_eq

def box30373_13_gram40 : Tree 12 := .close 31 0x9541543131903150953050939053549195313190953090535430951054104093439140919051319095309130905191503150953095103180815080737053
private theorem box30373_13_gram40_checked : box30373_13_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram40_run (by decide +kernel)

def box30373_13_gram38 : Tree 12 := .split 5 0x91809853915295109210 0 5 (84055101365159) box30373_13_gram39 box30373_13_gram40
private theorem box30373_13_gram38_checked : box30373_13_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram38_run box30373_13_gram38_left_eq box30373_13_gram38_right_eq box30373_13_gram39_checked box30373_13_gram40_checked

private def box30373_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram37_right.bind (run row30373Orientation.signs 17 0x90539051915095309510509390539180981095109853915292509530913095109210))).map Grid.toRows)
private def box30373_13_gram41_run0 : Option (Grid 12) := box30373_13_gram41_run0Rows.map Grid.ofRows
private theorem box30373_13_gram41_run0_eq : (box30373_13_gram37_right.bind (run row30373Orientation.signs 17 0x90539051915095309510509390539180981095109853915292509530913095109210)) = box30373_13_gram41_run0 := by decide +kernel

private theorem box30373_13_gram41_run : box30373_13_gram37_right.bind (run row30373Orientation.signs 17 0x90539051915095309510509390539180981095109853915292509530913095109210) = box30373_13_gram41_run0 :=
  box30373_13_gram41_run0_eq

def box30373_13_gram41 : Tree 12 := .close 17 0x90539051915095309510509390539180981095109853915292509530913095109210
private theorem box30373_13_gram41_checked : box30373_13_gram41.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram41_run (by decide +kernel)

def box30373_13_gram37 : Tree 12 := .split 15 0x917271809230728532858073825370533270821070858053925021509530 0 9 (188805158035109) box30373_13_gram38 box30373_13_gram41
private theorem box30373_13_gram37_checked : box30373_13_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram37_run box30373_13_gram37_left_eq box30373_13_gram37_right_eq box30373_13_gram38_checked box30373_13_gram41_checked

def box30373_13_gram35 : Tree 12 := .split 0 0x0 0 5 (65264164944215) box30373_13_gram36 box30373_13_gram37
private theorem box30373_13_gram35_checked : box30373_13_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram35_run box30373_13_gram35_left_eq box30373_13_gram35_right_eq box30373_13_gram36_checked box30373_13_gram37_checked

def box30373_13_gram19 : Tree 12 := .split 0 0x0 0 9 (168650330234646) box30373_13_gram20 box30373_13_gram35
theorem box30373_13_gram19_checked : box30373_13_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram19_run box30373_13_gram19_left_eq box30373_13_gram19_right_eq box30373_13_gram20_checked box30373_13_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
