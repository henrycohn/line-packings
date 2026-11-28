module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box29689_12_start : Option (Grid 12) := box29689_12_startRows.map Grid.ofRows
private theorem box29689_12_start_eq : (some (angleStart row29689Pattern row29689Cuts (208959985835573, 209329421742506))) = box29689_12_start := by decide +kernel

private def box29689_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_start.bind (run row29689Orientation.signs 11 0x3210216061308194a15360a2a5b7b2a760a7a862b891))).map Grid.toRows)
private def box29689_12_gram0_run0 : Option (Grid 12) := box29689_12_gram0_run0Rows.map Grid.ofRows
private theorem box29689_12_gram0_run0_eq : (box29689_12_start.bind (run row29689Orientation.signs 11 0x3210216061308194a15360a2a5b7b2a760a7a862b891)) = box29689_12_gram0_run0 := by decide +kernel

private theorem box29689_12_gram0_run : box29689_12_start.bind (run row29689Orientation.signs 11 0x3210216061308194a15360a2a5b7b2a760a7a862b891) = box29689_12_gram0_run0 :=
  box29689_12_gram0_run0_eq

private def box29689_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram0_run0 0 0 2 3 (92069243190031) false).map Grid.toRows)
private def box29689_12_gram0_left : Option (Grid 12) := box29689_12_gram0_leftRows.map Grid.ofRows
private theorem box29689_12_gram0_left_eq : splitChild? row29689Orientation.signs box29689_12_gram0_run0 0 0 2 3 (92069243190031) false = box29689_12_gram0_left := by decide +kernel

private def box29689_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram0_run0 0 0 2 3 (92069243190031) true).map Grid.toRows)
private def box29689_12_gram0_right : Option (Grid 12) := box29689_12_gram0_rightRows.map Grid.ofRows
private theorem box29689_12_gram0_right_eq : splitChild? row29689Orientation.signs box29689_12_gram0_run0 0 0 2 3 (92069243190031) true = box29689_12_gram0_right := by decide +kernel

private theorem box29689_12_gram1_run : box29689_12_gram0_left.bind (run row29689Orientation.signs 0 0x0) = box29689_12_gram0_left :=
  run_from_zero row29689Orientation.signs 0 box29689_12_gram0_left

private def box29689_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram0_left 0 0 2 3 (60423802724370) false).map Grid.toRows)
private def box29689_12_gram1_left : Option (Grid 12) := box29689_12_gram1_leftRows.map Grid.ofRows
private theorem box29689_12_gram1_left_eq : splitChild? row29689Orientation.signs box29689_12_gram0_left 0 0 2 3 (60423802724370) false = box29689_12_gram1_left := by decide +kernel

private def box29689_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram0_left 0 0 2 3 (60423802724370) true).map Grid.toRows)
private def box29689_12_gram1_right : Option (Grid 12) := box29689_12_gram1_rightRows.map Grid.ofRows
private theorem box29689_12_gram1_right_eq : splitChild? row29689Orientation.signs box29689_12_gram0_left 0 0 2 3 (60423802724370) true = box29689_12_gram1_right := by decide +kernel

private def box29689_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram1_left.bind (run row29689Orientation.signs 9 0x92a1a93121a0526363a27362a13292302130))).map Grid.toRows)
private def box29689_12_gram2_run0 : Option (Grid 12) := box29689_12_gram2_run0Rows.map Grid.ofRows
private theorem box29689_12_gram2_run0_eq : (box29689_12_gram1_left.bind (run row29689Orientation.signs 9 0x92a1a93121a0526363a27362a13292302130)) = box29689_12_gram2_run0 := by decide +kernel

private theorem box29689_12_gram2_run : box29689_12_gram1_left.bind (run row29689Orientation.signs 9 0x92a1a93121a0526363a27362a13292302130) = box29689_12_gram2_run0 :=
  box29689_12_gram2_run0_eq

private def box29689_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram2_run0 0 0 2 3 (44601082491540) false).map Grid.toRows)
private def box29689_12_gram2_left : Option (Grid 12) := box29689_12_gram2_leftRows.map Grid.ofRows
private theorem box29689_12_gram2_left_eq : splitChild? row29689Orientation.signs box29689_12_gram2_run0 0 0 2 3 (44601082491540) false = box29689_12_gram2_left := by decide +kernel

private def box29689_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram2_run0 0 0 2 3 (44601082491540) true).map Grid.toRows)
private def box29689_12_gram2_right : Option (Grid 12) := box29689_12_gram2_rightRows.map Grid.ofRows
private theorem box29689_12_gram2_right_eq : splitChild? row29689Orientation.signs box29689_12_gram2_run0 0 0 2 3 (44601082491540) true = box29689_12_gram2_right := by decide +kernel

private def box29689_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram2_left.bind (run row29689Orientation.signs 32 0x93b5b395b365b653b6a2b3a2b63295215321b29895b775a62195b375526391639653925361a2b8329632a5325291925183215321b2a021a0b3a995b7b09775a6b275b07597a390a3a563526373a263a27062a932a532a132a0329032532192302130))).map Grid.toRows)
private def box29689_12_gram3_run0 : Option (Grid 12) := box29689_12_gram3_run0Rows.map Grid.ofRows
private theorem box29689_12_gram3_run0_eq : (box29689_12_gram2_left.bind (run row29689Orientation.signs 32 0x93b5b395b365b653b6a2b3a2b63295215321b29895b775a62195b375526391639653925361a2b8329632a5325291925183215321b2a021a0b3a995b7b09775a6b275b07597a390a3a563526373a263a27062a932a532a132a0329032532192302130)) = box29689_12_gram3_run0 := by decide +kernel

private def box29689_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram3_run0.bind (run row29689Orientation.signs 17 0x93b5b395b365b653b6a2b3a2b63295215321b29895b775a62195b375526391639653))).map Grid.toRows)
private def box29689_12_gram3_run32 : Option (Grid 12) := box29689_12_gram3_run32Rows.map Grid.ofRows
private theorem box29689_12_gram3_run32_eq : (box29689_12_gram3_run0.bind (run row29689Orientation.signs 17 0x93b5b395b365b653b6a2b3a2b63295215321b29895b775a62195b375526391639653)) = box29689_12_gram3_run32 := by decide +kernel

private theorem box29689_12_gram3_run : box29689_12_gram2_left.bind (run row29689Orientation.signs 49 0x93b5b395b365b653b6a2b3a2b63295215321b29895b775a62195b375526391639653925361a2b8329632a5325291925183215321b2a021a0b3a995b7b09775a6b275b07597a390a3a563526373a263a27062a932a532a132a0329032532192302130) = box29689_12_gram3_run32 :=
  run_from_eq row29689Orientation.signs 32 17 0x93b5b395b365b653b6a2b3a2b63295215321b29895b775a62195b375526391639653925361a2b8329632a5325291925183215321b2a021a0b3a995b7b09775a6b275b07597a390a3a563526373a263a27062a932a532a132a0329032532192302130 box29689_12_gram3_run0_eq (box29689_12_gram3_run32_eq)

def box29689_12_gram3 : Tree 12 := .close 49 0x93b5b395b365b653b6a2b3a2b63295215321b29895b775a62195b375526391639653925361a2b8329632a5325291925183215321b2a021a0b3a995b7b09775a6b275b07597a390a3a563526373a263a27062a932a532a132a0329032532192302130
private theorem box29689_12_gram3_checked : box29689_12_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box29689_12_gram3_run (by decide +kernel)

private def box29689_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram2_right.bind (run row29689Orientation.signs 32 0x83b9b83283b9b298b375b27592835263b3a2b832532183b9b29895b7b09775a6b3a2b832a53283b9b298b375b2755263b3a2b832532183b9b298b3a2b83283b9b29875a6b375b27552639753b832a532532183b9b29875a65263b832a53253218396b375b275526396535321874095b775a6b1955263975396328632a532532197a392a3526373a263a28032832153212130))).map Grid.toRows)
private def box29689_12_gram4_run0 : Option (Grid 12) := box29689_12_gram4_run0Rows.map Grid.ofRows
private theorem box29689_12_gram4_run0_eq : (box29689_12_gram2_right.bind (run row29689Orientation.signs 32 0x83b9b83283b9b298b375b27592835263b3a2b832532183b9b29895b7b09775a6b3a2b832a53283b9b298b375b2755263b3a2b832532183b9b298b3a2b83283b9b29875a6b375b27552639753b832a532532183b9b29875a65263b832a53253218396b375b275526396535321874095b775a6b1955263975396328632a532532197a392a3526373a263a28032832153212130)) = box29689_12_gram4_run0 := by decide +kernel

private def box29689_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram4_run0.bind (run row29689Orientation.signs 32 0x83b9b83283b9b298b375b27592835263b3a2b832532183b9b29895b7b09775a6b3a2b832a53283b9b298b375b2755263b3a2b832532183b9b298b3a2b83283b9b29875a6b375b27552639753b832a5325321))).map Grid.toRows)
private def box29689_12_gram4_run32 : Option (Grid 12) := box29689_12_gram4_run32Rows.map Grid.ofRows
private theorem box29689_12_gram4_run32_eq : (box29689_12_gram4_run0.bind (run row29689Orientation.signs 32 0x83b9b83283b9b298b375b27592835263b3a2b832532183b9b29895b7b09775a6b3a2b832a53283b9b298b375b2755263b3a2b832532183b9b298b3a2b83283b9b29875a6b375b27552639753b832a5325321)) = box29689_12_gram4_run32 := by decide +kernel

private def box29689_12_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram4_run32.bind (run row29689Orientation.signs 9 0x83b9b83283b9b298b375b27592835263b3a2))).map Grid.toRows)
private def box29689_12_gram4_run64 : Option (Grid 12) := box29689_12_gram4_run64Rows.map Grid.ofRows
private theorem box29689_12_gram4_run64_eq : (box29689_12_gram4_run32.bind (run row29689Orientation.signs 9 0x83b9b83283b9b298b375b27592835263b3a2)) = box29689_12_gram4_run64 := by decide +kernel

private theorem box29689_12_gram4_run : box29689_12_gram2_right.bind (run row29689Orientation.signs 73 0x83b9b83283b9b298b375b27592835263b3a2b832532183b9b29895b7b09775a6b3a2b832a53283b9b298b375b2755263b3a2b832532183b9b298b3a2b83283b9b29875a6b375b27552639753b832a532532183b9b29875a65263b832a53253218396b375b275526396535321874095b775a6b1955263975396328632a532532197a392a3526373a263a28032832153212130) = box29689_12_gram4_run64 :=
  run_from_eq row29689Orientation.signs 32 41 0x83b9b83283b9b298b375b27592835263b3a2b832532183b9b29895b7b09775a6b3a2b832a53283b9b298b375b2755263b3a2b832532183b9b298b3a2b83283b9b29875a6b375b27552639753b832a532532183b9b29875a65263b832a53253218396b375b275526396535321874095b775a6b1955263975396328632a532532197a392a3526373a263a28032832153212130 box29689_12_gram4_run0_eq (run_from_eq row29689Orientation.signs 32 9 0x83b9b83283b9b298b375b27592835263b3a2b832532183b9b29895b7b09775a6b3a2b832a53283b9b298b375b2755263b3a2b832532183b9b298b3a2b83283b9b29875a6b375b27552639753b832a5325321 box29689_12_gram4_run32_eq (box29689_12_gram4_run64_eq))

private def box29689_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram4_run64 0 0 2 3 (52512442607955) false).map Grid.toRows)
private def box29689_12_gram4_left : Option (Grid 12) := box29689_12_gram4_leftRows.map Grid.ofRows
private theorem box29689_12_gram4_left_eq : splitChild? row29689Orientation.signs box29689_12_gram4_run64 0 0 2 3 (52512442607955) false = box29689_12_gram4_left := by decide +kernel

private def box29689_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram4_run64 0 0 2 3 (52512442607955) true).map Grid.toRows)
private def box29689_12_gram4_right : Option (Grid 12) := box29689_12_gram4_rightRows.map Grid.ofRows
private theorem box29689_12_gram4_right_eq : splitChild? row29689Orientation.signs box29689_12_gram4_run64 0 0 2 3 (52512442607955) true = box29689_12_gram4_right := by decide +kernel

private def box29689_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram4_left.bind (run row29689Orientation.signs 32 0xa051a031a5b9a19895b750b7b09775a68196a9b581749753965387a27062a8328632a532952153215021b7a095b7b09775a68396b07597a3526391639653925373a263a271a261a260a27062a93296328632a532a132a0329032603250315321502192302130))).map Grid.toRows)
private def box29689_12_gram5_run0 : Option (Grid 12) := box29689_12_gram5_run0Rows.map Grid.ofRows
private theorem box29689_12_gram5_run0_eq : (box29689_12_gram4_left.bind (run row29689Orientation.signs 32 0xa051a031a5b9a19895b750b7b09775a68196a9b581749753965387a27062a8328632a532952153215021b7a095b7b09775a68396b07597a3526391639653925373a263a271a261a260a27062a93296328632a532a132a0329032603250315321502192302130)) = box29689_12_gram5_run0 := by decide +kernel

private def box29689_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram5_run0.bind (run row29689Orientation.signs 19 0xa051a031a5b9a19895b750b7b09775a68196a9b581749753965387a27062a8328632a5329521))).map Grid.toRows)
private def box29689_12_gram5_run32 : Option (Grid 12) := box29689_12_gram5_run32Rows.map Grid.ofRows
private theorem box29689_12_gram5_run32_eq : (box29689_12_gram5_run0.bind (run row29689Orientation.signs 19 0xa051a031a5b9a19895b750b7b09775a68196a9b581749753965387a27062a8328632a5329521)) = box29689_12_gram5_run32 := by decide +kernel

private theorem box29689_12_gram5_run : box29689_12_gram4_left.bind (run row29689Orientation.signs 51 0xa051a031a5b9a19895b750b7b09775a68196a9b581749753965387a27062a8328632a532952153215021b7a095b7b09775a68396b07597a3526391639653925373a263a271a261a260a27062a93296328632a532a132a0329032603250315321502192302130) = box29689_12_gram5_run32 :=
  run_from_eq row29689Orientation.signs 32 19 0xa051a031a5b9a19895b750b7b09775a68196a9b581749753965387a27062a8328632a532952153215021b7a095b7b09775a68396b07597a3526391639653925373a263a271a261a260a27062a93296328632a532a132a0329032603250315321502192302130 box29689_12_gram5_run0_eq (box29689_12_gram5_run32_eq)

def box29689_12_gram5 : Tree 12 := .close 51 0xa051a031a5b9a19895b750b7b09775a68196a9b581749753965387a27062a8328632a532952153215021b7a095b7b09775a68396b07597a3526391639653925373a263a271a261a260a27062a93296328632a532a132a0329032603250315321502192302130
private theorem box29689_12_gram5_checked : box29689_12_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box29689_12_gram5_run (by decide +kernel)

private def box29689_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram4_right.bind (run row29689Orientation.signs 21 0xb293b253b392b29192815321b375b275b175817475635263925387a273a263a271a2a832a13253212130))).map Grid.toRows)
private def box29689_12_gram6_run0 : Option (Grid 12) := box29689_12_gram6_run0Rows.map Grid.ofRows
private theorem box29689_12_gram6_run0_eq : (box29689_12_gram4_right.bind (run row29689Orientation.signs 21 0xb293b253b392b29192815321b375b275b175817475635263925387a273a263a271a2a832a13253212130)) = box29689_12_gram6_run0 := by decide +kernel

private theorem box29689_12_gram6_run : box29689_12_gram4_right.bind (run row29689Orientation.signs 21 0xb293b253b392b29192815321b375b275b175817475635263925387a273a263a271a2a832a13253212130) = box29689_12_gram6_run0 :=
  box29689_12_gram6_run0_eq

def box29689_12_gram6 : Tree 12 := .close 21 0xb293b253b392b29192815321b375b275b175817475635263925387a273a263a271a2a832a13253212130
private theorem box29689_12_gram6_checked : box29689_12_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box29689_12_gram6_run (by decide +kernel)

def box29689_12_gram4 : Tree 12 := .split 73 0x83b9b83283b9b298b375b27592835263b3a2b832532183b9b29895b7b09775a6b3a2b832a53283b9b298b375b2755263b3a2b832532183b9b298b3a2b83283b9b29875a6b375b27552639753b832a532532183b9b29875a65263b832a53253218396b375b275526396535321874095b775a6b1955263975396328632a532532197a392a3526373a263a28032832153212130 2 3 (52512442607955) box29689_12_gram5 box29689_12_gram6
private theorem box29689_12_gram4_checked : box29689_12_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box29689_12_gram4_run box29689_12_gram4_left_eq box29689_12_gram4_right_eq box29689_12_gram5_checked box29689_12_gram6_checked

def box29689_12_gram2 : Tree 12 := .split 9 0x92a1a93121a0526363a27362a13292302130 2 3 (44601082491540) box29689_12_gram3 box29689_12_gram4
private theorem box29689_12_gram2_checked : box29689_12_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box29689_12_gram2_run box29689_12_gram2_left_eq box29689_12_gram2_right_eq box29689_12_gram3_checked box29689_12_gram4_checked

private theorem box29689_12_gram7_run : box29689_12_gram1_right.bind (run row29689Orientation.signs 0 0x0) = box29689_12_gram1_right :=
  run_from_zero row29689Orientation.signs 0 box29689_12_gram1_right

private def box29689_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram1_right 0 0 2 3 (76246522957200) false).map Grid.toRows)
private def box29689_12_gram7_left : Option (Grid 12) := box29689_12_gram7_leftRows.map Grid.ofRows
private theorem box29689_12_gram7_left_eq : splitChild? row29689Orientation.signs box29689_12_gram1_right 0 0 2 3 (76246522957200) false = box29689_12_gram7_left := by decide +kernel

private def box29689_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram1_right 0 0 2 3 (76246522957200) true).map Grid.toRows)
private def box29689_12_gram7_right : Option (Grid 12) := box29689_12_gram7_rightRows.map Grid.ofRows
private theorem box29689_12_gram7_right_eq : splitChild? row29689Orientation.signs box29689_12_gram1_right 0 0 2 3 (76246522957200) true = box29689_12_gram7_right := by decide +kernel

private def box29689_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram7_left.bind (run row29689Orientation.signs 32 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541a5215321a47095b764a775a654a68396836497a352639653a932963243a140a19281a541a5215321a47095b775a654a6816497a392a35263a93240a19281a521532164a7816452635321a470a51064a7526340a153215021a4705263965340a1a470706292a140a1a931a47073a263a271a261a270a260a27362a132a0322130))).map Grid.toRows)
private def box29689_12_gram8_run0 : Option (Grid 12) := box29689_12_gram8_run0Rows.map Grid.ofRows
private theorem box29689_12_gram8_run0_eq : (box29689_12_gram7_left.bind (run row29689Orientation.signs 32 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541a5215321a47095b764a775a654a68396836497a352639653a932963243a140a19281a541a5215321a47095b775a654a6816497a392a35263a93240a19281a521532164a7816452635321a470a51064a7526340a153215021a4705263965340a1a470706292a140a1a931a47073a263a271a261a270a260a27362a132a0322130)) = box29689_12_gram8_run0 := by decide +kernel

private def box29689_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram8_run0.bind (run row29689Orientation.signs 32 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541a5215321a47095b764a775a654a68396836497a352639653a932963243a140a19281a541a5215321a47095b775a654a6816497a392a35263a93240a19281a521))).map Grid.toRows)
private def box29689_12_gram8_run32 : Option (Grid 12) := box29689_12_gram8_run32Rows.map Grid.ofRows
private theorem box29689_12_gram8_run32_eq : (box29689_12_gram8_run0.bind (run row29689Orientation.signs 32 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541a5215321a47095b764a775a654a68396836497a352639653a932963243a140a19281a541a5215321a47095b775a654a6816497a392a35263a93240a19281a521)) = box29689_12_gram8_run32 := by decide +kernel

private def box29689_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram8_run32.bind (run row29689Orientation.signs 32 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541))).map Grid.toRows)
private def box29689_12_gram8_run64 : Option (Grid 12) := box29689_12_gram8_run64Rows.map Grid.ofRows
private theorem box29689_12_gram8_run64_eq : (box29689_12_gram8_run32.bind (run row29689Orientation.signs 32 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541)) = box29689_12_gram8_run64 := by decide +kernel

private def box29689_12_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram8_run64.bind (run row29689Orientation.signs 32 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2))).map Grid.toRows)
private def box29689_12_gram8_run96 : Option (Grid 12) := box29689_12_gram8_run96Rows.map Grid.ofRows
private theorem box29689_12_gram8_run96_eq : (box29689_12_gram8_run64.bind (run row29689Orientation.signs 32 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2)) = box29689_12_gram8_run96 := by decide +kernel

private def box29689_12_gram8_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram8_run96.bind (run row29689Orientation.signs 6 0x95b78396817497a352639653))).map Grid.toRows)
private def box29689_12_gram8_run128 : Option (Grid 12) := box29689_12_gram8_run128Rows.map Grid.ofRows
private theorem box29689_12_gram8_run128_eq : (box29689_12_gram8_run96.bind (run row29689Orientation.signs 6 0x95b78396817497a352639653)) = box29689_12_gram8_run128 := by decide +kernel

private theorem box29689_12_gram8_run : box29689_12_gram7_left.bind (run row29689Orientation.signs 134 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541a5215321a47095b764a775a654a68396836497a352639653a932963243a140a19281a541a5215321a47095b775a654a6816497a392a35263a93240a19281a521532164a7816452635321a470a51064a7526340a153215021a4705263965340a1a470706292a140a1a931a47073a263a271a261a270a260a27362a132a0322130) = box29689_12_gram8_run128 :=
  run_from_eq row29689Orientation.signs 32 102 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541a5215321a47095b764a775a654a68396836497a352639653a932963243a140a19281a541a5215321a47095b775a654a6816497a392a35263a93240a19281a521532164a7816452635321a470a51064a7526340a153215021a4705263965340a1a470706292a140a1a931a47073a263a271a261a270a260a27362a132a0322130 box29689_12_gram8_run0_eq (run_from_eq row29689Orientation.signs 32 70 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541a5215321a47095b764a775a654a68396836497a352639653a932963243a140a19281a541a5215321a47095b775a654a6816497a392a35263a93240a19281a521 box29689_12_gram8_run32_eq (run_from_eq row29689Orientation.signs 32 38 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541 box29689_12_gram8_run64_eq (run_from_eq row29689Orientation.signs 32 6 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2 box29689_12_gram8_run96_eq (box29689_12_gram8_run128_eq))))

private def box29689_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram8_run128 0 0 2 3 (68335162840785) false).map Grid.toRows)
private def box29689_12_gram8_left : Option (Grid 12) := box29689_12_gram8_leftRows.map Grid.ofRows
private theorem box29689_12_gram8_left_eq : splitChild? row29689Orientation.signs box29689_12_gram8_run128 0 0 2 3 (68335162840785) false = box29689_12_gram8_left := by decide +kernel

private def box29689_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_12_gram8_run128 0 0 2 3 (68335162840785) true).map Grid.toRows)
private def box29689_12_gram8_right : Option (Grid 12) := box29689_12_gram8_rightRows.map Grid.ofRows
private theorem box29689_12_gram8_right_eq : splitChild? row29689Orientation.signs box29689_12_gram8_run128 0 0 2 3 (68335162840785) true = box29689_12_gram8_right := by decide +kernel

private def box29689_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram8_left.bind (run row29689Orientation.signs 20 0x81656184817486938593968395638563965387a263a271a2a8328632a13281328591832153212130))).map Grid.toRows)
private def box29689_12_gram9_run0 : Option (Grid 12) := box29689_12_gram9_run0Rows.map Grid.ofRows
private theorem box29689_12_gram9_run0_eq : (box29689_12_gram8_left.bind (run row29689Orientation.signs 20 0x81656184817486938593968395638563965387a263a271a2a8328632a13281328591832153212130)) = box29689_12_gram9_run0 := by decide +kernel

private theorem box29689_12_gram9_run : box29689_12_gram8_left.bind (run row29689Orientation.signs 20 0x81656184817486938593968395638563965387a263a271a2a8328632a13281328591832153212130) = box29689_12_gram9_run0 :=
  box29689_12_gram9_run0_eq

def box29689_12_gram9 : Tree 12 := .close 20 0x81656184817486938593968395638563965387a263a271a2a8328632a13281328591832153212130
private theorem box29689_12_gram9_checked : box29689_12_gram9.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box29689_12_gram9_run (by decide +kernel)

private def box29689_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram8_right.bind (run row29689Orientation.signs 8 0x8693965386a263a2a832a82183212130))).map Grid.toRows)
private def box29689_12_gram10_run0 : Option (Grid 12) := box29689_12_gram10_run0Rows.map Grid.ofRows
private theorem box29689_12_gram10_run0_eq : (box29689_12_gram8_right.bind (run row29689Orientation.signs 8 0x8693965386a263a2a832a82183212130)) = box29689_12_gram10_run0 := by decide +kernel

private theorem box29689_12_gram10_run : box29689_12_gram8_right.bind (run row29689Orientation.signs 8 0x8693965386a263a2a832a82183212130) = box29689_12_gram10_run0 :=
  box29689_12_gram10_run0_eq

def box29689_12_gram10 : Tree 12 := .close 8 0x8693965386a263a2a832a82183212130
private theorem box29689_12_gram10_checked : box29689_12_gram10.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box29689_12_gram10_run (by decide +kernel)

def box29689_12_gram8 : Tree 12 := .split 134 0x95b78396817497a35263965387a28672a932a83296328132928195b775a68396817497a3965387a28672a932a83296329281a541a821a521532195b775a654a68396817497a35263965387a2a932a832963286329281a821a521532195b775a683968364816497a3876352639653a932963286329281a54195b764a775a654a683968364816496538632a541a5215321a47095b764a775a654a68396836497a352639653a932963243a140a19281a541a5215321a47095b775a654a6816497a392a35263a93240a19281a521532164a7816452635321a470a51064a7526340a153215021a4705263965340a1a470706292a140a1a931a47073a263a271a261a270a260a27362a132a0322130 2 3 (68335162840785) box29689_12_gram9 box29689_12_gram10
private theorem box29689_12_gram8_checked : box29689_12_gram8.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box29689_12_gram8_run box29689_12_gram8_left_eq box29689_12_gram8_right_eq box29689_12_gram9_checked box29689_12_gram10_checked

private def box29689_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram7_right.bind (run row29689Orientation.signs 32 0x95325291928192ba95b797b5817497a3b29395637563965387a2a932a83296329532913296819281532196ba83b995b7b375817497a392a391a37563526387a2a93292a1a9819281a921b821a82187215321b275816475635263b3a273a263a2b1a271a27362a13261322130))).map Grid.toRows)
private def box29689_12_gram11_run0 : Option (Grid 12) := box29689_12_gram11_run0Rows.map Grid.ofRows
private theorem box29689_12_gram11_run0_eq : (box29689_12_gram7_right.bind (run row29689Orientation.signs 32 0x95325291928192ba95b797b5817497a3b29395637563965387a2a932a83296329532913296819281532196ba83b995b7b375817497a392a391a37563526387a2a93292a1a9819281a921b821a82187215321b275816475635263b3a273a263a2b1a271a27362a13261322130)) = box29689_12_gram11_run0 := by decide +kernel

private def box29689_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram11_run0.bind (run row29689Orientation.signs 22 0x95325291928192ba95b797b5817497a3b29395637563965387a2a932a83296329532913296819281532196ba))).map Grid.toRows)
private def box29689_12_gram11_run32 : Option (Grid 12) := box29689_12_gram11_run32Rows.map Grid.ofRows
private theorem box29689_12_gram11_run32_eq : (box29689_12_gram11_run0.bind (run row29689Orientation.signs 22 0x95325291928192ba95b797b5817497a3b29395637563965387a2a932a83296329532913296819281532196ba)) = box29689_12_gram11_run32 := by decide +kernel

private theorem box29689_12_gram11_run : box29689_12_gram7_right.bind (run row29689Orientation.signs 54 0x95325291928192ba95b797b5817497a3b29395637563965387a2a932a83296329532913296819281532196ba83b995b7b375817497a392a391a37563526387a2a93292a1a9819281a921b821a82187215321b275816475635263b3a273a263a2b1a271a27362a13261322130) = box29689_12_gram11_run32 :=
  run_from_eq row29689Orientation.signs 32 22 0x95325291928192ba95b797b5817497a3b29395637563965387a2a932a83296329532913296819281532196ba83b995b7b375817497a392a391a37563526387a2a93292a1a9819281a921b821a82187215321b275816475635263b3a273a263a2b1a271a27362a13261322130 box29689_12_gram11_run0_eq (box29689_12_gram11_run32_eq)

def box29689_12_gram11 : Tree 12 := .close 54 0x95325291928192ba95b797b5817497a3b29395637563965387a2a932a83296329532913296819281532196ba83b995b7b375817497a392a391a37563526387a2a93292a1a9819281a921b821a82187215321b275816475635263b3a273a263a2b1a271a27362a13261322130
private theorem box29689_12_gram11_checked : box29689_12_gram11.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box29689_12_gram11_run (by decide +kernel)

def box29689_12_gram7 : Tree 12 := .split 0 0x0 2 3 (76246522957200) box29689_12_gram8 box29689_12_gram11
private theorem box29689_12_gram7_checked : box29689_12_gram7.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_12_gram7_run box29689_12_gram7_left_eq box29689_12_gram7_right_eq box29689_12_gram8_checked box29689_12_gram11_checked

def box29689_12_gram1 : Tree 12 := .split 0 0x0 2 3 (60423802724370) box29689_12_gram2 box29689_12_gram7
private theorem box29689_12_gram1_checked : box29689_12_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_12_gram1_run box29689_12_gram1_left_eq box29689_12_gram1_right_eq box29689_12_gram2_checked box29689_12_gram7_checked

private def box29689_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_12_gram0_right.bind (run row29689Orientation.signs 27 0x817487a27162a83281326132a821872183212130321083b98164b3a2a16271626132b82121303210b27581645263b1a2a13261322130))).map Grid.toRows)
private def box29689_12_gram12_run0 : Option (Grid 12) := box29689_12_gram12_run0Rows.map Grid.ofRows
private theorem box29689_12_gram12_run0_eq : (box29689_12_gram0_right.bind (run row29689Orientation.signs 27 0x817487a27162a83281326132a821872183212130321083b98164b3a2a16271626132b82121303210b27581645263b1a2a13261322130)) = box29689_12_gram12_run0 := by decide +kernel

private theorem box29689_12_gram12_run : box29689_12_gram0_right.bind (run row29689Orientation.signs 27 0x817487a27162a83281326132a821872183212130321083b98164b3a2a16271626132b82121303210b27581645263b1a2a13261322130) = box29689_12_gram12_run0 :=
  box29689_12_gram12_run0_eq

def box29689_12_gram12 : Tree 12 := .close 27 0x817487a27162a83281326132a821872183212130321083b98164b3a2a16271626132b82121303210b27581645263b1a2a13261322130
private theorem box29689_12_gram12_checked : box29689_12_gram12.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_12_gram12_run (by decide +kernel)

def box29689_12_gram0 : Tree 12 := .split 11 0x3210216061308194a15360a2a5b7b2a760a7a862b891 2 3 (92069243190031) box29689_12_gram1 box29689_12_gram12
private theorem box29689_12_gram0_checked : box29689_12_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_12_start = true :=
  Tree.checkToFrom_split_eq box29689_12_gram0_run box29689_12_gram0_left_eq box29689_12_gram0_right_eq box29689_12_gram1_checked box29689_12_gram12_checked

def box29689_12 : CoherenceTree 12 := .box box29689_12_gram0

theorem box29689_12_checked : box29689_12.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29689_12_gram0)
    box29689_12_start_eq box29689_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
