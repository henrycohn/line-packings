module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

/-! # Gram checks for row 30373 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram43_left.bind (run row30373Orientation.signs 3 0x809398709210))).map Grid.toRows)
private def box30373_11_gram44_run0 : Option (Grid 12) := box30373_11_gram44_run0Rows.map Grid.ofRows
private theorem box30373_11_gram44_run0_eq : (box30373_11_gram43_left.bind (run row30373Orientation.signs 3 0x809398709210)) = box30373_11_gram44_run0 := by decide +kernel

private theorem box30373_11_gram44_run : box30373_11_gram43_left.bind (run row30373Orientation.signs 3 0x809398709210) = box30373_11_gram44_run0 :=
  box30373_11_gram44_run0_eq

private def box30373_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram44_run0 0 0 0 5 (120092705581941) false).map Grid.toRows)
private def box30373_11_gram44_left : Option (Grid 12) := box30373_11_gram44_leftRows.map Grid.ofRows
private theorem box30373_11_gram44_left_eq : splitChild? row30373Orientation.signs box30373_11_gram44_run0 0 0 0 5 (120092705581941) false = box30373_11_gram44_left := by decide +kernel

private def box30373_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram44_run0 0 0 0 5 (120092705581941) true).map Grid.toRows)
private def box30373_11_gram44_right : Option (Grid 12) := box30373_11_gram44_rightRows.map Grid.ofRows
private theorem box30373_11_gram44_right_eq : splitChild? row30373Orientation.signs box30373_11_gram44_run0 0 0 0 5 (120092705581941) true = box30373_11_gram44_right := by decide +kernel

private def box30373_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram44_left.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a07243914091b4314231b780b1809130321084b9b097a2b6b431ba80b780b18092703150b397b297b0977285825343923152a0814231b780325092104210b398b0973285a194a983978398537053b172b152439140913190b780b5807180318082509150815095108210b597a397b297b097708597839853805391529250215095309510))).map Grid.toRows)
private def box30373_11_gram45_run0 : Option (Grid 12) := box30373_11_gram45_run0Rows.map Grid.ofRows
private theorem box30373_11_gram45_run0_eq : (box30373_11_gram44_left.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a07243914091b4314231b780b1809130321084b9b097a2b6b431ba80b780b18092703150b397b297b0977285825343923152a0814231b780325092104210b398b0973285a194a983978398537053b172b152439140913190b780b5807180318082509150815095108210b597a397b297b097708597839853805391529250215095309510)) = box30373_11_gram45_run0 := by decide +kernel

private def box30373_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram45_run0.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a07243914091b4314231b780b1809130321084b9b097a2b6b431ba80b780b18092703150b397b297b0977285825343923152a0814231b780325092104210b398b0973285))).map Grid.toRows)
private def box30373_11_gram45_run32 : Option (Grid 12) := box30373_11_gram45_run32Rows.map Grid.ofRows
private theorem box30373_11_gram45_run32_eq : (box30373_11_gram45_run0.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a07243914091b4314231b780b1809130321084b9b097a2b6b431ba80b780b18092703150b397b297b0977285825343923152a0814231b780325092104210b398b0973285)) = box30373_11_gram45_run32 := by decide +kernel

private def box30373_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram45_run32.bind (run row30373Orientation.signs 31 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a0724391))).map Grid.toRows)
private def box30373_11_gram45_run64 : Option (Grid 12) := box30373_11_gram45_run64Rows.map Grid.ofRows
private theorem box30373_11_gram45_run64_eq : (box30373_11_gram45_run32.bind (run row30373Orientation.signs 31 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a0724391)) = box30373_11_gram45_run64 := by decide +kernel

private theorem box30373_11_gram45_run : box30373_11_gram44_left.bind (run row30373Orientation.signs 95 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a07243914091b4314231b780b1809130321084b9b097a2b6b431ba80b780b18092703150b397b297b0977285825343923152a0814231b780325092104210b398b0973285a194a983978398537053b172b152439140913190b780b5807180318082509150815095108210b597a397b297b097708597839853805391529250215095309510) = box30373_11_gram45_run64 :=
  run_from_eq row30373Orientation.signs 32 63 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a07243914091b4314231b780b1809130321084b9b097a2b6b431ba80b780b18092703150b397b297b0977285825343923152a0814231b780325092104210b398b0973285a194a983978398537053b172b152439140913190b780b5807180318082509150815095108210b597a397b297b097708597839853805391529250215095309510 box30373_11_gram45_run0_eq (run_from_eq row30373Orientation.signs 32 31 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a07243914091b4314231b780b1809130321084b9b097a2b6b431ba80b780b18092703150b397b297b0977285825343923152a0814231b780325092104210b398b0973285 box30373_11_gram45_run32_eq (box30373_11_gram45_run64_eq))

def box30373_11_gram45 : Tree 12 := .close 95 0x74a2749242a7a2b67492ba8042a77492a07242a7b097a2b6a0849783985374924231ba80b78095108410921084b9b0977285a084409382538492a07243914091b4314231b780b1809130321084b9b097a2b6b431ba80b780b18092703150b397b297b0977285825343923152a0814231b780325092104210b398b0973285a194a983978398537053b172b152439140913190b780b5807180318082509150815095108210b597a397b297b097708597839853805391529250215095309510
private theorem box30373_11_gram45_checked : box30373_11_gram45.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram45_run (by decide +kernel)

private def box30373_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram44_right.bind (run row30373Orientation.signs 17 0xa081a276a194b1939150917295109210917271808270712092108210705331502150))).map Grid.toRows)
private def box30373_11_gram46_run0 : Option (Grid 12) := box30373_11_gram46_run0Rows.map Grid.ofRows
private theorem box30373_11_gram46_run0_eq : (box30373_11_gram44_right.bind (run row30373Orientation.signs 17 0xa081a276a194b1939150917295109210917271808270712092108210705331502150)) = box30373_11_gram46_run0 := by decide +kernel

private theorem box30373_11_gram46_run : box30373_11_gram44_right.bind (run row30373Orientation.signs 17 0xa081a276a194b1939150917295109210917271808270712092108210705331502150) = box30373_11_gram46_run0 :=
  box30373_11_gram46_run0_eq

private def box30373_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram46_run0 0 0 0 9 (177434459819057) false).map Grid.toRows)
private def box30373_11_gram46_left : Option (Grid 12) := box30373_11_gram46_leftRows.map Grid.ofRows
private theorem box30373_11_gram46_left_eq : splitChild? row30373Orientation.signs box30373_11_gram46_run0 0 0 0 9 (177434459819057) false = box30373_11_gram46_left := by decide +kernel

private def box30373_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram46_run0 0 0 0 9 (177434459819057) true).map Grid.toRows)
private def box30373_11_gram46_right : Option (Grid 12) := box30373_11_gram46_rightRows.map Grid.ofRows
private theorem box30373_11_gram46_right_eq : splitChild? row30373Orientation.signs box30373_11_gram46_run0 0 0 0 9 (177434459819057) true = box30373_11_gram46_right := by decide +kernel

private def box30373_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram46_left.bind (run row30373Orientation.signs 32 0xa21021a7a2b6b2a67285a194a972a072ba6282a1a281ba70a870a120a2b6a194a972a072a081b780ba70b097a2b6a194a972a072ba80a2b6a072a081ba80b780b297b097a2b6a194a072ba80b780a9707120b097a2b67285a081ba80b780718082508210b297b097a097a1948093709397839853915095109210))).map Grid.toRows)
private def box30373_11_gram47_run0 : Option (Grid 12) := box30373_11_gram47_run0Rows.map Grid.ofRows
private theorem box30373_11_gram47_run0_eq : (box30373_11_gram46_left.bind (run row30373Orientation.signs 32 0xa21021a7a2b6b2a67285a194a972a072ba6282a1a281ba70a870a120a2b6a194a972a072a081b780ba70b097a2b6a194a972a072ba80a2b6a072a081ba80b780b297b097a2b6a194a072ba80b780a9707120b097a2b67285a081ba80b780718082508210b297b097a097a1948093709397839853915095109210)) = box30373_11_gram47_run0 := by decide +kernel

private def box30373_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram47_run0.bind (run row30373Orientation.signs 29 0xa21021a7a2b6b2a67285a194a972a072ba6282a1a281ba70a870a120a2b6a194a972a072a081b780ba70b097a2b6a194a972a072ba80a2b6a072))).map Grid.toRows)
private def box30373_11_gram47_run32 : Option (Grid 12) := box30373_11_gram47_run32Rows.map Grid.ofRows
private theorem box30373_11_gram47_run32_eq : (box30373_11_gram47_run0.bind (run row30373Orientation.signs 29 0xa21021a7a2b6b2a67285a194a972a072ba6282a1a281ba70a870a120a2b6a194a972a072a081b780ba70b097a2b6a194a972a072ba80a2b6a072)) = box30373_11_gram47_run32 := by decide +kernel

private theorem box30373_11_gram47_run : box30373_11_gram46_left.bind (run row30373Orientation.signs 61 0xa21021a7a2b6b2a67285a194a972a072ba6282a1a281ba70a870a120a2b6a194a972a072a081b780ba70b097a2b6a194a972a072ba80a2b6a072a081ba80b780b297b097a2b6a194a072ba80b780a9707120b097a2b67285a081ba80b780718082508210b297b097a097a1948093709397839853915095109210) = box30373_11_gram47_run32 :=
  run_from_eq row30373Orientation.signs 32 29 0xa21021a7a2b6b2a67285a194a972a072ba6282a1a281ba70a870a120a2b6a194a972a072a081b780ba70b097a2b6a194a972a072ba80a2b6a072a081ba80b780b297b097a2b6a194a072ba80b780a9707120b097a2b67285a081ba80b780718082508210b297b097a097a1948093709397839853915095109210 box30373_11_gram47_run0_eq (box30373_11_gram47_run32_eq)

def box30373_11_gram47 : Tree 12 := .close 61 0xa21021a7a2b6b2a67285a194a972a072ba6282a1a281ba70a870a120a2b6a194a972a072a081b780ba70b097a2b6a194a972a072ba80a2b6a072a081ba80b780b297b097a2b6a194a072ba80b780a9707120b097a2b67285a081ba80b780718082508210b297b097a097a1948093709397839853915095109210
private theorem box30373_11_gram47_checked : box30373_11_gram47.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram47_run (by decide +kernel)

private def box30373_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram46_right.bind (run row30373Orientation.signs 28 0xa2b6a972ba80b780b097a2b64390ba80b780b0974093b780b097a0814390b7804210b297b097a097a19497839853a9724091915095109210))).map Grid.toRows)
private def box30373_11_gram48_run0 : Option (Grid 12) := box30373_11_gram48_run0Rows.map Grid.ofRows
private theorem box30373_11_gram48_run0_eq : (box30373_11_gram46_right.bind (run row30373Orientation.signs 28 0xa2b6a972ba80b780b097a2b64390ba80b780b0974093b780b097a0814390b7804210b297b097a097a19497839853a9724091915095109210)) = box30373_11_gram48_run0 := by decide +kernel

private theorem box30373_11_gram48_run : box30373_11_gram46_right.bind (run row30373Orientation.signs 28 0xa2b6a972ba80b780b097a2b64390ba80b780b0974093b780b097a0814390b7804210b297b097a097a19497839853a9724091915095109210) = box30373_11_gram48_run0 :=
  box30373_11_gram48_run0_eq

private def box30373_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram48_run0 0 0 0 5 (128520434959868) false).map Grid.toRows)
private def box30373_11_gram48_left : Option (Grid 12) := box30373_11_gram48_leftRows.map Grid.ofRows
private theorem box30373_11_gram48_left_eq : splitChild? row30373Orientation.signs box30373_11_gram48_run0 0 0 0 5 (128520434959868) false = box30373_11_gram48_left := by decide +kernel

private def box30373_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram48_run0 0 0 0 5 (128520434959868) true).map Grid.toRows)
private def box30373_11_gram48_right : Option (Grid 12) := box30373_11_gram48_rightRows.map Grid.ofRows
private theorem box30373_11_gram48_right_eq : splitChild? row30373Orientation.signs box30373_11_gram48_run0 0 0 0 5 (128520434959868) true = box30373_11_gram48_right := by decide +kernel

private def box30373_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram48_left.bind (run row30373Orientation.signs 32 0x921021a892b7a2b6b2a6728591a4a194a97282a1a281b780ba70a120b297b097a2b6a194a972a072ba80b780b097a2b67285a072a081ba80b7808210b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510))).map Grid.toRows)
private def box30373_11_gram49_run0 : Option (Grid 12) := box30373_11_gram49_run0Rows.map Grid.ofRows
private theorem box30373_11_gram49_run0_eq : (box30373_11_gram48_left.bind (run row30373Orientation.signs 32 0x921021a892b7a2b6b2a6728591a4a194a97282a1a281b780ba70a120b297b097a2b6a194a972a072ba80b780b097a2b67285a072a081ba80b7808210b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510)) = box30373_11_gram49_run0 := by decide +kernel

private def box30373_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram49_run0.bind (run row30373Orientation.signs 24 0x921021a892b7a2b6b2a6728591a4a194a97282a1a281b780ba70a120b297b097a2b6a194a972a072ba80b780b097a2b6))).map Grid.toRows)
private def box30373_11_gram49_run32 : Option (Grid 12) := box30373_11_gram49_run32Rows.map Grid.ofRows
private theorem box30373_11_gram49_run32_eq : (box30373_11_gram49_run0.bind (run row30373Orientation.signs 24 0x921021a892b7a2b6b2a6728591a4a194a97282a1a281b780ba70a120b297b097a2b6a194a972a072ba80b780b097a2b6)) = box30373_11_gram49_run32 := by decide +kernel

private theorem box30373_11_gram49_run : box30373_11_gram48_left.bind (run row30373Orientation.signs 56 0x921021a892b7a2b6b2a6728591a4a194a97282a1a281b780ba70a120b297b097a2b6a194a972a072ba80b780b097a2b67285a072a081ba80b7808210b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510) = box30373_11_gram49_run32 :=
  run_from_eq row30373Orientation.signs 32 24 0x921021a892b7a2b6b2a6728591a4a194a97282a1a281b780ba70a120b297b097a2b6a194a972a072ba80b780b097a2b67285a072a081ba80b7808210b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510 box30373_11_gram49_run0_eq (box30373_11_gram49_run32_eq)

def box30373_11_gram49 : Tree 12 := .close 56 0x921021a892b7a2b6b2a6728591a4a194a97282a1a281b780ba70a120b297b097a2b6a194a972a072ba80b780b097a2b67285a072a081ba80b7808210b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510
private theorem box30373_11_gram49_checked : box30373_11_gram49.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram49_run (by decide +kernel)

private def box30373_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram48_right.bind (run row30373Orientation.signs 32 0xa97474a2a972a942423174b942a7a2b6728574924392b4314231ba80b780b180ba7092108210b398b397b097a097728581759783985382537153805370534392b172423132509150315021509530))).map Grid.toRows)
private def box30373_11_gram50_run0 : Option (Grid 12) := box30373_11_gram50_run0Rows.map Grid.ofRows
private theorem box30373_11_gram50_run0_eq : (box30373_11_gram48_right.bind (run row30373Orientation.signs 32 0xa97474a2a972a942423174b942a7a2b6728574924392b4314231ba80b780b180ba7092108210b398b397b097a097728581759783985382537153805370534392b172423132509150315021509530)) = box30373_11_gram50_run0 := by decide +kernel

private def box30373_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram50_run0.bind (run row30373Orientation.signs 7 0xa97474a2a972a942423174b942a7))).map Grid.toRows)
private def box30373_11_gram50_run32 : Option (Grid 12) := box30373_11_gram50_run32Rows.map Grid.ofRows
private theorem box30373_11_gram50_run32_eq : (box30373_11_gram50_run0.bind (run row30373Orientation.signs 7 0xa97474a2a972a942423174b942a7)) = box30373_11_gram50_run32 := by decide +kernel

private theorem box30373_11_gram50_run : box30373_11_gram48_right.bind (run row30373Orientation.signs 39 0xa97474a2a972a942423174b942a7a2b6728574924392b4314231ba80b780b180ba7092108210b398b397b097a097728581759783985382537153805370534392b172423132509150315021509530) = box30373_11_gram50_run32 :=
  run_from_eq row30373Orientation.signs 32 7 0xa97474a2a972a942423174b942a7a2b6728574924392b4314231ba80b780b180ba7092108210b398b397b097a097728581759783985382537153805370534392b172423132509150315021509530 box30373_11_gram50_run0_eq (box30373_11_gram50_run32_eq)

def box30373_11_gram50 : Tree 12 := .close 39 0xa97474a2a972a942423174b942a7a2b6728574924392b4314231ba80b780b180ba7092108210b398b397b097a097728581759783985382537153805370534392b172423132509150315021509530
private theorem box30373_11_gram50_checked : box30373_11_gram50.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram50_run (by decide +kernel)

def box30373_11_gram48 : Tree 12 := .split 28 0xa2b6a972ba80b780b097a2b64390ba80b780b0974093b780b097a0814390b7804210b297b097a097a19497839853a9724091915095109210 0 5 (128520434959868) box30373_11_gram49 box30373_11_gram50
private theorem box30373_11_gram48_checked : box30373_11_gram48.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram48_run box30373_11_gram48_left_eq box30373_11_gram48_right_eq box30373_11_gram49_checked box30373_11_gram50_checked

def box30373_11_gram46 : Tree 12 := .split 17 0xa081a276a194b1939150917295109210917271808270712092108210705331502150 0 9 (177434459819057) box30373_11_gram47 box30373_11_gram48
private theorem box30373_11_gram46_checked : box30373_11_gram46.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram46_run box30373_11_gram46_left_eq box30373_11_gram46_right_eq box30373_11_gram47_checked box30373_11_gram48_checked

def box30373_11_gram44 : Tree 12 := .split 3 0x809398709210 0 5 (120092705581941) box30373_11_gram45 box30373_11_gram46
theorem box30373_11_gram44_checked : box30373_11_gram44.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram44_run box30373_11_gram44_left_eq box30373_11_gram44_right_eq box30373_11_gram45_checked box30373_11_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
